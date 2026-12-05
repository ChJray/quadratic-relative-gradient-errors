import DynamicMixtures
import SDPBridgeAlgorithm
import SlaterPoint
import FirstImprovement

/-! Fixed and changing oracle games against fully adaptive deterministic span
methods. The squared minimax values take the supremum over finite dimensions. -/

open scoped BigOperators InnerProductSpace

namespace FiniteHorizon.Dynamic
open ICML.Plateau ICML.FirstImprovement SDPBridge
noncomputable section

private abbrev Curvature {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) (μ L : ℝ) := ∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2

/-- Every finite dimension can select its own adaptive rule before the adversary
selects its Hessian, initial displacement and legal actual report transcript. -/
def changingGuarantees (T : ℕ) (μ L δ : ℝ) : Set ℝ :=
  {r | ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    ∃ a : Rule V T, ∀ (A : V →ₗ[ℝ] V) (v : V) (d : ℕ → V),
      A.IsSymmetric → Curvature A μ L →
      (∀ j < T, let u := v + a.ask j (fun i => d i.val)
        ‖d j - A u‖^2 ≤ δ^2 * ‖A u‖^2) →
      ‖v + a.finish (fun i => d i.val)‖^2 ≤ r * ‖v‖^2}

def fixedGuarantees (T : ℕ) (μ L δ : ℝ) : Set ℝ :=
  {r | ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    ∃ a : Rule V T, ∀ (A E : V →ₗ[ℝ] V) (v : V) (d : ℕ → V),
      A.IsSymmetric → Curvature A μ L → (∀ x, ‖E x‖ ≤ δ * ‖x‖) →
      (∀ j < T, d j = (A + E.comp A) (v + a.ask j (fun i => d i.val))) →
      ‖v + a.finish (fun i => d i.val)‖^2 ≤ r * ‖v‖^2}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def extendTape {j : ℕ} (d : Fin j → V) (i : ℕ) : V := if hi : i<j then d ⟨i,hi⟩ else 0
def replay (c : ℕ → ℕ → ℝ) (d : ℕ → V) := run c (0:V) (fun i _ _ => d i)

private theorem replay_congr (c : ℕ → ℕ → ℝ) {d e : ℕ → V} {n : ℕ} (h : ∀ i<n, d i=e i) :
    replay c d n = replay c e n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Function.update (replay c d n) n
      ((c n n)⁻¹ • (c n 0 • d n - weightedPrefix (c n) (replay c d n) n)) =
      Function.update (replay c e n) n
      ((c n n)⁻¹ • (c n 0 • e n - weightedPrefix (c n) (replay c e n) n))
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem replay_extend (c : ℕ → ℕ → ℝ) (d : ℕ → V) (n : ℕ) :
    replay c (extendTape (fun i : Fin n => d i.val)) n = replay c d n :=
  replay_congr c (by intro i hi; simp [extendTape,hi])

private theorem hist_mono (d : ℕ → V) {n m : ℕ} (h : n≤m) : replies d n ≤ replies d m := by
  apply Submodule.span_mono
  rintro _ ⟨i,hi,rfl⟩
  exact ⟨i,hi.trans_le h,rfl⟩

private theorem prefix_in (S : Submodule ℝ V) (w : ℕ → ℝ) (x : ℕ → V) (n : ℕ)
    (h : ∀ i, x i ∈ S) : weightedPrefix w x n ∈ S :=
  S.sum_mem (fun i _ => S.smul_mem _ (h i))

private theorem replay_mem (c : ℕ → ℕ → ℝ) (d : ℕ → V) (n : ℕ) :
    ∀ i, replay c d n i ∈ replies d n := by
  induction n with
  | zero => intro i; exact Submodule.zero_mem _
  | succ n ih =>
    intro i
    change Function.update (replay c d n) n
      ((c n n)⁻¹ • (c n 0 • d n - weightedPrefix (c n) (replay c d n) n)) i ∈ replies d (n+1)
    by_cases h : i=n
    · subst i
      rw [Function.update_self]
      apply Submodule.smul_mem
      apply Submodule.sub_mem
      · apply Submodule.smul_mem
        exact Submodule.subset_span ⟨n,Nat.lt_succ_self _,rfl⟩
      · exact hist_mono d (Nat.le_succ n) (prefix_in _ _ _ n ih)
    · rw [Function.update_of_ne h]
      exact hist_mono d (Nat.le_succ n) (ih i)

def replayRule (T : ℕ) (c : ℕ → ℕ → ℝ) (q : ℕ → ℝ) : Rule V T where
  ask j h := query c 0 j (replay c (extendTape h) j)
  finish h := output q 0 (replay c (extendTape h) T) T
  ask_mem j d := by
    rw [replay_extend,query, zero_add]
    exact Submodule.smul_mem _ _ (prefix_in _ _ _ j (replay_mem c d j))
  finish_mem d := by
    rw [replay_extend,output,zero_add]
    exact prefix_in _ _ _ T (replay_mem c d T)

theorem changing_of_uniform_method {T : ℕ} {μ L δ η : ℝ} (hm : UniformMethod.{0} T μ L δ η) :
    η ∈ changingGuarantees T μ L δ := by
  obtain ⟨c,q,_,method⟩ := hm
  intro U _ _ _
  refine ⟨replayRule T c q,?_⟩
  intro A v d hs hb ho
  have h := method U A hs hb (0 : U) (-v) (fun i _ _ => d i) (by
    intro j hj
    simpa only [replayRule,replay_extend,sub_neg_eq_add,add_comm] using ho j hj)
  simpa only [replayRule,replay_extend,sub_neg_eq_add,zero_add,add_zero,add_comm] using h

theorem changing_subset_fixed (T : ℕ) (μ L δ : ℝ) (hδ : 0≤δ) :
    changingGuarantees T μ L δ ⊆ fixedGuarantees T μ L δ := by
  intro r hr U _ _ _
  obtain ⟨rule,guar⟩ := hr U
  refine ⟨rule,?_⟩
  intro A E v d hs hb he ans
  apply guar A v d hs hb
  intro j hj
  dsimp only
  rw [ans j hj, LinearMap.add_apply, LinearMap.comp_apply, add_sub_cancel_left]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mpr (he _) |>.trans_eq (mul_pow ..)

def answerTape {T : ℕ} (r : Rule V T) (B : V →ₗ[ℝ] V) (v : V) (n : ℕ) : V :=
  B (v+r.ask n (fun i => answerTape r B v i.val))
termination_by n
decreasing_by exact i.isLt

private def unitNat (n i : ℕ) : Fin n → ℝ :=
  if hi : i<n then Pi.single ⟨i,hi⟩ 1 else 0

abbrev HardSpace (T : ℕ) := EuclideanSpace ℝ (Fin (T+1) ⊕ Fin (T+1))

/-- The hard fixed oracle and displacement depend only on the feasible primal
point, before any particular adaptive policy or random seed is chosen. -/
theorem standard_hard_instance {T : ℕ} (μ L δ h : ℝ) (hgap : μ<L) (hδ : 0≤δ)
    (hp : h ∈ primalValues T μ L δ) :
    ∃ (A E : Module.End ℝ (HardSpace T)) (v : HardSpace T), A.IsSymmetric ∧
      (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) ∧
      (∀ x, ‖E x‖ ≤ δ*‖x‖) ∧ ‖v‖^2=1 ∧
      (∀ q : ℕ → ℝ, h ≤ ‖v + weightedPrefix q (fun i => powers (A+E.comp A) v (i+1)) T‖^2) := by
  obtain ⟨G,K,H,hf⟩ := hp
  let p := standardPrimal G K H
  have hc (i : ℕ) (hi : i<T) :
      p.S (unitNat T i) = unitNat (T+1) i ∧
      p.M (unitNat T i) = unitNat (T+1) (i+1) ∧ p.b (unitNat (T+1) (i+1)) = 0 := by
    have hj : i<T+1 := by omega
    have hk : i+1<T+1 := by omega
    have hpos : (⟨i+1,hk⟩ : Fin (T+1)) ≠ 0 := by intro hh; exact Nat.succ_ne_zero i (congrArg Fin.val hh)
    refine ⟨?_,?_,?_⟩
    · simpa [p,standardPrimal,unitNat,hi,hj] using (standard_columns (⟨i,hi⟩ : Fin T)).1
    · simpa [p,standardPrimal,unitNat,hi,hk] using (standard_columns (⟨i,hi⟩ : Fin T)).2
    · simp [p,standardPrimal,unitNat,hk,Ne.symm hpos]
  exact fixed_polynomial_obstruction p μ L δ h T (unitNat (T+1)) (unitNat T) hgap hδ hf
      (by simp [unitNat,p,standardPrimal]) (by simp [p,standardPrimal]) hc
theorem fixed_bound_of_primal {T : ℕ} (μ L δ h r : ℝ) (hgap : μ<L) (hδ : 0≤δ)
    (hp : h ∈ primalValues T μ L δ) (hr : r ∈ fixedGuarantees T μ L δ) : h ≤ r := by
  obtain ⟨A,E,v,hs,hb,he,hn,hpoly⟩ := standard_hard_instance μ L δ h hgap hδ hp
  obtain ⟨rule,guar⟩ := hr (EuclideanSpace ℝ (Fin (T+1) ⊕ Fin (T+1)))
  let B := A+E.comp A
  let d := answerTape rule B v
  let x := fun i => rule.ask i (fun j => d j.val)
  have ans (j : ℕ) : d j = B (v+x j) := by
    change answerTape rule B v j = _
    rw [answerTape]
  have lower := ICML.Cert.fixed_lower_to_transcripts B v T h hpoly x d
    (fun j _ => rule.ask_mem j d) (fun j _ => ans j) _ (rule.finish_mem d)
  have upper := guar A E v d hs hb he (fun j _ => ans j)
  rw [hn,mul_one] at upper
  exact lower.trans upper

/-- The two sets of attainable squared guarantees have exactly the SDP supremum
as greatest lower bound. The same predetermined coefficients work across every
dimension for the approximating upper algorithms. -/
theorem deterministic_span_minimax (T : ℕ) {μ L δ : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0<δ) :
    IsGLB (fixedGuarantees T μ L δ) (sSup (primalValues T μ L δ)) ∧
    IsGLB (changingGuarantees T μ L δ) (sSup (primalValues T μ L δ)) := by
  let val := sSup (primalValues T μ L δ)
  have nonempty : (primalValues T μ L δ).Nonempty := by
    obtain ⟨w,hw,hD,hR⟩ := strictPoint T (ε := 1) hm hL hd
    obtain ⟨G,K,H,h,hp,_⟩ := mixture_lifts_to_primal μ L δ 1 w hw hD.posSemidef hR.posSemidef
    exact ⟨h,G,K,H,hp⟩
  have lower (r : ℝ) (hr : r ∈ fixedGuarantees T μ L δ) : val ≤ r :=
    csSup_le nonempty (fun h hh => fixed_bound_of_primal μ L δ h r hL hd.le hh hr)
  have subset := changing_subset_fixed T μ L δ hd.le
  have approx (s : ℝ) (hs : 0<s) : ∃ r ∈ changingGuarantees T μ L δ, r ≤ val+s := by
    let C := ∑ i : Fin (T+1), (((1+δ)*L)^i.val)^2
    have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    let e := s/(C+1)
    have hdv : 0<C+1 := by linarith
    have he : 0<e := div_pos hs hdv
    have hscale : e*(C+1)=s := div_mul_cancel₀ _ hdv.ne'
    refine ⟨val+e*C,?_,by linarith⟩
    apply changing_of_uniform_method
    apply method_from_mixture_upper μ L δ e (val+e*C) hL.le he (strictPoint T hm hL hd)
    exact mixture_objective_upper μ L δ e hm.le hL hd.le he.le
  constructor
  · apply minimax_limit lower
    intro s hs
    obtain ⟨r,hr,hb⟩ := approx s hs
    exact ⟨r,subset hr,hb⟩
  · exact minimax_limit (fun r hr => lower r (subset hr)) approx

theorem deterministic_span_values (T : ℕ) {μ L δ : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0<δ) :
    sInf (fixedGuarantees T μ L δ) = sSup (primalValues T μ L δ) ∧
      sInf (changingGuarantees T μ L δ) = sSup (primalValues T μ L δ) := by
  have h1 : (1 : ℝ) ∈ changingGuarantees T μ L δ := by
    intro U _ _ _
    let a : Rule U T := ⟨fun _ _ => 0,fun _ => 0,
      fun j d => (replies d j).zero_mem,fun d => (replies d T).zero_mem⟩
    exact ⟨a,fun _ v _ _ _ _ => by simp [a]⟩
  obtain ⟨hfixed,hchanging⟩ := deterministic_span_minimax T hm hL hd
  exact ⟨hfixed.csInf_eq ⟨1,changing_subset_fixed T μ L δ hd.le h1⟩,
    hchanging.csInf_eq ⟨1,h1⟩⟩

end
end FiniteHorizon.Dynamic
