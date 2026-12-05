import PlateauNormal
import DynamicGames

noncomputable section
namespace ICML.PlateauNormalGame
open scoped Polynomial
open ICML.PlateauNormal ICML.FirstImprovement FiniteHorizon.Dynamic

/-- A finite-dimensional *normal*, admissible fixed affine lower-bound
instance. The same input and oracle work for every adaptive span rule. -/
def NormalLower (I : Type) [Fintype I] (m L δ K : ℝ) (T : ℕ) : Prop :=
  ∃ (A E B : V I →ₗ[ℝ] V I) (v : V I), A.IsSymmetric ∧ IsStarNormal B ∧
    (∀ x, m*‖x‖^2 ≤ inner ℝ x (A x) ∧ inner ℝ x (A x) ≤ L*‖x‖^2) ∧
    (∀ x, ‖E x‖ ≤ δ*‖x‖) ∧ (∀ x, B x = A x + E (A x)) ∧ 0 < ‖v‖ ∧
    ∀ (q d : ℕ → V I), (∀ j<T, q j ∈ ICML.Plateau.replies d j) →
      (∀ j<T, d j = B (v+q j)) → ∀ out ∈ ICML.Plateau.replies d T, K⁻¹^2*‖v‖^2 ≤ ‖v+out‖^2

theorem normal_witness_of_evaluation {D : Type} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    (z : D → ℂ) (lam : D → ℝ) (hz : Continuous z) (T : ℕ) (K m L δ : ℝ)
    (hK : 0 < K) (hm : 0 < m) (hd : 0 ≤ δ) (lo : ∀ a, m ≤ lam a) (hi : ∀ a, lam a ≤ L)
    (disks : ∀ a, ‖z a - (lam a : ℂ)‖ ≤ δ*lam a)
    (hEval : ∀ P : ℂ[X], P.natDegree ≤ T → ∀ M : ℝ, 0 < M →
      (∀ a, ‖P.eval (z a)‖ ≤ M) → ‖P.eval 0‖ ≤ K*M) :
    ∃ (I : Type) (_ : Fintype I), NormalLower I m L δ K T := by
  obtain ⟨I,inst,a,t,mass,mom,cost⟩ := evaluation_atoms z hz T K hK hEval
  let l := fun i => lam (a i)
  let zz := fun i => z (a i)
  let e := fun i => (zz i - (l i:ℂ)) / (l i:ℂ)
  have lp (i : I) : 0 < l i := hm.trans_le (lo _)
  have eps (i : I) : ‖e i‖ ≤ δ := by
    change ‖(zz i - (l i:ℂ)) / (l i:ℂ)‖ ≤ δ
    rw [norm_div,Complex.norm_of_nonneg (lp i).le,div_le_iff₀ (lp i)]
    exact disks _
  have rel (x : V I) :
      diagonal zz x = diagonal (fun i => (l i:ℂ)) x + diagonal e (diagonal (fun i => (l i:ℂ)) x) := by
    ext i
    change zz i * x i = (l i:ℂ)*x i + ((zz i-(l i:ℂ))/(l i:ℂ))*((l i:ℂ)*x i)
    have hl : (l i:ℂ) ≠ 0 := by exact_mod_cast (lp i).ne'
    field_simp [hl]
    ring
  obtain ⟨hv,hard⟩ := normal_span_lower zz t T K hK mass mom cost
  exact ⟨I,inst,diagonal (fun i => (l i:ℂ)),diagonal e,diagonal zz,start t,
    diag_symmetric l,diag_normal zz,diag_curvature l (fun i => lo _) (fun i => hi _),
    diag_budget hd e eps,rel,hv,hard⟩

theorem lower_game_of_normal {I : Type} [Fintype I] {m L δ K : ℝ} {T : ℕ}
    (hd : 0 ≤ δ) (hard : NormalLower I m L δ K T) :
    (∀ r ∈ fixedGuarantees T m L δ, K⁻¹^2 ≤ r) ∧
      (∀ r ∈ changingGuarantees T m L δ, K⁻¹^2 ≤ r) := by
  suffices fixed : ∀ r ∈ fixedGuarantees T m L δ, K⁻¹^2 ≤ r from
    ⟨fixed,fun r hr => fixed r (changing_subset_fixed T m L δ hd hr)⟩
  intro r hr
  obtain ⟨A,E,B,v,has,_,curv,err,fac,hv,lower⟩ := hard
  obtain ⟨rule,upper⟩ := hr (V I)
  let d := answerTape rule B v
  let q (j : ℕ) := rule.ask j (fun i => d i.val)
  have ans (j : ℕ) : d j = B (v+q j) := by change answerTape rule B v j = _; rw [answerTape]
  have h₁ := lower q d (fun _ _ => rule.ask_mem _ d) (fun j _ => ans j) _ (rule.finish_mem d)
  have h₂ := upper A E v d has curv err (fun j _ => (ans j).trans (fac _))
  exact le_of_mul_le_mul_right (h₁.trans h₂) (sq_pos_of_pos hv)

/-- Bernstein--Walsh scalar evaluation growth supplies a common normal hard
instance and lower bounds for both squared games and the finite SDP value. -/
theorem rates_of_evaluation {D : Type} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    (z : D → ℂ) (lam : D → ℝ) (hz : Continuous z) (T : ℕ) (K m L δ : ℝ)
    (hK : 0 < K) (hm : 0 < m) (hgap : m < L) (hd : 0 < δ)
    (lo : ∀ a, m ≤ lam a) (hi : ∀ a, lam a ≤ L)
    (disks : ∀ a, ‖z a - (lam a : ℂ)‖ ≤ δ*lam a)
    (hEval : ∀ P : ℂ[X], P.natDegree ≤ T → ∀ M : ℝ, 0 < M →
      (∀ a, ‖P.eval (z a)‖ ≤ M) → ‖P.eval 0‖ ≤ K*M) :
    (∃ (I : Type) (_ : Fintype I), NormalLower I m L δ K T) ∧
    K⁻¹^2 ≤ sInf (fixedGuarantees T m L δ) ∧ K⁻¹^2 ≤ sInf (changingGuarantees T m L δ) ∧
    K⁻¹^2 ≤ sSup (primalValues T m L δ) := by
  have witness := normal_witness_of_evaluation z lam hz T K m L δ hK hm hd.le lo hi disks hEval
  refine ⟨witness,?_⟩
  obtain ⟨I,inst,hard⟩ := witness
  obtain ⟨fixed,changing⟩ := lower_game_of_normal hd.le hard
  have stay : (1:ℝ) ∈ changingGuarantees T m L δ := by
    intro U _ _ _
    let rule : Rule U T := ⟨fun _ _ => 0,fun _ => 0,
      fun j d => (ICML.Plateau.replies d j).zero_mem,fun d => (ICML.Plateau.replies d T).zero_mem⟩
    exact ⟨rule,fun _ v _ _ _ _ => by simp [rule]⟩
  have f := le_csInf ⟨1,changing_subset_fixed T m L δ hd.le stay⟩ fixed
  have g := le_csInf ⟨1,stay⟩ changing
  exact ⟨f,g,f.trans_eq (deterministic_span_values T hm hgap hd).1⟩

end ICML.PlateauNormalGame
