import DynamicResistSpace
import DynamicAttained

open scoped BigOperators InnerProductSpace
open ICML.Plateau ICML.FirstImprovement
namespace FiniteHorizon.Dynamic
noncomputable section

def freeFixedGuarantees (T : ℕ) (μ L δ : ℝ) : Set ℝ :=
  {r | ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    ∃ a : FreeRule V T, ∀ (A E : V →ₗ[ℝ] V) (v : V) (d : ℕ → V),
      A.IsSymmetric → (∀ x, μ*‖x‖^2≤⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ≤L*‖x‖^2) →
      (∀ x, ‖E x‖≤δ*‖x‖) → (∀ j<T, d j=(A+E.comp A) (v+a.asked d j)) →
      ‖v+a.finish (fun i => d i.val)‖^2 ≤ r*‖v‖^2}

def freeChangingGuarantees (T : ℕ) (μ L δ : ℝ) : Set ℝ :=
  {r | ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    ∃ a : FreeRule V T, ∀ (A : V →ₗ[ℝ] V) (v : V) (d : ℕ → V),
      A.IsSymmetric → (∀ x, μ*‖x‖^2≤⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ≤L*‖x‖^2) →
      (∀ j<T, let g := A (v+a.asked d j); ‖d j-g‖^2≤δ^2*‖g‖^2) →
      ‖v+a.finish (fun i => d i.val)‖^2 ≤ r*‖v‖^2}

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
private def conjugate (U : V ≃ₗᵢ[ℝ] V) (A : V →ₗ[ℝ] V) : V →ₗ[ℝ] V :=
  U.symm.toLinearEquiv.toLinearMap.comp (A.comp U.toLinearEquiv.toLinearMap)

private theorem conjugated_symmetric (U : V ≃ₗᵢ[ℝ] V) (A : V →ₗ[ℝ] V) (hs : A.IsSymmetric) :
    (conjugate U A).IsSymmetric := by
  intro x y
  rw [← U.inner_map_map (conjugate U A x) y,← U.inner_map_map x (conjugate U A y)]
  change ⟪U (U.symm _),U y⟫_ℝ=⟪U x,U (U.symm _)⟫_ℝ
  simp only [LinearIsometryEquiv.apply_symm_apply]
  exact hs _ _

/-- An unrestricted adaptive deterministic procedure sees one fixed physical
instance, in s+T+1 dimensions where s is the original hard dimension. All T
queries are allowed to leave the span of earlier reports. -/
theorem free_fixed_lower_of_primal {T : ℕ} {μ L δ h r : ℝ} (hl : μ<L) (hd : 0≤δ)
    (hp : h ∈ primalValues T μ L δ) (hr : r ∈ freeFixedGuarantees T μ L δ) : h≤r := by
  obtain ⟨A,E,v,hs,hb,he,hn,hpoly⟩ := standard_hard_instance μ L δ h hl hd hp
  let A₀ := paddedOp (T:=T) A μ
  let E₀ := paddedOp (T:=T) E 0
  let o := pad T v
  obtain ⟨rule,bound⟩ := hr (Padded (HardSpace T) T)
  obtain ⟨U,d,hreply,hfin⟩ := padded_transcript (A+E.comp A) μ v rule
  let v' := U.symm o
  let A' := conjugate U A₀
  let E' := conjugate U E₀
  have hA (x) : U (A' x)=A₀ (U x) := U.apply_symm_apply _
  have hE (x) : U (E' x)=E₀ (U x) := U.apply_symm_apply _
  have hv : U v'=o := U.apply_symm_apply _
  have hvnorm : ‖v'‖^2=1 := by simpa [v',o,pad,WithLp.norm_toLp_fst] using hn
  have hup := bound A' E' v' d (conjugated_symmetric U A₀ (padded_symmetric A μ hs))
    (fun x => by
      rw [← U.inner_map_map x (A' x),hA,← U.norm_map x]
      exact padded_curvature A μ L hl.le hb (U x))
    (fun x => by
      rw [← U.norm_map (E' x), hE,← U.norm_map x]
      exact padded_error E δ hd he _)
    (fun j hj => by
      apply U.injective
      rw [LinearMap.add_apply,LinearMap.comp_apply,map_add,hE,hA,U.map_add v' (rule.asked d j),hv,hreply j hj]
      change paddedOp (A+E.comp A) μ _ = (A₀+E₀.comp A₀) _
      exact congrArg (fun B : Module.End ℝ (Padded (HardSpace T) T) => B (o+U (rule.asked d j)))
        (padded_report A E μ).symm)
  let out := rule.finish (fun i => d i.val)
  obtain ⟨c,hc⟩ := ICML.Cert.coefficients_of_krylov _ _ _ hfin
  have hlo := hpoly c
  rw [←hc] at hlo
  have hnorm : ‖v+(U out).fst‖ ≤ ‖v'+out‖ := by
    rw [← U.norm_map (v'+out),map_add,hv]
    exact WithLp.norm_fst_le (p:=2) _ (o+U out)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnorm
  rw [hvnorm,mul_one] at hup
  exact hlo.trans (hsq.trans hup)

theorem free_changing_subset_fixed {T : ℕ} {μ L δ : ℝ} (hd : 0≤δ) :
    freeChangingGuarantees T μ L δ ⊆ freeFixedGuarantees T μ L δ := by
  intro r hr V _ _ _
  obtain ⟨a,ha⟩ := hr V
  refine ⟨a,?_⟩
  intro A E v d hs hb he hf
  apply ha A v d hs hb
  intro j hj
  dsimp only
  rw [hf j hj,LinearMap.add_apply,LinearMap.comp_apply,add_sub_cancel_left]
  simpa only [mul_pow] using (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).2 (he _)

/-- The squared minimax values for all deterministic methods, in the supremum
over finite dimensions. The SDP maximum is attained. -/
theorem deterministic_unrestricted_minimax (T : ℕ) {μ L δ : ℝ} (hm : 0<μ) (hl : μ<L)
    (hd : 0≤δ) (hu : δ≤1) :
    ∃ h : ℝ, IsGreatest (primalValues T μ L δ) h ∧
      sInf (freeFixedGuarantees T μ L δ)=h ∧ sInf (freeChangingGuarantees T μ L δ)=h := by
  let v := sSup (primalValues T μ L δ)
  have hv := primal_attained T hm hl hd hu
  have lo (r : ℝ) (hr : r∈freeFixedGuarantees T μ L δ) : v≤r :=
    free_fixed_lower_of_primal hl hd hv.1 hr
  have up (ε : ℝ) (he : 0<ε) : v+ε ∈ freeChangingGuarantees T μ L δ := by
    have h := conditional_span_subset_changing μ L δ
      (conditional_span_above_nonnegative_error hm hl hd (lt_add_of_pos_right v he))
    intro V _ _ _
    obtain ⟨a,ha⟩ := h V
    exact ⟨⟨a.ask,a.finish⟩,ha⟩
  have sub := free_changing_subset_fixed (T:=T) (μ:=μ) (L:=L) hd
  have f := minimax_limit lo (fun ε he => ⟨_,sub (up ε he),le_rfl⟩)
  have c := minimax_limit (fun _ hr => lo _ (sub hr)) (fun ε he => ⟨_,up ε he,le_rfl⟩)
  exact ⟨v,hv,f.csInf_eq ⟨_,sub (up 1 zero_lt_one)⟩,c.csInf_eq ⟨_,up 1 zero_lt_one⟩⟩

end
end FiniteHorizon.Dynamic
