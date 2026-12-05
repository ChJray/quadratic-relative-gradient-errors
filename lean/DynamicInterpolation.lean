import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Tactic.Linarith

/-! Range interpolation for the fixed report and symmetric moment interpolation. -/

open scoped InnerProductSpace

namespace FiniteHorizon.Dynamic

noncomputable section

variable {D H K : Type*} [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup K] [InnerProductSpace ℝ K]

/-- The data define one simultaneous linear contraction on their span. -/
theorem factor_on_range (U : D →ₗ[ℝ] K) (W : D →ₗ[ℝ] H) (δ : ℝ)
    (h : ∀ x, ‖W x‖ ≤ δ * ‖U x‖) :
    ∃ F : LinearMap.range U →ₗ[ℝ] H,
      (∀ x, F (U.rangeRestrict x) = W x) ∧ ∀ x, ‖F x‖ ≤ δ * ‖x‖ := by
  obtain ⟨g, hg⟩ := U.rangeRestrict.exists_rightInverse_of_surjective U.range_rangeRestrict
  have hu : ∀ x, U (g x) = x := fun x => congrArg Subtype.val (LinearMap.congr_fun hg x)
  refine ⟨W.comp g, ?_, ?_⟩
  · intro x
    have hz : U (g (U.rangeRestrict x) - x) = 0 := by
      rw [map_sub, hu]
      exact sub_self _
    have hw := h (g (U.rangeRestrict x) - x)
    simp only [hz, norm_zero, mul_zero, norm_le_zero_iff, map_sub, sub_eq_zero] at hw
    exact hw
  · intro x
    simpa only [LinearMap.comp_apply, hu, Submodule.coe_norm] using h (g x)

/-- Extending by orthogonal projection fits *all* columns using one fixed
linear report error map. Neither the data map nor its Gramian need be injective. -/
theorem fixed_contraction (U : D →ₗ[ℝ] K) (W : D →ₗ[ℝ] H) [FiniteDimensional ℝ K]
    (δ : ℝ) (hδ : 0 ≤ δ) (h : ∀ x, ‖W x‖^2 ≤ δ^2 * ‖U x‖^2) :
    ∃ E : K →ₗ[ℝ] H, (∀ x, ‖E x‖ ≤ δ * ‖x‖) ∧ ∀ x, E (U x) = W x := by
  have hnorm : ∀ x, ‖W x‖ ≤ δ * ‖U x‖ := by
    intro x
    have h2 := h x
    rw [← mul_pow] at h2
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).mp h2
  obtain ⟨F, hf, hb⟩ := factor_on_range U W δ hnorm
  let P := (LinearMap.range U).orthogonalProjection
  refine ⟨F.comp P.toLinearMap, ?_, ?_⟩
  · intro x
    exact (hb (P x)).trans (mul_le_mul_of_nonneg_left
      ((LinearMap.range U).norm_orthogonalProjection_apply_le x) hδ)
  · intro x
    change F ((LinearMap.range U).orthogonalProjection (U.rangeRestrict x : K)) = W x
    rw [Submodule.orthogonalProjection_mem_subspace_eq_self, hf]

/-- From a square-root factor of the cross Gramian and the localizer, produce a
positive self-adjoint contraction on the original ambient space sending `Y` to `W`. -/
theorem positive_interpolation_of_cross_gram [FiniteDimensional ℝ H] [FiniteDimensional ℝ K]
    (Y W : D →ₗ[ℝ] H) (G : D →ₗ[ℝ] K)
    (hcross : ∀ x y, ⟪Y x, W y⟫_ℝ = ⟪G x, G y⟫_ℝ)
    (hlocal : ∀ x, ‖W x‖^2 ≤ ⟪Y x, W x⟫_ℝ) :
    ∃ V : H →ₗ[ℝ] H, (∀ c, V (Y c) = W c) ∧
      (∀ x y, ⟪V x, y⟫_ℝ = ⟪x, V y⟫_ℝ) ∧
      ∀ x, 0 ≤ ⟪x, V x⟫_ℝ ∧ ⟪x, V x⟫_ℝ ≤ ‖x‖^2 := by
  have hnorm : ∀ x, ‖W x‖ ≤ 1 * ‖G x‖ := by
    intro x
    have ht := hlocal x
    rw [hcross, real_inner_self_eq_norm_sq] at ht
    simpa using (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ht
  obtain ⟨F, hf, hb⟩ := factor_on_range G W 1 hnorm
  have hadj : ∀ x, F.adjoint (Y x) = G.rangeRestrict x := by
    intro x
    apply ext_inner_right ℝ
    intro u
    obtain ⟨y, rfl⟩ := G.surjective_rangeRestrict u
    rw [LinearMap.adjoint_inner_left, hf, hcross]
    rfl
  have hnormF : ∀ x, ‖F.adjoint x‖ ≤ ‖x‖ := by
    intro x
    have h := real_inner_le_norm x (F (F.adjoint x))
    rw [← F.adjoint_inner_left, real_inner_self_eq_norm_sq] at h
    have hu : ‖F (F.adjoint x)‖ ≤ ‖F.adjoint x‖ := by simpa using hb (F.adjoint x)
    have hp := h.trans (mul_le_mul_of_nonneg_left hu (norm_nonneg x))
    by_contra! bad
    have hp' := mul_lt_mul_of_pos_right bad ((norm_nonneg x).trans_lt bad)
    nlinarith
  refine ⟨F.comp F.adjoint, ?_, ?_, ?_⟩
  · intro x
    simp only [LinearMap.comp_apply, hadj, hf]
  · intro x y
    change ⟪F (F.adjoint x), y⟫_ℝ = ⟪x, F (F.adjoint y)⟫_ℝ
    rw [← F.adjoint_inner_right, ← F.adjoint_inner_left]
  · intro x
    change 0 ≤ ⟪x, F (F.adjoint x)⟫_ℝ ∧ ⟪x, F (F.adjoint x)⟫_ℝ ≤ ‖x‖^2
    rw [← F.adjoint_inner_left, real_inner_self_eq_norm_sq]
    exact ⟨sq_nonneg _, (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hnormF x)⟩

end

end FiniteHorizon.Dynamic
