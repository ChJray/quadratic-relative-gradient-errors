import DynamicInterpolation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Realization of the degree-two matrix moment cone at strict curvature gap. -/

open scoped InnerProductSpace Matrix MatrixOrder BigOperators

namespace FiniteHorizon.Dynamic

noncomputable section

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Synthesis map of a finite list of vector columns. -/
def synthesis (u : ι → H) : (ι → ℝ) →ₗ[ℝ] H where
  toFun x := ∑ i, x i • u i
  map_add' x y := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a x := by simp [Finset.smul_sum, smul_smul]

theorem gram_synthesis (u v : ι → H) (x y : ι → ℝ) :
    ⟪synthesis u x, synthesis v y⟫_ℝ =
      x ⬝ᵥ ((fun i j => ⟪u i, v j⟫_ℝ : Matrix ι ι ℝ) *ᵥ y) := by
  simp only [synthesis, LinearMap.coe_mk, AddHom.coe_mk, sum_inner, inner_sum,
    real_inner_smul_left, real_inner_smul_right, Matrix.mulVec, dotProduct, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- An arbitrary (possibly singular) real PSD matrix is the Gramian of this
many Euclidean columns. -/
theorem psd_gram_columns (M : Matrix ι ι ℝ) (hM : M.PosSemidef) :
    ∃ u : ι → EuclideanSpace ℝ ι, ∀ i j, ⟪u i, u j⟫_ℝ = M i j := by
  classical
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  refine ⟨fun i => WithLp.toLp 2 (fun k => B k i), ?_⟩
  intro i j
  rw [hB]
  simp [EuclideanSpace.inner_toLp_toLp, dotProduct, Matrix.mul_apply, Matrix.star_eq_conjTranspose,
    mul_comm]

/-- Realize a normalized pair of vector-column arrays by a positive contraction
from the symmetry and scalar localizing inequality alone. -/
theorem normalized_moment_realization [FiniteDimensional ℝ H] (u w : ι → H)
    (hs : ∀ i j, ⟪u i, w j⟫_ℝ = ⟪u j, w i⟫_ℝ)
    (hl : ∀ x, ‖synthesis w x‖^2 ≤ ⟪synthesis u x, synthesis w x⟫_ℝ) :
    ∃ V : H →ₗ[ℝ] H, (∀ x, V (synthesis u x) = synthesis w x) ∧
      (∀ x y, ⟪V x, y⟫_ℝ = ⟪x, V y⟫_ℝ) ∧
      ∀ x, 0 ≤ ⟪x, V x⟫_ℝ ∧ ⟪x, V x⟫_ℝ ≤ ‖x‖^2 := by
  let G : Matrix ι ι ℝ := fun i j => ⟪u i, w j⟫_ℝ
  have hG : G.PosSemidef := by
    constructor
    · ext i j
      exact (hs i j).symm
    · intro x
      simpa only [star_trivial, G, gram_synthesis] using (sq_nonneg _).trans (hl x)
  obtain ⟨g, hg⟩ := psd_gram_columns G hG
  apply positive_interpolation_of_cross_gram (synthesis u) (synthesis w) (synthesis g) _ hl
  intro x y
  rw [gram_synthesis, gram_synthesis]
  simp only [hg, G]

private theorem normalized_synthesis (u z : ι → H) (μ l : ℝ) (x : ι → ℝ) :
    synthesis (fun i => l⁻¹ • (z i - μ • u i)) x =
      l⁻¹ • (synthesis z x - μ • synthesis u x) := by
  simp only [synthesis, LinearMap.coe_mk, AddHom.coe_mk, smul_sub, Finset.smul_sum,
    Finset.sum_sub_distrib, smul_smul]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- A PSD block matrix and the degree-two localizer produce one Hessian and
all three Gram matrices, in dimension twice the number of moment columns. -/
theorem three_moment_realization (H₀ H₁ H₂ : Matrix ι ι ℝ) (μ L : ℝ)
    (hgap : μ < L) (hs : ∀ i j, H₁ i j = H₁ j i)
    (hblock : (Matrix.fromBlocks H₀ H₁ H₁ H₂).PosSemidef)
    (hloc : ((L+μ) • H₁ - H₂ - (μ*L) • H₀).PosSemidef) :
    ∃ (Y : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι))
      (A : EuclideanSpace ℝ (ι ⊕ ι) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι)),
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) ∧
      (∀ x, μ * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ ∧ ⟪x, A x⟫_ℝ ≤ L * ‖x‖^2) ∧
      ∀ x y, ⟪Y x, Y y⟫_ℝ = x ⬝ᵥ (H₀ *ᵥ y) ∧
        ⟪Y x, A (Y y)⟫_ℝ = x ⬝ᵥ (H₁ *ᵥ y) ∧
        ⟪A (Y x), A (Y y)⟫_ℝ = x ⬝ᵥ (H₂ *ᵥ y) := by
  obtain ⟨g, hg⟩ := psd_gram_columns _ hblock
  let u := fun i : ι => g (Sum.inl i)
  let z := fun i : ι => g (Sum.inr i)
  let w := fun i : ι => (L-μ)⁻¹ • (z i - μ • u i)
  have huu : ∀ i j, ⟪u i, u j⟫_ℝ = H₀ i j := fun i j => hg (.inl i) (.inl j)
  have huz : ∀ i j, ⟪u i, z j⟫_ℝ = H₁ i j := fun i j => hg (.inl i) (.inr j)
  have hzz : ∀ i j, ⟪z i, z j⟫_ℝ = H₂ i j := fun i j => hg (.inr i) (.inr j)
  have h₀ : ∀ x y, ⟪synthesis u x, synthesis u y⟫_ℝ = x ⬝ᵥ (H₀ *ᵥ y) := by
    intro x y
    simp only [gram_synthesis, huu]
  have h₁ : ∀ x y, ⟪synthesis u x, synthesis z y⟫_ℝ = x ⬝ᵥ (H₁ *ᵥ y) := by
    intro x y
    simp only [gram_synthesis, huz]
  have h₂ : ∀ x y, ⟪synthesis z x, synthesis z y⟫_ℝ = x ⬝ᵥ (H₂ *ᵥ y) := by
    intro x y
    simp only [gram_synthesis, hzz]
  have hsymm : ∀ i j, ⟪u i, w j⟫_ℝ = ⟪u j, w i⟫_ℝ := by
    intro i j
    simp only [w, real_inner_smul_right, inner_sub_right, huz, hs i j, real_inner_comm (u i) (u j)]
  have hden := sub_pos.mpr hgap
  have hlocal : ∀ x, ‖synthesis w x‖^2 ≤ ⟪synthesis u x, synthesis w x⟫_ℝ := by
    intro x
    have hh := hloc.2 x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, ← h₀, ← h₁, ← h₂] at hh
    rw [show synthesis w x = _ from normalized_synthesis u z μ (L-μ) x]
    rw [← real_inner_self_eq_norm_sq]
    simp only [real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      real_inner_comm (synthesis z x) (synthesis u x)]
    field_simp [hden.ne', hden]
    rw [real_inner_comm (synthesis z x) (synthesis u x)] at hh
    nlinarith only [hh]
  obtain ⟨V, hv, hself, hV⟩ := normalized_moment_realization u w hsymm hlocal
  let A := μ • (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (ι ⊕ ι))) + (L-μ) • V
  have hA : ∀ x, A (synthesis u x) = synthesis z x := by
    intro x
    change μ • synthesis u x + (L-μ) • V (synthesis u x) = _
    rw [hv, show synthesis w x = _ from normalized_synthesis u z μ (L-μ) x,
      smul_inv_smul₀ hden.ne', add_sub_cancel]
  refine ⟨synthesis u, A, ?_, ?_, ?_⟩
  · intro x y
    change ⟪μ • x + (L-μ) • V x, y⟫_ℝ = ⟪x, μ • y + (L-μ) • V y⟫_ℝ
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hself]
  · intro x
    change _ ≤ ⟪x, μ • x + (L-μ) • V x⟫_ℝ ∧ ⟪x, μ • x + (L-μ) • V x⟫_ℝ ≤ _
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    obtain ⟨h1,h2⟩ := hV x
    exact ⟨by nlinarith only [mul_nonneg hden.le h1],
      by nlinarith only [mul_le_mul_of_nonneg_left h2 hden.le]⟩
  · intro x y
    rw [hA, hA]
    exact ⟨h₀ _ _, h₁ _ _, h₂ _ _⟩

end

end FiniteHorizon.Dynamic
