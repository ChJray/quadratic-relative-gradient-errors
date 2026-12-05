import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exact finite quadrature is converted into a triangular fixed operator.
The Euclidean metric on the complex block is written in coordinates; it is the
sum of squared lengths of all real and imaginary coordinates. -/
noncomputable section
namespace ICML.PlateauShear
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

abbrev Block (ι : Type*) := ℂ × (ι → ℂ)

def row (c : ι → ℂ) (x : ι → ℂ) : ℂ := ∑ i, c i * x i

def shear (c : ι → ℂ) (x : Block ι) : Block ι :=
  (x.1 + row c x.2, x.2)

def diagonal (m : ℂ) (z : ι → ℂ) (x : Block ι) : Block ι :=
  (m * x.1, fun i => z i * x.2 i)

/-- A diagonal operator conjugated by a shear supported on one row. -/
def operator (m : ℂ) (z c : ι → ℂ) (x : Block ι) : Block ι :=
  shear c (diagonal m z (shear (-c) x))

@[simp] theorem shear_cancel (c : ι → ℂ) (x : Block ι) :
    shear (-c) (shear c x) = x := by
  rcases x with ⟨x₀,x⟩
  simp [shear, row, Finset.sum_neg_distrib]

@[simp] theorem shear_cancel' (c : ι → ℂ) (x : Block ι) :
    shear c (shear (-c) x) = x := by
  simpa using shear_cancel (-c) x

theorem operator_iterate (m : ℂ) (z c : ι → ℂ) (x : Block ι) (j : ℕ) :
    (operator m z c)^[j] x =
      shear c (diagonal (m^j) (fun i => (z i)^j) (shear (-c) x)) := by
  induction j with
  | zero => simp [diagonal]
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [operator, shear_cancel]
    congr 1
    apply Prod.ext
    · dsimp [diagonal]
      rw [pow_succ']
      ring
    · funext i
      dsimp [diagonal]
      rw [pow_succ']
      ring

/-- The scalar pairing with a real starting vector, in complex coordinates. -/
def probe (v₀ : ℝ) (v : ι → ℝ) (x : Block ι) : ℂ :=
  v₀ * x.1 + ∑ i, (v i : ℂ) * x.2 i

def start (v₀ : ℝ) (v : ι → ℝ) : Block ι :=
  (v₀, fun i => (v i : ℂ))

theorem probe_shear_diagonal (v₀ : ℝ) (v : ι → ℝ) (a : ℂ) (b c t : ι → ℂ)
    (normal : (v₀ : ℂ)^2 + ∑ i, (v i : ℂ)^2 = 1)
    (weights : ∀ i, (v₀ : ℂ) * (v i : ℂ) * c i = t i - (v i : ℂ)^2)
    (zero_mass : ∑ i, t i = 0) :
    probe v₀ v (shear c (diagonal a b (shear (-c) (start v₀ v)))) =
      a + ∑ i, t i * b i := by
  have h₀ : (v₀ : ℂ)^2 * a +
      ∑ i, ((v i : ℂ)^2 - t i) * a = a := by
    simp only [← Finset.sum_mul, Finset.sum_sub_distrib, zero_mass, sub_zero]
    rw [← add_mul, normal, one_mul]
  calc
    _ = (v₀ : ℂ)^2 * a + ∑ i, (((v i : ℂ)^2 - t i) * a + t i * b i) := by
      let k : ℂ := v₀
      let u : ι → ℂ := fun i => v i
      change k * (a * (k + ∑ i, (-c) i * u i) + ∑ i, c i * (b i * u i))
        + ∑ i, u i * (b i * u i) = _
      simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      have rearr (X Y Z : ℂ) :
          k * (a * (k + -X) + Y) + Z = k^2 * a + ((-(k*a)) * X + k * Y + Z) := by ring
      rw [rearr]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      have wi : k * u i * c i = t i - (u i)^2 := weights i
      change -(k*a) * (c i * u i) + k * (c i * (b i * u i)) + u i * (b i * u i)
          = ((u i)^2 - t i) * a + t i * b i
      rw [show t i = k * u i * c i + (u i)^2 by rw [wi]; ring]
      ring
    _ = _ := by rw [Finset.sum_add_distrib, ← add_assoc, h₀]

/-- Square roots of atom masses set all vector and shear coordinates, without
assuming a matrix or any zero matrix moments in the hypotheses. -/
noncomputable def atomVec (t : ι → ℂ) (i : ι) : ℝ := Real.sqrt ‖t i‖
noncomputable def anchor (t : ι → ℂ) : ℝ := Real.sqrt (1 - ∑ i, ‖t i‖)
noncomputable def coupling (t : ι → ℂ) (i : ι) : ℂ :=
  (t i - (atomVec t i : ℂ)^2) / ((anchor t : ℂ) * atomVec t i)

theorem atom_normal (t : ι → ℂ) (small : ∑ i, ‖t i‖ < 1) :
    (anchor t)^2 + ∑ i, (atomVec t i)^2 = 1 := by
  simp [anchor, atomVec, Real.sq_sqrt (sub_nonneg.mpr small.le), Real.sq_sqrt (norm_nonneg _)]

theorem atom_coupling (t : ι → ℂ) (small : ∑ i, ‖t i‖ < 1) (i : ι) :
    (anchor t : ℂ) * (atomVec t i : ℂ) * coupling t i = t i - (atomVec t i : ℂ)^2 := by
  by_cases hi₀ : t i = 0
  · simp [coupling, atomVec, hi₀]
  have h₀ : (anchor t : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (sub_pos.mpr small)).ne'
  have hi : (atomVec t i : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (norm_pos_iff.mpr hi₀)).ne'
  unfold coupling
  field_simp

/-- Atomic identities for the scalar monomials imply every required operator
moment; no positivity or reality of the signed complex weights is required. -/
theorem zero_operator_moments (m : ℂ) (z t : ι → ℂ) (T : ℕ)
    (small : ∑ i, ‖t i‖ < 1) (mass : ∑ i, t i = 0)
    (atoms : ∀ j, 0 < j → j ≤ T → m^j + ∑ i, t i * z i^j = 0) :
    ∀ j, 0 < j → j ≤ T →
      probe (anchor t) (atomVec t)
        ((operator m z (coupling t))^[j] (start (anchor t) (atomVec t))) = 0 := by
  intro j hj hjT
  rw [operator_iterate, probe_shear_diagonal _ _ _ _ _ t _ (atom_coupling t small) mass]
  · exact atoms j hj hjT
  · exact_mod_cast atom_normal t small

end ICML.PlateauShear
