import PlateauShear
import PlateauBudget

/-! A sufficient finite spectral quadrature certificate for an admissible
fixed affine instance, before the analytic construction of such quadratures. -/
noncomputable section
namespace ICML.PlateauCertificate
open scoped BigOperators
open ICML.PlateauShear

variable {ι : Type*} [Fintype ι]

def topError (m : ℝ) (lam : ι → ℝ) (z t : ι → ℂ) (i : ι) : ℂ :=
  coupling t i * (z i - m) / (lam i : ℂ)

def diagError (lam : ι → ℝ) (z : ι → ℂ) (i : ι) : ℂ :=
  (z i - (lam i : ℂ)) / (lam i : ℂ)

/-- This equality holds on every input. It identifies the two rows of the
error operator with the relative error in the same conjugated matrix whose
moments vanish. -/
theorem relative_factorization (m : ℝ) (lam : ι → ℝ) (z t : ι → ℂ)
    (pos : ∀ i, 0 < lam i) (x : Block ι) :
    let y := diagonal (m : ℂ) (fun i => (lam i : ℂ)) x
    operator (m : ℂ) z (coupling t) x =
      y + (row (topError m lam z t) y.2, fun i => diagError lam z i * y.2 i) := by
  dsimp only
  apply Prod.ext
  · change (m:ℂ) * (x.1 + ∑ i, (-(coupling t)) i * x.2 i)
        + ∑ i, coupling t i * (z i * x.2 i) =
        (m:ℂ) * x.1 + ∑ i, topError m lam z t i * ((lam i : ℂ) * x.2 i)
    simp only [mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib, Pi.neg_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hl : (lam i : ℂ) ≠ 0 := by exact_mod_cast (pos i).ne'
    unfold topError
    field_simp
    ring
  · funext i
    change z i * x.2 i = (lam i : ℂ) * x.2 i + diagError lam z i * ((lam i : ℂ) * x.2 i)
    have hl : (lam i : ℂ) ≠ 0 := by exact_mod_cast (pos i).ne'
    unfold diagError
    field_simp
    ring

/-- Pointwise bound in terms of the original atom masses, costing the factor
8 when the anchor carries at least half of the squared norm. -/
theorem coupling_sq_bound (t : ι → ℂ) (small : ∑ i, ‖t i‖ ≤ 1/2)
    (i : ι) : ‖coupling t i‖^2 ≤ 8 * ‖t i‖ := by
  by_cases hi₀ : t i = 0
  · simp [coupling, atomVec, hi₀]
  have hsum : ∑ j, ‖t j‖ < 1 := by linarith
  have ha : 0 ≤ anchor t := Real.sqrt_nonneg _
  have hv : 0 ≤ atomVec t i := Real.sqrt_nonneg _
  have hv2 : atomVec t i ^ 2 = ‖t i‖ := Real.sq_sqrt (norm_nonneg _)
  have ha2 : anchor t ^ 2 = 1 - ∑ j, ‖t j‖ := Real.sq_sqrt (by linarith)
  have hnorm := congrArg (fun z : ℂ => ‖z‖) (atom_coupling t hsum i)
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hv]
    at hnorm
  have htri := norm_sub_le (t i) ((atomVec t i : ℂ)^2)
  simp only [norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hv, hv2] at htri
  have hout : anchor t * atomVec t i * ‖coupling t i‖ ≤ 2 * ‖t i‖ := by linarith
  have hsquare := pow_le_pow_left₀ (mul_nonneg (mul_nonneg ha hv) (norm_nonneg _)) hout 2
  simp only [mul_pow, hv2] at hsquare
  have hdiv : anchor t ^2 * ‖coupling t i‖^2 ≤ 4 * ‖t i‖ := by
    apply le_of_mul_le_mul_right (a := ‖t i‖)
    · nlinarith only [hsquare]
    · exact norm_pos_iff.mpr hi₀
  nlinarith only [hdiv, mul_nonneg (show 0 ≤ anchor t ^2 - 1/2 by linarith)
    (sq_nonneg ‖coupling t i‖)]

/-- Assemble the finite quadrature construction. The upstream hypotheses
describe scalar atoms and their weighted variation. They do not assume a
matrix witness, operator moments, or a relative operator-norm certificate. -/
theorem finite_atom_witness
    (m δ C : ℝ) (lam : ι → ℝ) (z t : ι → ℂ) (T : ℕ)
    (hδ : 0 < δ) (pos : ∀ i, 0 < lam i)
    (near : ∀ i, ‖z i - m‖ ≤ C * lam i)
    (margin : ∀ i, 0 < δ^2 - ‖diagError lam z i‖^2)
    (small : ∑ i, ‖t i‖ ≤ 1/2) (mass : ∑ i, t i = 0)
    (atoms : ∀ j, 0 < j → j ≤ T → (m:ℂ)^j + ∑ i, t i * z i^j = 0)
    (variation : 8*C^2 * (∑ i, ‖t i‖ / (δ^2 - ‖diagError lam z i‖^2)) < 1) :
    (∀ j, 0 < j → j ≤ T →
      probe (anchor t) (atomVec t)
        ((operator (m:ℂ) z (coupling t))^[j] (start (anchor t) (atomVec t))) = 0) ∧
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < δ^2 ∧ ∀ (x₀ : ℂ) (x : ι → ℂ),
      ‖row (topError m lam z t) x‖^2 + ∑ i, ‖diagError lam z i * x i‖^2 ≤
        ρ * (‖x₀‖^2 + ∑ i, ‖x i‖^2) := by
  refine ⟨zero_operator_moments _ z t T (by linarith) mass atoms, ?_⟩
  apply ICML.PlateauBudget.strict_operator_budget δ _ _ hδ margin
  apply lt_of_le_of_lt _ variation
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (margin i).le
  have hr : ‖z i - (m:ℂ)‖ / lam i ≤ C := (div_le_iff₀ (pos i)).mpr (near i)
  have hn : 0 ≤ ‖z i - (m:ℂ)‖ / lam i := div_nonneg (norm_nonneg _) (pos i).le
  have heq : ‖topError m lam z t i‖ = ‖coupling t i‖ * (‖z i - (m:ℂ)‖ / lam i) := by
    simp [topError, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pos i), mul_div_assoc]
  rw [heq, mul_pow]
  have hu := coupling_sq_bound t small i
  calc
    _ ≤ (8 * ‖t i‖) * C^2 :=
      mul_le_mul hu (pow_le_pow_left₀ hn hr 2) (sq_nonneg _) (by positivity)
    _ = _ := by ring

end ICML.PlateauCertificate
