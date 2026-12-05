import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
namespace ICML.PlateauBudget
open scoped BigOperators
variable {ι : Type*} [Fintype ι]

/-- Weighted complex Cauchy--Schwarz, in the coordinates used for the one-row
perturbation. -/
theorem weighted_row_bound (h x : ι → ℂ) (g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    ‖∑ i, h i * x i‖ ^ 2 ≤
      (∑ i, ‖h i‖^2 / g i) * ∑ i, g i * ‖x i‖^2 := by
  have htri : ‖∑ i, h i * x i‖ ≤ ∑ i, ‖h i‖ * ‖x i‖ := by
    simpa only [norm_mul] using norm_sum_le Finset.univ (fun i => h i * x i)
  calc
    _ ≤ (∑ i, ‖h i‖ * ‖x i‖)^2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) htri _
    _ ≤ _ := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul
      · exact fun i _ => div_nonneg (sq_nonneg _) (hg i).le
      · exact fun i _ => mul_nonneg (hg i).le (sq_nonneg _)
      · intro i _
        field_simp [(hg i).ne']

/-- Finitely many strictly positive diagonal margins have a common strictly
positive lower bound, including when no off-diagonal indices are present. -/
theorem common_margin (g : ι → ℝ) (hg : ∀ i, 0 < g i) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ g i := by
  classical
  have aux (s : Finset ι) : ∃ a : ℝ, 0 < a ∧ ∀ i ∈ s, a ≤ g i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by norm_num, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, ha, hs⟩ := ih
      refine ⟨min a (g i), lt_min ha (hg i), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hmem
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hs j hmem)
  simpa using aux Finset.univ

/-- A single strict rational-type row budget gives a uniform strict squared
Euclidean operator norm bound on the full triangular relative error. -/
theorem strict_operator_budget (δ : ℝ) (h e : ι → ℂ) (hδ : 0 < δ)
    (margin : ∀ i, 0 < δ^2 - ‖e i‖^2)
    (budget : ∑ i, ‖h i‖^2 / (δ^2 - ‖e i‖^2) < 1) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < δ^2 ∧
      ∀ (x₀ : ℂ) (x : ι → ℂ),
        ‖∑ i, h i * x i‖^2 + ∑ i, ‖e i * x i‖^2 ≤
          ρ * (‖x₀‖^2 + ∑ i, ‖x i‖^2) := by
  let g := fun i => δ^2 - ‖e i‖^2
  let H : ℝ := ∑ i, ‖h i‖^2 / g i
  obtain ⟨a, ha, ha'⟩ := common_margin g margin
  let ρ := max 0 (δ^2 - (1 - H) * a)
  have Hlt : H < 1 := budget
  have hρ : 0 ≤ ρ := le_max_left _ _
  have hρ' : ρ < δ^2 := by
    apply max_lt (sq_pos_of_pos hδ)
    exact sub_lt_self _ (mul_pos (sub_pos.mpr Hlt) ha)
  refine ⟨ρ, hρ, hρ', ?_⟩
  intro x₀ x
  have hrow := weighted_row_bound h x g margin
  have point (i : ι) : H * g i + ‖e i‖^2 ≤ ρ := by
    apply le_trans _ (le_max_right 0 _)
    have hi := mul_le_mul_of_nonneg_left (ha' i) (sub_nonneg.mpr Hlt.le)
    dsimp [g] at hi ⊢
    linarith
  calc
    _ ≤ H * (∑ i, g i * ‖x i‖^2) + ∑ i, ‖e i * x i‖^2 := by
      exact add_le_add hrow le_rfl
    _ = ∑ i, (H * g i + ‖e i‖^2) * ‖x i‖^2 := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib, norm_mul, mul_pow]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ ≤ ∑ i, ρ * ‖x i‖^2 := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (point i) (sq_nonneg _))
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_add]
      linarith [mul_nonneg hρ (sq_nonneg ‖x₀‖)]

/-- In the two-dimensional example of the main text the Hessian has eigenvalues
1 and 16. This is the fixed relative error acting on an *arbitrary* gradient. -/
def exampleError (u : ℝ × ℝ) : ℝ × ℝ :=
  ((-32/289) * (u.1 + 4*u.2), (-8/289) * (u.1 + 4*u.2))

theorem example_admissible (x y : ℝ) :
    (exampleError (x,y)).1^2 + (exampleError (x,y)).2^2 ≤ (8/17 : ℝ)^2 * (x^2 + y^2) := by
  dsimp [exampleError]
  nlinarith [sq_nonneg (4*x-y)]

/-- A strict-44%-scale objective decrease can coexist with one-call Euclidean
stagnation. The objective here is twice the usual gap. -/
theorem example_one_call :
    let w : ℝ × ℝ := (4, 16)
    let d := w + exampleError w
    d = (-60/17, 240/17) ∧
      (∀ a : ℝ, 17 ≤ (4 + a * d.1)^2 + (1 + a * d.2)^2) ∧
      (4 - d.1/16)^2 + 16 * (1 - d.2/16)^2 < 32 := by
  dsimp [exampleError]
  refine ⟨by norm_num, ?_, by norm_num⟩
  intro a
  nlinarith [sq_nonneg a]

end ICML.PlateauBudget
