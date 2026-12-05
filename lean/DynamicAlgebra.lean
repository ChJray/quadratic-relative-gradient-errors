import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-dimensional algebra used on both sides of the finite-horizon SDP. -/

open scoped BigOperators

namespace FiniteHorizon.Dynamic

noncomputable section

/-- Factor-column sum equals the Frobenius pairing with the Gram multiplier.
The index convention is `c j i = Cᵢⱼ`. This does not require positive definiteness. -/
theorem multiplier_pairing {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c : κ → ι → ℝ) (D : ι → ι → ℝ) :
    (∑ i, ∑ k, (∑ j, c j i * c j k) * D i k) =
      ∑ j, ∑ i, ∑ k, (c j i * c j k) * D i k := by
  simp_rw [Finset.sum_mul]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- A PSD quadratic form normalized at `b` dominates the rank-one readout
`x ↦ Q(x,b)^2`. Evaluation at `x-Q(x,b)b` also covers singular forms. -/
theorem rank_one_readout {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Q : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : V)
    (hpos : ∀ x, 0 ≤ Q x x) (hsymm : ∀ x y, Q x y = Q y x)
    (hnorm : Q b b = 1) :
    ∀ x, (Q x b)^2 ≤ Q x x := by
  intro x
  have h := hpos (x - Q x b • b)
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
    smul_eq_mul, hnorm, mul_one, hsymm b x] at h
  nlinarith

/-- In the monomial basis, physical normalization is the zeroth entry. Nudge
a zero zeroth or diagonal entry without changing any entry below the triangle. -/
def nudge (c : ℕ → ℕ → ℝ) (ε : ℝ) (j i : ℕ) : ℝ :=
  if c j i = 0 ∧ (i = 0 ∨ i = j) then ε else c j i

theorem nudge_nondegenerate (c : ℕ → ℕ → ℝ) {ε : ℝ} (he : ε ≠ 0) (j : ℕ) :
    nudge c ε j 0 ≠ 0 ∧ nudge c ε j j ≠ 0 := by
  constructor
  · by_cases h : c j 0 = 0 <;> simp [nudge, h, he]
  · by_cases h : c j j = 0 <;> simp [nudge, h, he]

theorem nudge_preserves_triangle (c : ℕ → ℕ → ℝ) (ε : ℝ) {i j : ℕ} (h : j < i) :
    nudge c ε j i = c j i := by
  have h0 : i ≠ 0 := by omega
  have hj : i ≠ j := by omega
  simp [nudge, h0, hj]

theorem nudge_entry_bound (c : ℕ → ℕ → ℝ) {ε : ℝ} (he : 0 ≤ ε) (i j : ℕ) :
    |nudge c ε j i - c j i| ≤ ε := by
  unfold nudge
  split_ifs with h
  · simp [h.1, abs_of_nonneg he]
  · simpa using he

/-- Explicit modulus for one entry of the multiplier change. This remains valid
when a diagonal entry of the original factor vanishes. -/
theorem gram_entry_perturbation (c d : ℕ → ℕ → ℝ) (T : ℕ) (K ε : ℝ)
    (hc : ∀ j < T, ∀ i, |c j i| ≤ K)
    (hd : ∀ j < T, ∀ i, |d j i - c j i| ≤ ε) (i k : ℕ) :
    |(∑ j ∈ Finset.range T, d j i * d j k) - ∑ j ∈ Finset.range T, c j i * c j k|
      ≤ T * (K*ε + K*ε + ε^2) := by
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j ∈ Finset.range T, |d j i * d j k - c j i * c j k| :=
      Finset.abs_sum_le_sum_abs .. 
    _ ≤ ∑ _j ∈ Finset.range T, (K*ε + K*ε + ε^2) := by
      apply Finset.sum_le_sum
      intro j hj
      have hj' := Finset.mem_range.mp hj
      have hi := hd j hj' i
      have hk := hd j hj' k
      have hci := hc j hj' i
      have hck := hc j hj' k
      have ε0 := (abs_nonneg _).trans hi
      have hcross : d j i * d j k - c j i * c j k =
          c j i * (d j k - c j k) + c j k * (d j i - c j i) +
            (d j i - c j i) * (d j k - c j k) := by ring
      rw [hcross, pow_two]
      apply (abs_add_le ..).trans
      apply add_le_add
      · apply (abs_add_le ..).trans
        simp only [abs_mul]
        exact add_le_add (mul_le_mul hci hk (abs_nonneg _) ((abs_nonneg _).trans hci))
          (mul_le_mul hck hi (abs_nonneg _) ((abs_nonneg _).trans hck))
      · simpa only [abs_mul] using mul_le_mul hi hk (abs_nonneg _) ε0
    _ = _ := by simp; ring

/-- If a closed-form value is a lower bound and is approached by attainable
guarantees from above, it is the greatest lower bound. Values are squared losses. -/
theorem minimax_limit {G : Set ℝ} {h : ℝ} (lower : ∀ r ∈ G, h ≤ r)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ r ∈ G, r ≤ h + ε) : IsGLB G h := by
  constructor
  · exact lower
  · intro a ha
    by_contra! hbad
    obtain ⟨r, hr, hnear⟩ := approx ((a-h)/2) (by linarith)
    have := ha hr
    linarith

end

end FiniteHorizon.Dynamic
