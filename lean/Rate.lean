import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! Appendix C: algebra of the auxiliary polynomial and the constant in the distance envelope.
The scalar estimates below do not assume an operator-valued Faber theorem. Where
an operator or conformal estimate is input to a result its hypothesis is explicit. -/
namespace QuadraticRate
open Polynomial

/-- Removing the apparent pole in the scaled Faber filter. -/
theorem filter_exists (F : Polynomial ℝ) (s : ℝ) (hF : F.eval (-s) ≠ 0) :
    ∃ Q : Polynomial ℝ, (X + C s) * Q =
      C s * (1 - C (F.eval (-s))⁻¹ * F) := by
  have hd : X - C (-s) ∣ C s * (1 - C (F.eval (-s))⁻¹ * F) := by
    apply dvd_iff_isRoot.mpr
    simp [Polynomial.IsRoot, hF]
  obtain ⟨Q, e⟩ := hd
  exact ⟨Q, by simpa using e.symm⟩

/-- The rational bound on filter normalization for every t at least 5/2. -/
theorem filter_ratio {t : ℝ} (ht : 5/2 ≤ t) :
    (t^3+1)/(t^3-t-2) ≤ 133/89 := by
  have hsq := sq_nonneg (t - 5/2)
  have hcube := mul_nonneg (by linarith : 0 ≤ t-5/2) hsq
  have hden : 0 < t^3-t-2 := by nlinarith
  apply (div_le_iff₀ hden).2
  nlinarith

/-- The actual numerical factor used by the polynomial construction. -/
noncomputable def envelopeK : ℝ := (Real.sqrt 325 / 6) * (133 / 89)

theorem envelopeK_pos : 0 < envelopeK := by unfold envelopeK; positivity

theorem constant_fourteen : (5/2) * (envelopeK+1) < 14 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 325)
  have hh : Real.sqrt 325 < 181/10 := by nlinarith
  unfold envelopeK
  linarith

/-- Using the anchor as a candidate removes the small denominator for all n. -/
theorem cap_estimate {r k y : ℝ} (n : ℕ) (hr : 0 < r) (hr1 : r < 1)
    (hy : y ≤ 1) (hb : y ≤ k*r^n/(1-r^(n+1))) :
    y ≤ (k+r)*r^n := by
  have hden : 0 < 1-r^(n+1) := by
    have z := pow_lt_one₀ hr.le hr1 (Nat.succ_ne_zero n)
    exact sub_pos.mpr z
  have h := (le_div_iff₀ hden).1 hb
  have hmul := mul_le_mul_of_nonneg_right hy (pow_nonneg hr.le (n+1))
  rw [pow_succ] at h hmul
  nlinarith

/-- Small-radius branch, starting with the similarity bound from the manuscript. -/
theorem small_radius {r k y : ℝ} (T : ℕ) (hr : 0 < r) (hr1 : r ≤ 2/3)
    (hk : k ≤ (1+r)/(1-r)) (hreturn : y ≤ 1)
    (hfaber : y ≤ (2*k)*r^T/(1-r^(T+1))) : y ≤ 11*r^T := by
  have h : r < 1 := by linarith
  have hh := (le_div_iff₀ (by linarith : 0 < 1-r)).1 hk
  have h5 : k ≤ 5 := by
    by_contra! h'
    have z := mul_pos (show 0 < k-5 by linarith) (show 0 < 1-r by linarith)
    nlinarith
  have v := cap_estimate T hr h hreturn hfaber
  have w : 2*k+r ≤ 11 := by linarith
  exact v.trans (mul_le_mul_of_nonneg_right w (pow_nonneg hr.le T))

/-- Large-radius branch. The cutoff k satisfies r^(-k)<5/2. The operator
    estimate for the filtered polynomial is an explicit input. -/
theorem envelope_after_cutoff (R : ℕ → ℝ) (k T : ℕ) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) (hcut : 1 ≤ (5/2)*r^k) (ret : ∀ n, R n ≤ 1)
    (hfilt : ∀ n, R (k+n) ≤ envelopeK*r^n/(1-r^(n+1))) :
    R T ≤ 14*r^T := by
  rcases le_or_gt k T with hk | hk
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hb := cap_estimate n hr hr1 (ret (k+n)) (hfilt n)
    have hn : 0 ≤ r^n := pow_nonneg hr.le _
    have h1 := mul_le_mul_of_nonneg_right hcut hn
    have h2 : envelopeK+r ≤ envelopeK+1 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hn
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ envelopeK+1 by linarith [envelopeK_pos])
    have h5 := mul_le_mul_of_nonneg_right constant_fourteen.le (pow_nonneg hr.le (k+n))
    rw [pow_add] at h5 ⊢
    linarith only [hb, h3, h4, h5]
  · have hpow : r^k ≤ r^T := pow_le_pow_of_le_one hr.le hr1.le hk.le
    have h1 := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 5/2)
    nlinarith [ret T, pow_pos hr T]

end QuadraticRate
