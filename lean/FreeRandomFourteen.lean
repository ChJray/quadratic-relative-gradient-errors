import FaberExactFourteen
import FreeRandomSuccessUpper

noncomputable section
namespace QuadraticRate
open FiniteHorizon.Dynamic
open private QuadraticRate.filtered_cap from FaberEnvelope

private theorem envelope_after_cutoff_tight (R : ℕ → ℝ) (k T : ℕ) {r : ℝ} (hr : 0 < r)
    (hr1 : r < 1) (hcut : 1 ≤ (5/2)*r^k) (ret : ∀ n, R n ≤ 1)
    (hfilt : ∀ n, R (k+n) ≤ envelopeK*r^n/(1-r^(n+1))) :
    R T ≤ (max 11 ((5/2)*(envelopeK+1)))*r^T := by
  rcases le_or_gt k T with hk | hk
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hb := cap_estimate n hr hr1 (ret (k+n)) (hfilt n)
    have hn : 0 ≤ r^n := pow_nonneg hr.le _
    have h1 := mul_le_mul_of_nonneg_right hcut hn
    have h2 : envelopeK+r ≤ envelopeK+1 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hn
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ envelopeK+1 by linarith [envelopeK_pos])
    have h5 := mul_le_mul_of_nonneg_right (le_max_right (11:ℝ) ((5/2)*(envelopeK+1))) (pow_nonneg hr.le (k+n))
    rw [pow_add] at h5 ⊢
    linarith only [hb, h3, h4, h5]
  · have hpow : r^k ≤ r^T := pow_le_pow_of_le_one hr.le hr1.le hk.le
    have h1 := mul_le_mul_of_nonneg_left hpow (by norm_num : (0:ℝ) ≤ 5/2)
    have widen := mul_le_mul_of_nonneg_right (le_max_left (11:ℝ) ((5/2)*(envelopeK+1))) (pow_nonneg hr.le T)
    nlinarith [ret T, pow_pos hr T]

private theorem faber_polynomial_envelope_tight {μ L δ r : ℝ} (hm : 0<μ) (hL : μ<L) (hd : δ<1)
    (hr : 0<r) (hr1 : r<1) (H : FaberInputs μ L δ r) (T : ℕ) :
    FixedPolynomialCap T μ L δ ((max 11 ((5/2)*(envelopeK+1)))*r^T) := by
  rcases le_or_gt r (2/3) with small|large
  · obtain ⟨pos,inv⟩ := faber_inverse T hr hr1 (H.near_lower T)
    let k := Real.sqrt (L/μ)
    have cand := cap_min (small_candidate hm (hm.trans hL).le T (H.F T) (H.degree T)
      (H.energy T) (abs_pos.mp pos))
    apply cap_mono cand
    let y := min 1 (2*k/|(H.F T).eval 0|)
    have haux : y≤(2*k)*r^T/(1-r^(T+1)) := by
      apply (min_le_right _ _).trans
      simpa only [div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left inv
        (show 0≤2*k by dsimp [k]; positivity)
    exact (small_radius T hr small (H.small_similarity small) (min_le_left _ _) haux).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.le T))
  · obtain ⟨s,hs,sc,ext⟩ := H.large_scale large
    obtain ⟨k,lower,upper⟩ := faber_cutoff hr hr1
    let R : ℕ→ℝ := fun j => if k≤j then min 1 (envelopeK*r^(j-k)/(1-r^((j-k)+1))) else 1
    have feasible : FixedPolynomialCap T μ L δ (R T) := by
      by_cases h : k≤T
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
        simpa [R] using cap_min (QuadraticRate.filtered_cap μ L δ r s hr hr1 hm hd hs sc H ext k n upper)
      · simpa [R,h] using cap_anchor T μ L δ
    apply cap_mono feasible
    apply envelope_after_cutoff_tight R k T hr hr1 lower
    · intro j; dsimp [R]; split <;> simp
    · intro j; simp [R]


namespace ExteriorChart

/-- The strict scalar margin within the rounded constant 14 is available
before passing from a fixed polynomial to an actual changing-report policy. -/
theorem physical_fourteen_strict {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ)
    (hu : δ<1) (T : ℕ) :
    sSup (primalValues T μ L δ)<(14*(greenRate hm hg hd)^T)^2 := by
  let r := greenRate hm hg hd
  let C := max 11 ((5/2)*(envelopeK+1))
  have hC : C<14 := max_lt (by norm_num) constant_fourteen
  have hC0 : 0≤C := (by norm_num : (0:ℝ)≤11).trans (le_max_left _ _)
  have hr := greenRate_bounds hm hg hd hu
  have H := physicalClassicalFaber hm hg hd hu
  obtain ⟨p,hp,deg,bound⟩ := faber_polynomial_envelope_tight hm hg hu hr.1 hr.2
    (H.inputs hm hg hd.le hu hr.1 hr.2) T
  have v := (ICML.PolynomialPolicy.value_upper_of_fixed hm hg hd
    (ICML.PolynomialPolicy.fixed_polynomial_guarantee p deg hp bound)).2.2
  exact v.trans_lt ((sq_lt_sq₀ (mul_nonneg hC0 (pow_nonneg hr.1.le _)) (mul_nonneg (by norm_num) (pow_nonneg hr.1.le _))).mpr
    (mul_lt_mul_of_pos_right hC (pow_pos hr.1 T)))

/-- At each horizon a deterministic span algorithm meets the manuscript's
literal factor 14 against conditional RMS errors, and hence against pointwise
adversaries. The same target admits probability-one pointwise success. -/
theorem physical_fourteen_policy {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ)
    (hu : δ<1) (T : ℕ) :
    let target := (14*(greenRate hm hg hd)^T)^2
    target∈conditionalSpanGuarantees T μ L δ ∧ target∈randomFreeConditional T μ L δ ∧
      randomPointwiseSuccess T μ L δ target 1 := by
  intro target
  have h := physical_fourteen_strict hm hg hd hu T
  exact ⟨conditional_span_above_nonnegative_error hm hg hd.le h,randomFreeConditional_upper hm hg hd.le h,
    pointwise_success_above_primal hm hg hd.le le_rfl h⟩
end ExteriorChart
end QuadraticRate
