import PlateauBarrier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Quantitative positivity of the explicit complex-power barrier at the sharp
corner exponent. -/
noncomputable section
namespace ICML.PlateauCosine
open ICML.PlateauBarrier

/-- Changing the sign of a nonzero complex displacement exchanges the two
absolute angles at the corner. This includes both real rays. -/
theorem abs_arg_neg (z : ℂ) (hz : z ≠ 0) : |(-z).arg| = Real.pi - |z.arg| := by
  rcases lt_trichotomy z.im 0 with h | h | h
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h,
      abs_of_nonneg (show 0 ≤ z.arg+Real.pi by linarith [Complex.neg_pi_lt_arg z]),
      abs_of_neg (Complex.arg_neg_iff.mpr h)]
    ring
  · have heq : z = (z.re:ℂ) := Complex.ext rfl h
    have hr : z.re ≠ 0 := by intro e; apply hz; rw [heq, e]; simp
    rcases lt_or_gt_of_ne hr with hn | hp
    · rw [heq, ← Complex.ofReal_neg, Complex.arg_ofReal_of_nonneg (neg_pos.mpr hn).le,
        Complex.arg_ofReal_of_neg hn]
      simp [abs_of_pos Real.pi_pos]
    · rw [heq, ← Complex.ofReal_neg, Complex.arg_ofReal_of_neg (neg_lt_zero.mpr hp),
        Complex.arg_ofReal_of_nonneg hp.le]
      simp [abs_of_pos Real.pi_pos]
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h,
      abs_of_nonpos (sub_nonpos.mpr (Complex.arg_le_pi z)),
      abs_of_nonneg (Complex.arg_nonneg_iff.mpr h.le)]
    ring

/-- The potentially negative cosine is linear in the angular violation. -/
theorem leading_cosine {α p x G w : ℝ} (hp : 0 < p) (hpα : p*α = Real.pi/2)
    (hx : 0 ≤ x) (hG : 0 ≤ G) (hw : 0 ≤ w) (outside : x-α ≤ G*w) :
    (2/Real.pi)*p*max (α-x) 0 - p*G*w ≤ Real.cos (x*p) := by
  have trig : Real.cos (x*p) = Real.sin (p*(α-x)) := by
    rw [mul_sub, hpα, mul_comm p x, Real.sin_pi_div_two_sub]
  rw [trig]
  rcases le_or_gt x α with h | h
  · rw [max_eq_left (sub_nonneg.mpr h)]
    have positive := Real.mul_le_sin (mul_nonneg hp.le (sub_nonneg.mpr h))
      (show p*(α-x) ≤ Real.pi/2 by nlinarith only [hpα, mul_nonneg hp.le hx])
    linarith [mul_nonneg (mul_nonneg hp.le hG) hw]
  · rw [max_eq_right (sub_nonpos.mpr h.le), mul_zero]
    have H := Real.sin_le (mul_nonneg hp.le (sub_nonneg.mpr h.le))
    have neg : p*(α-x) = -(p*(x-α)) := by ring
    rw [neg, Real.sin_neg]
    nlinarith only [H, mul_le_mul_of_nonneg_left outside hp.le]

theorem correcting_cosine (x : ℝ) (hx : |x| ≤ Real.pi) : (1/2 : ℝ) ≤ Real.cos (x*(1/4)) := by
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi
    (show 0 ≤ |x| *(1/4:ℝ) by positivity)
    (show Real.pi/4 ≤ Real.pi by linarith [Real.pi_pos])
    (show |x| *(1/4:ℝ) ≤ Real.pi/4 by linarith)
  have ab : |x*(1/4:ℝ)| = |x| *(1/4:ℝ) := by rw [abs_mul, abs_of_pos (by norm_num : 0 < (1/4:ℝ))]
  rw [← ab, Real.cos_abs, Real.cos_pi_div_four] at hcos
  nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num), Real.sqrt_nonneg (2:ℝ)]

/-- For pα=π/2 and s=p−1/4, the angular exclusion of the graded disks
implies positivity with slack of order (m/r)^s. -/
theorem barrier_lower {α p s m G C : ℝ} (hp : 0 < p) (hpα : p*α = Real.pi/2)
    (hps : p-s = 1/4) (hm : 0 < m) (hG : 0 ≤ G) (hC : 0 ≤ C) {z : ℂ}
    (hnz : (m:ℂ)-z ≠ 0)
    (outside : |((m:ℂ)-z).arg|-α ≤ G*(m/‖(m:ℂ)-z‖)^s) :
    C*‖(m:ℂ)-z‖^p*((2/Real.pi)*p*max (α-|((m:ℂ)-z).arg|) 0 + (m/‖(m:ℂ)-z‖)^s)
      ≤ (barrier m s p C (2*(p*G+1)) z).re := by
  let Z := (m:ℂ)-z
  let r := ‖Z‖
  let w := (m/r)^s
  let x := Z.arg
  have hr : 0 < r := norm_pos_iff.mpr hnz
  have hw : 0 ≤ w := (Real.rpow_pos_of_pos (div_pos hm hr) s).le
  have hlead := leading_cosine hp hpα (abs_nonneg x) hG hw outside
  have hab : |x*p| = |x| *p := by rw [abs_mul, abs_of_pos hp]
  rw [← hab, Real.cos_abs] at hlead
  have hcor := correcting_cosine x (Complex.abs_arg_le_pi Z)
  have heq : m^s * r^(p-s) = r^p*w := by
    dsimp [w]
    rw [Real.div_rpow hm.le hr.le, Real.rpow_sub hr]
    ring
  have combine : (2/Real.pi)*p*max (α-|x|) 0 + w ≤
      Real.cos (x*p) + (2*(p*G+1))*w*Real.cos (x*(p-s)) := by
    rw [hps]
    have hD : 0 ≤ 2*(p*G+1)*w := by positivity
    nlinarith only [hlead, mul_le_mul_of_nonneg_left hcor hD]
  simp only [barrier, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.cpow_ofReal_re]
  change C*r^p*((2/Real.pi)*p*max (α-|x|) 0 + w) ≤
    C*(r^p*Real.cos (x*p) + (2*(p*G+1)*m^s)*(r^(p-s)*Real.cos (x*(p-s))))
  have H := mul_le_mul_of_nonneg_left combine (mul_nonneg hC (Real.rpow_nonneg hr.le p))
  calc
    _ ≤ C*r^p*(Real.cos (x*p) + (2*(p*G+1))*w*Real.cos (x*(p-s))) := H
    _ = _ := by
      calc
        _ = C*(r^p*Real.cos (x*p) + (2*(p*G+1))*(r^p*w)*Real.cos (x*(p-s))) := by ring
        _ = _ := by rw [← heq]; ring

end ICML.PlateauCosine
