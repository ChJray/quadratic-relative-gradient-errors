import PlateauSector
import PlateauSharp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! The open exterior of the actual two-disk hull contains a translated wedge.
The inverse power map parametrizes this wedge by a right half-disk. -/
noncomputable section
namespace ICML.GreenCorner
open Set Metric Real QuadraticRate ICML.PlateauSharp ICML.PlateauEscapeUpper

def opening (δ : ℝ) := 2*(π-arcsin δ)/π

theorem opening_pos (δ : ℝ) : 0<opening δ := by
  unfold opening
  have h := Real.arcsin_le_pi_div_two δ
  exact div_pos (by linarith [Real.pi_pos]) Real.pi_pos

theorem opening_exponent (δ : ℝ) : opening δ * exponent δ=1 := by
  rw [exponent_eq_corner]
  unfold opening
  field_simp [Real.pi_ne_zero, show π-arcsin δ≠0 by linarith [Real.arcsin_le_pi_div_two δ,Real.pi_pos]]

theorem half_angle {u : ℂ} (h : 0≤u.re) : |u.arg|≤π/2 := by
  by_cases hn : u=0
  · simp only [hn,Complex.arg_zero,abs_zero]; positivity
  have hc : 0≤cos u.arg := by
    apply nonneg_of_mul_nonneg_right _ (norm_pos_iff.mpr hn)
    simpa only [Complex.norm_mul_cos_arg] using h
  apply (Real.strictAntiOn_cos.le_iff_ge (a:=π/2) (b:=|u.arg|)
    ⟨by linarith [Real.pi_pos],by linarith [Real.pi_pos]⟩
    ⟨abs_nonneg _,Complex.abs_arg_le_pi _⟩).1
  simpa only [Real.cos_abs,Real.cos_pi_div_two] using hc

def location (δ h : ℝ) (u : ℂ) : ℂ := -(h:ℂ) - 8*u^(opening δ:ℂ)

theorem location_outside {δ m h : ℝ} (hm : 0<m) (hm1 : m≤1) (hd : 0<δ) (hd1 : δ<1)
    (hh : 0<h) {u : ℂ} (hu : 0≤u.re) : location δ h u ∉ diskHull m 1 δ := by
  let c := Real.sqrt (1-δ^2)
  have hc : 0≤c := Real.sqrt_nonneg _
  have hc1 : c<1 := (Real.sqrt_lt' zero_lt_one).mpr (by nlinarith only [sq_pos_of_pos hd])
  let n := opening δ
  let v : ℂ := -(8*u^(n:ℂ))
  have hn : 0<n := opening_pos δ
  have ht : n*(π/2)=π-arcsin δ := by dsimp [n,opening]; field_simp
  have hA : |n*u.arg|≤π-arcsin δ := by
    rw [abs_mul,abs_of_pos hn,←ht]
    exact mul_le_mul_of_nonneg_left (half_angle hu) hn.le
  have han := Real.arcsin_nonneg.mpr hd.le
  have hoa := Real.arcsin_le_pi_div_two δ
  have hcos : -c ≤ Real.cos (u.arg*n) := by
    have H := Real.strictAntiOn_cos.antitoneOn (a:=|n*u.arg|) (b:=π-arcsin δ)
      ⟨abs_nonneg _, hA.trans (by linarith)⟩
      ⟨by linarith [Real.pi_pos], by linarith⟩ hA
    simpa only [Real.cos_pi_sub,Real.cos_arcsin,Real.cos_abs,mul_comm n] using H
  have vbound : v.re≤c*‖v‖ := by
    have H := mul_le_mul_of_nonneg_left hcos (Real.rpow_nonneg (norm_nonneg u) n)
    simp only [v,Complex.neg_re,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
      zero_mul,sub_zero,Complex.cpow_ofReal_re,norm_neg,norm_mul,Complex.norm_ofNat,
      Complex.norm_cpow_real] 
    nlinarith only [H]
  let z := location δ h u
  have eq : z=v-(h:ℂ) := by dsimp [z,location,v,n]; ring
  have hz : ‖v‖≤‖z‖+h := by
    calc
      _ = ‖z+(h:ℂ)‖ := by rw [eq,sub_add_cancel]
      _ ≤ _ := by simpa only [Complex.norm_of_nonneg hh.le] using norm_add_le z (h:ℂ)
  intro hin
  have H := (disks_in_sector hm hm1 hd.le hd1 hin).2
  change c*‖z‖≤z.re at H
  have he : z.re=v.re-h := by rw [eq,Complex.sub_re,Complex.ofReal_re]
  rw [he] at H
  nlinarith only [H,vbound,mul_le_mul_of_nonneg_left hz hc,mul_pos (sub_pos.mpr hc1) hh]

end ICML.GreenCorner
