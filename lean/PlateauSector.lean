import PlateauEscapeUpper
import FaberRange

/-! A fixed circular sector suffices for the escape-time upper bound; its
opening angle is exactly twice arcsin δ. -/
noncomputable section
namespace ICML.PlateauEscapeUpper
open Set Metric Real Polynomial QuadraticRate FiniteHorizon.Dynamic

def sector (δ : ℝ) : Set ℂ := {z | ‖z‖≤2 ∧ sqrt (1-δ^2)*‖z‖≤z.re}

theorem sector_angle {δ : ℝ} (hd : 0≤δ) {z : ℂ} (hz : z≠0) :
    z∈sector δ ↔ ‖z‖≤2 ∧ |z.arg|≤arcsin δ := by
  change (_ ∧ _) ↔ _
  apply and_congr_right
  intro _
  rw [← Real.cos_arcsin,←Complex.norm_mul_cos_arg z, mul_comm ‖z‖,
    mul_le_mul_iff_left₀ (norm_pos_iff.mpr hz),←Real.cos_abs z.arg]
  exact (Real.strictAntiOn_cos.le_iff_ge ⟨Real.arcsin_nonneg.mpr hd,(Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos])⟩
    ⟨abs_nonneg _,abs_le.mpr ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩⟩)

private theorem convex_sector (δ : ℝ) : Convex ℝ (sector δ) := by
  intro x hx y hy a b ha hb hab
  have hnorm : ‖a • x+b • y‖ ≤ a*‖x‖+b*‖y‖ := by
    simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb] using norm_add_le (a • x) (b • y)
  refine ⟨hnorm.trans ?_,?_⟩
  · nlinarith only [mul_le_mul_of_nonneg_left hx.1 ha,mul_le_mul_of_nonneg_left hy.1 hb,hab]
  · apply (mul_le_mul_of_nonneg_left hnorm (sqrt_nonneg _)).trans
    simp only [Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    nlinarith only [mul_le_mul_of_nonneg_left hx.2 ha,mul_le_mul_of_nonneg_left hy.2 hb]

theorem disks_in_sector {μ δ : ℝ} (hm : 0<μ) (hgap : μ≤1) (hd : 0≤δ) (hd1 : δ<1) :
    diskHull μ 1 δ ⊆ sector δ := by
  apply convexHull_min _ (convex_sector δ)
  have single (t : ℝ) (ht : 0<t) (ht1 : t≤1) : errorDisk δ t ⊆ sector δ := by
    intro z hz
    change ‖z-(t:ℂ)‖≤δ*t at hz
    have n := norm_sub_norm_le z (t:ℂ)
    rw [Complex.norm_of_nonneg ht.le] at n
    have bound : ‖z‖≤2 := by nlinarith only [n,hz,ht1,mul_le_of_le_one_left ht.le hd1.le]
    refine ⟨bound,?_⟩
    let c := sqrt (1-δ^2)
    have cs : c^2=1-δ^2 := Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr hd1.le) (by linarith : 0≤1+δ)])
    have err := pow_le_pow_left₀ (norm_nonneg _) hz 2
    have r1 := Complex.sq_norm z
    have r2 := Complex.sq_norm (z-(t:ℂ))
    change ‖z‖^2=z.re*z.re+z.im*z.im at r1
    change ‖z-(t:ℂ)‖^2=(z.re-t)*(z.re-t)+(z.im-0)*(z.im-0) at r2
    change c*‖z‖≤z.re
    apply le_of_mul_le_mul_right (a:=t) _ ht
    nlinarith only [err,r1,r2,sq_nonneg (‖z‖-c*t),congrArg (fun u : ℝ => u*t^2) cs]
  exact union_subset (single μ hm hgap) (single 1 zero_lt_one le_rfl)

/-- One degree-T polynomial for the circular sector (independent of μ)
suffices if it grows by a factor eight at the tiny negative shift. -/
theorem strict_improvement_of_sector {μ δ : ℝ} (hm : 0<μ) (hgap : μ<1)
    (hd : 0<δ) (hd1 : δ<1) (T : ℕ) (F : ℝ[X]) (deg : F.natDegree≤T)
    (sectorBound : ConvexFaberBound (sector δ) F)
    (at0 : |F.eval 0|≤2) (atShift : 8≤|F.eval (-(μ*(1-δ)/16))|) :
    (1/2:ℝ)^2∈fixedGuarantees (T-1) μ 1 δ ∧
    sSup (primalValues (T-1) μ 1 δ)≤(1/2:ℝ)^2 ∧
    (1/2:ℝ)∈seededSpanGuarantees (T-1) μ 1 δ := by
  apply strict_improvement_of_one_polynomial hm hgap hd hd1 T F deg _ at0 atShift
  apply energyFaber_of_convex hm hgap hd.le
  intro V _ _ _ C h
  exact sectorBound V C (fun x y unit => disks_in_sector hm hgap.le hd.le hd1 (h x y unit))

end ICML.PlateauEscapeUpper
