import FaberVerifiedContact
import FaberVerifiedPolynomial
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Complex.RealDeriv

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Complex Function
open scoped ComplexConjugate InnerProductSpace

theorem DiskChart.recenter_g_physical {K : Set ℂ} {a c : ℂ} (A : DiskChart K a)
    (hK : IsCompact K) (ha : a∈K) (hc : c∈K) {w : ℂ} (hw : w∈ball (0:ℂ) 1) (hn : w≠0) :
    (A.recenter hK ha hc).g w=(A.physical w-c)⁻¹ := by
  change A.g w/(1+(a-c)*A.g w)=(a+(A.g w)⁻¹-c)⁻¹
  have e := A.g_ne hw hn
  rw [show a+(A.g w)⁻¹-c=(1+(a-c)*A.g w)/(A.g w) by field_simp [e]; ring,inv_div]

/-- Radial rate of growth expressed in terms of the positive logarithmic
derivative, valid along every complex ray, including unnormalized charts. -/
theorem DiskChart.radial_log {K : Set ℂ} {a : ℂ} (A : DiskChart K a) {η : ℂ} (hη : ‖η‖=1)
    {s : ℝ} (hs : 0<s) (hs1 : s<1) :
    HasDerivAt (fun u : ℝ => Real.log (‖A.g ((u:ℂ)*η)‖^2) / 2) ((A.logDerivative ((s:ℂ)*η)).re/s) s := by
  let w := (s:ℂ)*η
  have nw : ‖w‖=s := by rw [show ‖w‖=‖(s:ℂ)‖*‖η‖ from norm_mul ..,hη,Complex.norm_of_nonneg hs.le,mul_one]
  have wn : w≠0 := norm_pos_iff.mp (nw ▸ hs)
  have hw : w∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (nw ▸ hs1)
  have gw := A.g_ne hw wn
  have lin : HasDerivAt (fun u : ℂ => u*η) η (s:ℂ) := by simpa using (hasDerivAt_id (s:ℂ)).mul_const η
  have derivAlong :=  ((A.diff_g.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.comp (s:ℂ) lin).comp_ofReal
  have d := (derivAlong.norm_sq.log (pow_ne_zero _ (norm_ne_zero_iff.mpr gw))).div_const 2
  convert d using 1
  rw [A.logDerivative_eq wn,Complex.inner]
  change (w*deriv A.g w / A.g w).re / s =
    2*(deriv A.g w * η * conj (A.g w)).re / ‖A.g w‖^2 / 2
  rw [←Complex.normSq_eq_norm_sq,show w*deriv A.g w=(s:ℂ)*(deriv A.g w*η) by dsimp only [w]; ring]
  simp only [Complex.div_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im,zero_mul,sub_zero,zero_add]
  field_simp [hs.ne',(Complex.normSq_pos.mpr gw).ne']; ring

/-- If a later radial sample grows more than the indicated sub-power of the
boundary pole, some intermediate point must attain the corresponding
normalized Harnack mass. -/
theorem DiskChart.radial_peak {K : Set ℂ} {a : ℂ} (A : DiskChart K a) {η : ℂ} (hη : ‖η‖=1)
    {b t β : ℝ} (hb : 0<b) (hbt : b<t) (ht : t<1) (hβ : 0≤β)
    (increase : Real.log (‖A.g ((b:ℂ)*η)‖^2)/2 + β*Real.log (1-b) <
      Real.log (‖A.g ((t:ℂ)*η)‖^2)/2 + β*Real.log (1-t)) :
    ∃ s∈Ioo b t, b*β ≤ (1-s)*(A.logDerivative ((s:ℂ)*η)).re := by
  let f := fun u : ℝ => Real.log (‖A.g ((u:ℂ)*η)‖^2)/2 + β*Real.log (1-u)
  let d := fun u : ℝ => (A.logDerivative ((u:ℂ)*η)).re/u - β/(1-u)
  have der (u : ℝ) (hu : u∈Icc b t) : HasDerivAt f (d u) u := by
    have ru := A.radial_log hη (hb.trans_le hu.1) (hu.2.trans_lt ht)
    have hlog := (((hasDerivAt_const u (1:ℝ)).sub (hasDerivAt_id u)).log (sub_ne_zero.mpr (hu.2.trans_lt ht).ne')).const_mul β
    convert ru.add hlog using 1 <;> simp [f,d] <;> ring
  obtain ⟨s,hs,eq⟩ := exists_hasDerivAt_eq_slope f d hbt (fun u hu => (der u hu).continuousAt.continuousWithinAt)
    (fun u hu => der u (Ioo_subset_Icc_self hu))
  have positive : 0<d s := by rw [eq]; exact div_pos (sub_pos.mpr increase) (sub_pos.mpr hbt)
  have sp : 0<s := hb.trans hs.1
  have s1 := sub_pos.mpr (hs.2.trans ht)
  have m := (div_lt_div_iff₀ s1 sp).mp (sub_pos.mp positive)
  exact ⟨s,hs,(mul_le_mul_of_nonneg_right hs.1.le hβ).trans (by linarith)⟩

end QuadraticRate.ExteriorChart
