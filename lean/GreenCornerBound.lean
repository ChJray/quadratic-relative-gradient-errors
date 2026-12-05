import GreenCornerGeometry
import GreenSchur
import FaberClassical

noncomputable section
namespace ICML.GreenCorner
open Set Metric Real QuadraticRate ICML.PlateauSharp ICML.PlateauEscapeUpper

/-- Maximum-modulus barrier on the right half-disk. The outer semicircle
is uniformly far from the spectrum, while the diameter lies in the exterior. -/
theorem barrier {δ m h : ℝ} (hm : 0<m) (hm1 : m≤1) (hd : 0<δ) (hd1 : δ<1)
    (hh : 0<h) (hh1 : h≤1) {f : ℂ→ℂ} (H : ExteriorSchur (diskHull m 1 δ) f)
    {u : ℂ} (hur : 0<u.re) (hun : ‖u‖<1) :
    ‖f (location δ h u)‖ * Real.exp (Real.log 2*u.re) ≤ 1 := by
  let U : Set ℂ := ball 0 1 ∩ {v | 0<v.re}
  let F : ℂ→ℂ := fun v => f (location δ h v) * Complex.exp ((Real.log 2:ℂ)*v)
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_re)
  have cln : closure U ⊆ closedBall 0 1 :=
    closure_minimal (fun _ hv => ball_subset_closedBall hv.1) isClosed_closedBall
  have clr : closure U ⊆ {v : ℂ | 0≤v.re} :=
    closure_minimal (by intro v hv; exact (show 0<v.re from hv.2).le) (isClosed_le continuous_const Complex.continuous_re)
  have loc {v : ℂ} (hv : 0<v.re) : DifferentiableAt ℂ (location δ h) v := by
    exact (differentiableAt_const _).sub ((differentiableAt_const _).mul
      (differentiableAt_id.cpow_const (Or.inl hv)))
  have locc {v : ℂ} (hv : 0≤v.re) : ContinuousAt (location δ h) v := by
    exact continuousAt_const.sub (continuousAt_const.mul
      (Complex.continuousAt_cpow_const_of_re_pos (Or.inl hv) (opening_pos δ)))
  have out {v : ℂ} (hv : 0≤v.re) := location_outside hm hm1 hd hd1 hh hv
  have analytic : DiffContOnCl ℂ F U := by
    constructor
    · intro v hv
      exact (((H.regular _ (out hv.2.le)).comp _ (loc hv.2)).mul
        (Complex.differentiableAt_exp.comp v ((differentiableAt_const _).mul differentiableAt_id))).differentiableWithinAt
    · intro v hv
      exact (((H.regular _ (out (clr hv))).continuousAt.comp (locc (clr hv))).mul
        (Complex.continuous_exp.continuousAt.comp (continuousAt_const.mul continuousAt_id))).continuousWithinAt
  have normF (v : ℂ) : ‖F v‖=‖f (location δ h v)‖*Real.exp (Real.log 2*v.re) := by
    simp only [F,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,
      Complex.ofReal_im,zero_mul,sub_zero]
  have bdy (v : ℂ) (hv : v∈frontier U) : ‖F v‖≤1 := by
    have hc := frontier_subset_closure hv
    have vr : 0≤v.re := clr hc
    have vn : ‖v‖≤1 := mem_closedBall_zero_iff.mp (cln hc)
    have outside : v∉U := by
      simpa only [hU.interior_eq] using hv.2
    rw [normF]
    by_cases zero : v.re=0
    · simpa [zero] using (H.into _ (out vr)).le
    have one : ‖v‖=1 := le_antisymm vn (le_of_not_gt (fun lt => outside
      ⟨mem_ball_zero_iff.mpr lt, lt_of_le_of_ne vr (Ne.symm zero)⟩))
    have far : 8 ≤ ‖location δ h v‖+h := by
      have eq : 8*v^(opening δ:ℂ) = -(location δ h v) - (h:ℂ) := by unfold location; ring
      have tri := norm_sub_le (-(location δ h v)) (h:ℂ)
      rw [←eq,norm_neg,Complex.norm_of_nonneg hh.le,norm_mul,Complex.norm_ofNat,
        Complex.norm_cpow_real,one,Real.one_rpow,mul_one] at tri
      exact tri
    have fb := far_bound H (fun z hz => (disks_in_sector hm hm1 hd.le hd1 hz).1)
      (show 2<‖location δ h v‖ by linarith)
    have half : ‖f (location δ h v)‖≤1/2 := fb.trans ((div_le_iff₀ (by linarith)).mpr (by linarith))
    have exp2 : Real.exp (Real.log 2*v.re)≤2 := by
      calc
        _ ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr (by simpa using mul_le_mul_of_nonneg_left ((Complex.re_le_norm v).trans vn) (Real.log_nonneg (by norm_num : (1:ℝ)≤2)))
        _ = 2 := Real.exp_log (by norm_num)
    nlinarith only [mul_le_mul half exp2 (Real.exp_pos _).le (by norm_num)]
  rw [←normF]
  exact Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_left)
    analytic bdy (subset_closure ⟨mem_ball_zero_iff.mpr hun,hur⟩)

/-- The absolute constant works simultaneously for all positive noise levels.
At an exterior Riemann coordinate this estimates 1 - 1 / |Φ(0)|. -/
theorem uniform_deficit {δ m : ℝ} (hm : 0<m) (hm1 : m≤1) (hd : 0<δ) (hd1 : δ<1)
    {f : ℂ→ℂ} (H : ExteriorSchur (diskHull m 1 δ) f) :
    Real.log 2/192 * (m*(1-δ))^(exponent δ) ≤ 1-‖f 0‖ := by
  let a := m*(1-δ)
  let p := exponent δ
  have ha : 0<a := mul_pos hm (sub_pos.mpr hd1)
  have ha1 : a≤1 := (mul_le_mul_of_nonneg_left (show 1-δ≤1 by linarith) hm.le).trans (by simpa using hm1)
  have hangle := Real.arccos_nonneg δ
  have hpi := Real.pi_pos
  have hp : 0<p := by dsimp [p,exponent]; positivity
  have hp1 : p≤1 := by
    apply (inv_le_one₀ (by positivity : 0<1+2*arccos δ/π)).mpr
    linarith [div_nonneg (mul_nonneg (show (0:ℝ)≤2 by norm_num) (Real.arccos_nonneg δ)) Real.pi_pos.le]
  let u := (a/32)^p
  have ux : 0<u := Real.rpow_pos_of_pos (by linarith) _
  have uy : u<1 := Real.rpow_lt_one (by linarith) (by linarith) hp
  have castn : ‖(u:ℂ)‖<1 := by simpa only [Complex.norm_of_nonneg ux.le] using uy
  have pu : u^(opening δ) = a/32 := by
    dsimp [u]
    rw [←Real.rpow_mul (by linarith),mul_comm p,opening_exponent,Real.rpow_one]
  have at_u : location δ (a/4) (u:ℂ)=-(a:ℂ)/2 := by
    unfold location
    rw [←Complex.ofReal_cpow ux.le,pu]
    push_cast
    ring
  have bar := barrier hm hm1 hd hd1 (h:=a/4) (by linarith) (by linarith) H
    (u:=(u:ℂ)) ux castn
  rw [at_u,Complex.ofReal_re] at bar
  have outside (v : ℂ) (hv : v ∈ ball (0:ℂ) 1) : (a:ℂ)*v∉diskHull m 1 δ := by
    intro hin
    have hin' := diskHull_right_half_plane hm1 hd1.le hin
    change a ≤ ((a:ℂ)*v).re at hin'
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hin'
    have hvr := (Complex.re_le_norm v).trans_lt (mem_ball_zero_iff.mp hv)
    nlinarith only [hin', mul_pos ha (sub_pos.mpr hvr)]
  have dd := half_deficit (fun v => f ((a:ℂ)*v))
    (fun v hv => ((H.regular _ (outside v hv)).comp v ((differentiableAt_const _).mul differentiableAt_id)).differentiableWithinAt)
    (fun v hv => H.into _ (outside v hv)) (-1/2) (by norm_num [norm_div])
  simp only [mul_zero,show (a:ℂ)*(-1/2)=-(a:ℂ)/2 by ring] at dd
  let x := Real.log 2*u
  have logpos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have x0 : 0≤x := mul_nonneg logpos.le ux.le
  have x1 : x≤1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    dsimp [x]; nlinarith [mul_le_mul_of_nonneg_left uy.le logpos.le]
  have bar' : ‖f (-(a:ℂ)/2)‖*(x+1)≤1 :=
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) (norm_nonneg _)).trans bar
  have deficit : x ≤ 2*(1-‖f (-(a:ℂ)/2)‖) := by
    have hsmall : ‖f (-(a:ℂ)/2)‖≤1 := by nlinarith [mul_nonneg (norm_nonneg (f (-(a:ℂ)/2))) x0]
    nlinarith only [bar',mul_nonneg (sub_nonneg.mpr x1) (sub_nonneg.mpr hsmall)]
  have scale : a^p ≤ 32*u := by
    have hu : u=a^p/(32:ℝ)^p := Real.div_rpow ha.le (by norm_num) _
    have E : a^p=u*(32:ℝ)^p := (eq_div_iff (Real.rpow_pos_of_pos (by norm_num) _).ne').mp hu |>.symm
    rw [E,mul_comm]
    apply mul_le_mul_of_nonneg_right _ ux.le
    simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤32) hp1)
  change Real.log 2/192*a^p ≤ 1-‖f 0‖
  dsimp [x] at deficit
  nlinarith only [mul_le_mul_of_nonneg_left scale logpos.le,dd,deficit]

end ICML.GreenCorner
