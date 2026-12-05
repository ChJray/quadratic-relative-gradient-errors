import FaberVerifiedExterior
import FaberVerifiedRate

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Complex Function

def joukowski (μ L : ℝ) (w : ℂ) : ℂ :=
  ((L+μ)/2:ℝ) + ((L-μ)/4:ℝ)*(w+w⁻¹)

private theorem fibers {u w : ℂ} (un : u≠0) (wn : w≠0) (e : u+u⁻¹=w+w⁻¹) :
    u=w ∨ u*w=1 := by
  have h : (u-w)*(u*w-1)=0 := by
    field_simp at e
    linear_combination e
  simpa only [mul_eq_zero,sub_eq_zero] using h

private theorem hull_segment {μ L : ℝ} (hm : 0<μ) (hg : μ<L) :
    diskHull μ L 0 = (fun t : ℝ => (t:ℂ)) '' Icc μ L := by
  rw [ICML.PositiveRate.hull_is_disk_family μ L 0 hm hg]
  ext z
  constructor
  · rintro ⟨⟨t,u⟩,rfl⟩
    have z : u.val=0 := by simpa using u.property
    exact ⟨t,t.property,by change (t.val:ℂ)=(t.val:ℂ)*(1+u.val); simp [z]⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨⟨t,ht⟩,⟨0,mem_closedBall_self le_rfl⟩⟩,by change (t:ℂ)*(1+0)=t; simp⟩

private theorem jouk_circle {μ L : ℝ} (hg : μ<L) :
    joukowski μ L '' {w | ‖w‖=1} = (fun t : ℝ => (t:ℂ)) '' Icc μ L := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    change ‖w‖=1 at hw
    have b := abs_le.mp ((Complex.abs_re_le_norm w).trans_eq hw)
    refine ⟨(L+μ)/2+(L-μ)/2*w.re,⟨?_,?_⟩,?_⟩
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hg.le) (by linarith [b.1] : 0≤1+w.re)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hg.le) (by linarith [b.2] : 0≤1-w.re)]
    · unfold joukowski
      rw [Complex.inv_eq_conj hw,Complex.add_conj]; push_cast; ring
  · rintro ⟨t,ht,rfl⟩
    let x := (2*t-(L+μ))/(L-μ)
    have xp : -1≤x := (le_div_iff₀ (sub_pos.mpr hg)).mpr (by linarith [ht.1])
    have xm : x≤1 := (div_le_iff₀ (sub_pos.mpr hg)).mpr (by linarith [ht.2])
    let w : ℂ := ⟨x, Real.sqrt (1-x^2)⟩
    have hs := Real.sq_sqrt (by nlinarith [mul_nonneg (sub_nonneg.mpr xm) (by linarith : 0≤1+x)] : 0≤1-x^2)
    have hw : ‖w‖=1 := by
      have st := Complex.sq_norm w
      change ‖w‖^2 = x*x+Real.sqrt (1-x^2)*Real.sqrt (1-x^2) at st
      nlinarith [norm_nonneg w]
    refine ⟨w,hw,?_⟩
    unfold joukowski
    rw [Complex.inv_eq_conj hw,Complex.add_conj]
    change _+_*(((2*x:ℝ):ℂ))=(t:ℂ)
    have b : (L+μ)/2+(L-μ)/4*(2*x)=t := by dsimp [x]; field_simp [(sub_pos.mpr hg).ne']; ring
    exact_mod_cast b

/-- The normalized inverse exterior map of the zero-noise physical hull has
positive leading coefficient (L-μ)/4 and the Chebyshev rate at zero. -/
theorem segment_exterior_chart {μ L : ℝ} (hm : 0<μ) (hg : μ<L) :
    let K := diskHull μ L 0
    let U := {t : ℂ | 1<‖t‖}
    let G := joukowski μ L
    let r := (Real.sqrt L-Real.sqrt μ)/(Real.sqrt L+Real.sqrt μ)
    ∃ Φ : ℂ→ℂ, BijOn G U Kᶜ ∧ BijOn Φ Kᶜ U ∧ InvOn Φ G U Kᶜ ∧
      DifferentiableOn ℂ G U ∧ DifferentiableOn ℂ Φ Kᶜ ∧
      Tendsto (fun w => G w/w) (Bornology.cobounded ℂ) (𝓝 (((L-μ)/4:ℝ):ℂ)) ∧
      0<(L-μ)/4 ∧ ‖Φ 0‖⁻¹=r := by
  intro K U G r
  have bd : G '' {w | ‖w‖=1} = K := (jouk_circle hg).trans (hull_segment hm hg).symm
  let s : ℂ := ((L-μ)/4:ℝ)
  let a : ℂ := ((L+μ)/2:ℝ)
  have sp : 0<(L-μ)/4 := by linarith
  have sn : s≠0 := Complex.ofReal_ne_zero.mpr sp.ne'
  have inj {u w : ℂ} (e : G u=G w) : u+u⁻¹=w+w⁻¹ := by
    change a+s*(u+u⁻¹)=a+s*(w+w⁻¹) at e
    exact mul_left_cancel₀ sn (add_left_cancel e)
  have wn {w : ℂ} (hw : w∈U) : w≠0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have bij : BijOn G U Kᶜ := by
    refine ⟨?_,?_,?_⟩
    · intro w hw h
      obtain ⟨u,hu,he⟩ := bd.symm ▸ h
      change ‖u‖=1 at hu
      rcases fibers (wn hw) (norm_pos_iff.mp (hu.symm ▸ zero_lt_one)) (inj he.symm) with eq|prod
      · exact (show 1<‖w‖ from hw).ne' (eq ▸ hu)
      · have E := congrArg norm prod
        rw [norm_mul,hu,mul_one,norm_one] at E
        exact (show 1<‖w‖ from hw).ne' E
    · intro u hu w hw e
      rcases fibers (wn hu) (wn hw) (inj e) with eq|prod
      · exact eq
      · have E := congrArg norm prod
        rw [norm_mul,norm_one] at E
        exact ((one_lt_mul_of_lt_of_le hu (le_of_lt hw)).ne' E).elim
    · intro z hz
      let y := (z-a)/s
      let q : ℂ := (y^2-4)^((2:ℂ)⁻¹)
      have hq : q^2=y^2-4 := Complex.cpow_nat_inv_pow _ (by decide)
      let u := (y+q)/2
      let w := (y-q)/2
      have prod : u*w=1 := by dsimp [u,w]; linear_combination -hq/4
      have un : u≠0 := left_ne_zero_of_mul_eq_one prod
      have ww : w≠0 := right_ne_zero_of_mul_eq_one prod
      have ui : u⁻¹=w := by field_simp; linear_combination -prod
      have wi : w⁻¹=u := by rw [←ui,inv_inv]
      have Gu : G u=z := by change a+s*(u+u⁻¹)=z; rw [ui]; dsimp [u,w,y]; field_simp; ring
      have Gw : G w=z := by change a+s*(w+w⁻¹)=z; rw [wi,←ui,add_comm (u⁻¹) u]; exact Gu
      rcases lt_trichotomy ‖u‖ 1 with small|unit|big
      · exact ⟨w,by change 1<‖w‖; rw [←ui,norm_inv]; exact (one_lt_inv₀ (norm_pos_iff.mpr un)).mpr small,Gw⟩
      · exact (hz (bd ▸ ⟨u,unit,Gu⟩)).elim
      · exact ⟨u,big,Gu⟩
  let Φ := invFunOn G U
  have inv : InvOn Φ G U Kᶜ := bij.invOn_invFunOn
  have hU : IsOpen U := isOpen_lt continuous_const continuous_norm
  have dG : DifferentiableOn ℂ G U := by
    intro w hw
    exact ((differentiableAt_id.add (differentiableAt_inv (wn hw))).const_mul s |>.const_add a).differentiableWithinAt
  have dΦ : DifferentiableOn ℂ Φ Kᶜ := by
    intro z hz
    obtain ⟨w,hw,rfl⟩ := bij.surjOn hz
    obtain ⟨p,hp⟩ := dG.analyticOnNhd hU w hw
    exact (hp.hasStrictDerivAt.to_local_left_inverse (by
      rw [←hp.hasDerivAt.deriv]; exact deriv_ne_zero_of_inj hU dG bij.injOn hw)
      (Filter.Eventually.mono (hU.mem_nhds hw) (fun _ hu => inv.1 hu))).hasDerivAt.differentiableAt.differentiableWithinAt
  have norminf : Tendsto (fun w => G w/w) (Bornology.cobounded ℂ) (𝓝 s) := by
    have t := tendsto_inv₀_cobounded (α:=ℂ)
    have tt := (t.const_mul a).add ((t.mul t).const_add 1 |>.const_mul s)
    apply (show Tendsto (fun w : ℂ => a*w⁻¹+s*(1+w⁻¹*w⁻¹)) _ (𝓝 s) by simpa using tt).congr'
    filter_upwards [(show {0}ᶜ ∈ Bornology.cobounded ℂ from (isCompact_singleton (x:=(0:ℂ))).isBounded)] with w hw
    change w≠0 at hw
    change _=(a+s*(w+w⁻¹))/w
    field_simp
  have m := Real.sqrt_pos.mpr hm
  have l := Real.sqrt_lt_sqrt hm.le hg
  have rp : 0<r := div_pos (sub_pos.mpr l) (by positivity)
  have r1 : r<1 := (div_lt_one (by positivity)).mpr (by linarith)
  have co : ‖(-(r:ℂ))⁻¹‖ = r⁻¹ := by rw [norm_inv,norm_neg,Complex.norm_of_nonneg rp.le]
  have near : (-(r:ℂ))⁻¹ ∈U := by change 1<‖(-(r:ℂ))⁻¹‖; rw [co]; exact (one_lt_inv₀ rp).mpr r1
  have val : G (-(r:ℂ))⁻¹ = 0 := by
    have H : (L+μ)/2+(L-μ)/4*((-r)⁻¹+(-r))=0 := by
      let d := Real.sqrt L
      let b := Real.sqrt μ
      have dd : d^2=L := Real.sq_sqrt (hm.le.trans hg.le)
      have bb : b^2=μ := Real.sq_sqrt hm.le
      have p : d+b≠0 := (add_pos (Real.sqrt_pos.mpr (hm.trans hg)) m).ne'
      have q : d-b≠0 := (sub_pos.mpr l).ne'
      change (L+μ)/2+(L-μ)/4*((-((d-b)/(d+b)))⁻¹+-((d-b)/(d+b)))=0
      rw [←dd,←bb]
      rw [inv_neg,inv_div]
      field_simp [p,q]
      ring
    change _+_*((-(r:ℂ))⁻¹+(-(r:ℂ))⁻¹⁻¹)=0
    rw [inv_inv]
    exact_mod_cast H
  refine ⟨Φ,bij,bij.symm inv.symm,inv,dG,dΦ,norminf,sp,?_⟩
  rw [←val,inv.1 near,co,inv_inv]

#print axioms segment_exterior_chart
end QuadraticRate.ExteriorChart
