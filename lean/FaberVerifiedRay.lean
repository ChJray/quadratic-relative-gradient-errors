import FaberVerifiedReality
import FaberClassical

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Complex Function
open scoped ComplexConjugate

/-- Changing the center for inversion preserves the actual exterior
reciprocal map, including its angular phase. -/
theorem DiskChart.recenter_reciprocal {K : Set ℂ} {a b : ℂ} (C : DiskChart K a)
    (hK : IsCompact K) (ha : a∈K) (hb : b∈K) {z : ℂ} (hz : z∉K) :
    (C.recenter hK ha hb).reciprocal z = C.reciprocal z := by
  change C.f ((z-b)⁻¹/(1+(b-a)*(z-b)⁻¹)) = C.f ((z-a)⁻¹)
  apply congrArg C.f
  have za : z-a ≠ 0 := fun h => hz ((sub_eq_zero.mp h) ▸ ha)
  have zb : z-b ≠ 0 := fun h => hz ((sub_eq_zero.mp h) ▸ hb)
  have h : 1+(b-a)*(z-b)⁻¹=(z-a)/(z-b) := by field_simp [zb]; ring
  rw [h,div_div_eq_mul_div,inv_mul_cancel₀ zb,one_div]

/-- Build the exact radial distortion witness from the conformal map,
real symmetry, and positivity of its logarithmic derivative. -/
def DiskChart.faberRay {K : Set ℂ} {a r : ℝ} (C : DiskChart K a) (hK : IsCompact K)
    (hk : Convex ℝ K) (hs : MapsTo conj K K) (ha : (a:ℂ)∈K) (ha0 : 0<a) (hz : (0:ℂ)∉K)
    (mark : C.reciprocal 0= -(r:ℂ)) (hr : 0<r) (h1 : r<1) :
    FaberRay (fun z => (C.reciprocal z)⁻¹) a r := by
  let I := Icc (r^3) r
  have h3 : r^3<r := by nlinarith [mul_pos hr (sub_pos.mpr h1),mul_pos (sq_pos_of_pos hr) (sub_pos.mpr h1)]
  have hrI : r∈I := ⟨h3.le,le_rfl⟩
  have h3I : r^3∈I := ⟨le_rfl,h3.le⟩
  have pos {t : ℝ} (ht : t∈I) : 0<t := (pow_pos hr _).trans_le ht.1
  have inside {t : ℝ} (ht : t∈I) : -(t:ℂ)∈ball (0:ℂ) 1 :=
    mem_ball_zero_iff.mpr (by rw [norm_neg,Complex.norm_of_nonneg (pos ht).le]; exact ht.2.trans_lt h1)
  let z := fun t : ℝ => C.g (-(t:ℂ))
  let x := fun t : ℝ => (z t).re
  have realZ {t : ℝ} (ht : t∈I) : (x t:ℂ)=z t := by
    simpa only [x,z,Complex.ofReal_neg] using C.real_g hK hs ha hz mark (t := -t)
      (by simpa only [Complex.ofReal_neg] using mem_ball_zero_iff.mp (inside ht))
  have nz {t : ℝ} (ht : t∈I) : z t≠0 := by
    intro eqn
    have eq := C.bij_g.injOn (inside ht) (mem_ball_self zero_lt_one) (eqn.trans C.g_zero.symm)
    have t0 : t=0 := by exact_mod_cast (neg_eq_zero.mp eq)
    exact (pos ht).ne' t0
  have base : z r=(- (a:ℂ))⁻¹ := by
    change C.g (-(r:ℂ))=_
    rw [← mark]
    have inv := C.inverse.1 (show (0-(a:ℂ))⁻¹ ∈ invertedExterior K a from Or.inr (by simpa using hz))
    simpa only [DiskChart.reciprocal,zero_sub] using inv
  have bx : x r<0 := by
    change (z r).re < 0
    rw [base]
    simpa using (neg_lt_zero.mpr (inv_pos.mpr ha0))
  have cont : ContinuousOn x I := by
    intro t ht
    apply ContinuousAt.continuousWithinAt
    have c : ContinuousAt (fun u : ℝ => -(u:ℂ)) t := Complex.continuous_ofReal.neg.continuousAt
    have g : ContinuousAt C.g (-(t:ℂ)) := (C.diff_g.differentiableAt (isOpen_ball.mem_nhds (inside ht))).continuousAt
    have v := ContinuousAt.comp (f:=fun u : ℝ => -(u:ℂ)) g c
    exact ContinuousAt.comp (f:=C.g ∘ (fun u : ℝ => -(u:ℂ))) Complex.continuous_re.continuousAt v
  have negx {t : ℝ} (ht : t∈I) : x t<0 := by
    by_contra! h
    have c : ContinuousOn x (Icc t r) := cont.mono (Icc_subset_Icc ht.1 le_rfl)
    obtain ⟨v,hv,eq⟩ := intermediate_value_Icc' ht.2 c (show (0:ℝ)∈Icc (x r) (x t) from ⟨bx.le,h⟩)
    have vi : v∈I := ⟨ht.1.trans hv.1,hv.2⟩
    have zero : z v=0 := by rw [←realZ vi,eq]; rfl
    exact nz vi zero
  let h := fun t : ℝ => -((z t)⁻¹).re
  let d := fun t : ℝ => -((deriv C.g (-(t:ℂ)))/(z t)^2).re
  have dh (t : ℝ) (ht : t∈I) : HasDerivAt h (d t) t := by
    let g := fun w : ℂ => -(C.g (-w))⁻¹
    have dneg : HasDerivAt (fun w : ℂ => -w) (-1) (t:ℂ) := by simpa using (hasDerivAt_id (t:ℂ)).neg
    have der := (((C.diff_g.differentiableAt (isOpen_ball.mem_nhds (inside ht))).hasDerivAt.comp (t:ℂ) dneg).inv (nz ht)).neg
    convert der.real_of_complex using 1 <;> simp [h,d,z,Function.comp_def] <;> ring
  have logH (t : ℝ) (ht : t∈I) : -t*d t=(C.logDerivative (-(t:ℂ))).re*h t := by
    have ne : -(t:ℂ)≠0 := neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (pos ht).ne')
    rw [C.logDerivative_eq ne]
    change -t * -((deriv C.g (-(t:ℂ)))/(z t)^2).re =
      (-(t:ℂ)*deriv C.g (-(t:ℂ))/(z t)).re * -((z t)⁻¹).re
    rw [← realZ ht]
    simp [div_eq_mul_inv,Complex.mul_re,←Complex.ofReal_pow,←Complex.ofReal_inv,Complex.neg_re]
    ring
  have hp (t : ℝ) (ht : t∈I) : 0<h t := by
    change 0 < -((z t)⁻¹).re
    rw [← realZ ht,← Complex.ofReal_inv,Complex.ofReal_re]
    exact neg_pos.mpr (inv_lt_zero.mpr (negx ht))
  have near : h r=a := by simp only [h,base,inv_inv,Complex.neg_re,Complex.ofReal_re,neg_neg]
  have anti : StrictAntiOn h I := strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (fun t ht => (dh t ht).continuousAt.continuousWithinAt)
    (fun t ht => (dh t (interior_subset ht)).hasDerivWithinAt) (by
      intro t ht
      have ht' := interior_subset ht
      have hdt := logH t ht'
      have p := mul_pos (C.logDerivative_pos hK hk ha (inside ht')) (hp t ht')
      by_contra! h
      have := mul_nonneg (pos ht').le h
      linarith)
  let s := h (r^3)-a
  have sp : 0<s := sub_pos.mpr (near ▸ anti h3I hrI h3)
  refine ⟨s,sp,?_,C.logDerivative,h,d,C.logDerivative_diff,(fun _ hw => C.logDerivative_pos hK hk ha hw),
    C.logDerivative_zero,dh,logH,(fun t ht => (hp t ht).le),by simp [s],near⟩
  change ‖(C.reciprocal (-(s:ℂ)))⁻¹‖=(r⁻¹)^3
  have gR : ((z (r^3))⁻¹).re = -h (r^3) := by simp [h]
  have eqR : (z (r^3))⁻¹ = (-(h (r^3)):ℂ) := by
    rw [← realZ h3I,← Complex.ofReal_inv]
    apply Complex.ext
    · simp only [ofReal_re,neg_re]; simpa only [←realZ h3I,←Complex.ofReal_inv,Complex.ofReal_re] using gR
    · simp
  have point : (-(s:ℂ))-(a:ℂ)=(z (r^3))⁻¹ := by rw [eqR]; simp [s]
  have inv := C.inverse.2 (inside h3I)
  change C.f (z (r^3))=-(↑(r^3):ℂ) at inv
  rw [DiskChart.reciprocal,point,inv_inv,inv,norm_inv,norm_neg,Complex.norm_of_nonneg (pow_nonneg hr.le _),inv_pow]

/-- The chart shared by the real Faber polynomials and the negative-real-ray bound. -/
def markedEndpointChart {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) (hd1 : δ<1) :
    DiskChart (diskHull μ L δ) (L:ℂ) :=
  (endpointChart hm hg hd).normalizeMark (diskHull_compact hm hg)
    (interior_subset (diskHull_interior (hm.trans hg) hd)) (zero_outside_diskHull hm hg hd1)

theorem markedEndpointChart_zero {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) (hd1 : δ<1) :
    (markedEndpointChart hm hg hd hd1).reciprocal 0 = -(greenRate hm hg hd : ℂ) :=
  (endpointChart hm hg hd).normalizeMark_zero _ _ _

theorem left_tip_mem {μ L δ : ℝ} (hm : 0<μ) (hd : 0<δ) :
    ((μ*(1-δ):ℝ):ℂ)∈diskHull μ L δ := by
  apply subset_convexHull ℝ (errorDisk δ μ ∪ errorDisk δ L)
  left
  change ‖((μ*(1-δ):ℝ):ℂ) - (μ:ℂ)‖ ≤ δ*μ
  rw [←Complex.ofReal_sub,show μ*(1-δ)-μ= -(δ*μ) by ring, Complex.ofReal_neg,norm_neg,
    Complex.norm_of_nonneg (mul_nonneg hd.le hm.le)]

/-- The actual Faber ray for the disk hull, with no conformal-data premises. -/
def endpoint_faberRay {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) (hd1 : δ<1) :
    FaberRay (fun z => ((markedEndpointChart hm hg hd hd1).reciprocal z)⁻¹)
      (μ*(1-δ)) (greenRate hm hg hd) := by
  let K := diskHull μ L δ
  let a := μ*(1-δ)
  let A := markedEndpointChart hm hg hd hd1
  have kc := diskHull_compact (δ:=δ) hm hg
  have l_in : (L:ℂ)∈K := interior_subset (diskHull_interior (hm.trans hg) hd)
  have a_in : (a:ℂ)∈K := left_tip_mem hm hd
  have z_out := zero_outside_diskHull hm hg hd1
  let C := A.recenter kc l_in a_in
  have same {z : ℂ} (hz : z∉K) : C.reciprocal z=A.reciprocal z := A.recenter_reciprocal kc l_in a_in hz
  have h := C.faberRay kc (convex_convexHull ℝ _) (diskHull_conj hm hg) a_in (mul_pos hm (sub_pos.mpr hd1))
    z_out ((same z_out).trans (markedEndpointChart_zero hm hg hd hd1))
    (greenRate_bounds hm hg hd hd1).1 (greenRate_bounds hm hg hd hd1).2
  refine {h with far_radius := ?_}
  have neg_out : -(h.s:ℂ) ∉ K := by
    intro bad
    have b := diskHull_right_half_plane hg.le hd1.le bad
    change μ*(1-δ) ≤ (-(h.s:ℂ)).re at b
    simp only [Complex.neg_re,Complex.ofReal_re] at b
    linarith [mul_pos hm (sub_pos.mpr hd1),h.shift_pos]
  change ‖(A.reciprocal (-(h.s:ℂ)))⁻¹‖ = _
  rw [←same neg_out]
  exact h.far_radius

#print axioms endpoint_faberRay
end QuadraticRate.ExteriorChart
