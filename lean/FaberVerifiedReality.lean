import FaberVerifiedStarlike
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Complex Function
open scoped ComplexConjugate

/-- Change only the angular normalization of the exterior disk. -/
def DiskChart.rotate {K : Set ℂ} {a : ℂ} (C : DiskChart K a) (hK : IsCompact K)
    (v : ℂ) (hv : ‖v‖=1) : DiskChart K a := by
  let S := ball (0:ℂ) 1
  let l := fun w : ℂ => v*w
  let m := fun w : ℂ => v⁻¹*w
  have v0 : v≠0 := fun h => by simp [h] at hv
  have hl : MapsTo l S S := fun w hw => mem_ball_zero_iff.mpr (by simpa only [l,norm_mul,hv,one_mul] using mem_ball_zero_iff.mp hw)
  have hm : MapsTo m S S := fun w hw => mem_ball_zero_iff.mpr (by simpa only [m,norm_mul,norm_inv,hv,inv_one,one_mul] using mem_ball_zero_iff.mp hw)
  have inv : InvOn m l S S := ⟨fun w _ => by simp [l,m,←mul_assoc,v0],fun w _ => by simp [l,m,←mul_assoc,v0]⟩
  have bl := inv.bijOn hl hm
  have bm := inv.symm.bijOn hm hl
  have d1 : Differentiable ℂ l := (differentiable_const (c:=v)).mul differentiable_id
  have d2 : Differentiable ℂ m := (differentiable_const (c:=v⁻¹)).mul differentiable_id
  have f : DifferentiableOn ℂ (l ∘ C.f) (invertedExterior K a) := d1.comp_differentiableOn C.diff_f
  have g : DifferentiableOn ℂ (C.g ∘ m) S := C.diff_g.comp d2.differentiableOn hm
  have b1 := bl.comp C.bij_f
  have b2 := C.bij_g.comp bm
  refine ⟨l ∘ C.f,C.g ∘ m,f,g,b1,b2,?_,by simp [l,C.f_zero],by simp [m,C.g_zero],
    fun z hz => deriv_ne_zero_of_inj (isOpen_invertedExterior hK a) f b1.injOn hz,
    fun w hw => deriv_ne_zero_of_inj isOpen_ball g b2.injOn hw⟩
  exact ⟨fun z hz => by change C.g (m (l (C.f z)))=z; rw [inv.1 (C.bij_f.mapsTo hz), C.inverse.1 hz],
    fun w hw => by change l (C.f (C.g (m w)))=w; rw [C.inverse.2 (hm hw),inv.2 hw]⟩

theorem DiskChart.rotate_reciprocal {K : Set ℂ} {a : ℂ} (C : DiskChart K a) (hK : IsCompact K)
    (v : ℂ) (hv : ‖v‖=1) (z : ℂ) :
    (C.rotate hK v hv).reciprocal z = v*C.reciprocal z := rfl

/-- The marked exterior point zero chooses the unique rotation carrying its
disk coordinate to the negative real radius. -/
def DiskChart.normalizeMark {K : Set ℂ} {a : ℂ} (C : DiskChart K a) (hK : IsCompact K)
    (ha : a∈K) (hz : (0:ℂ)∉K) : DiskChart K a :=
  C.rotate hK (-(‖C.reciprocal 0‖:ℂ)/C.reciprocal 0) (by
    rw [norm_div,norm_neg,Complex.norm_of_nonneg (norm_nonneg _),div_self (norm_ne_zero_iff.mpr (C.reciprocal_ne_zero ha hz))])

theorem DiskChart.normalizeMark_zero {K : Set ℂ} {a : ℂ} (C : DiskChart K a) (hK : IsCompact K)
    (ha : a∈K) (hz : (0:ℂ)∉K) :
    (C.normalizeMark hK ha hz).reciprocal 0= -(‖C.reciprocal 0‖:ℂ) := by
  rw [normalizeMark,rotate_reciprocal,div_mul_cancel₀ _ (C.reciprocal_ne_zero ha hz)]

theorem diskHull_conj {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) :
    MapsTo conj (diskHull μ L δ) (diskHull μ L δ) := by
  rw [ICML.PositiveRate.hull_is_disk_family μ L δ hm hg]
  rintro _ ⟨⟨i,u⟩,rfl⟩
  refine ⟨(i,⟨conj u.val, mem_closedBall_zero_iff.mpr (by simpa using mem_closedBall_zero_iff.mp u.prop)⟩),?_⟩
  change (i.val:ℂ)*(1+conj u.val) = conj ((i.val:ℂ)*(1+u.val))
  simp

private theorem inverted_conj {K : Set ℂ} {a : ℝ} (s : MapsTo conj K K) :
    MapsTo conj (invertedExterior K a) (invertedExterior K a) := by
  intro w hw
  rcases hw with rfl | h
  · simp
  right
  intro bad
  apply h
  simpa using s bad

private theorem ball_conj : MapsTo conj (ball (0:ℂ) 1) (ball 0 1) := fun z hz =>
  mem_ball_zero_iff.mpr (by simpa using mem_ball_zero_iff.mp hz)

/-- If the marked disk coordinate is real and nonzero, Schwarz rigidity
forces conjugation symmetry of the inverse conformal chart. -/
theorem DiskChart.conj_g {K : Set ℂ} {a : ℝ} (C : DiskChart K a) (hK : IsCompact K)
    (hs : MapsTo conj K K) (ha : (a:ℂ)∈K) (hz : (0:ℂ)∉K)
    {r : ℝ} (mark : C.reciprocal 0= -(r:ℂ)) {w : ℂ} (hw : w∈ball (0:ℂ) 1) :
    conj (C.g (conj w)) = C.g w := by
  let D := conj ∘ C.g ∘ conj
  have d : DifferentiableOn ℂ D (ball 0 1) := by
    intro y hy
    have h := (C.diff_g.differentiableAt (isOpen_ball.mem_nhds (ball_conj hy))).conj_conj
    simpa only [RCLike.conj_conj] using h.differentiableWithinAt
  have md : MapsTo D (ball 0 1) (invertedExterior K a) :=
    (inverted_conj hs).comp (C.bij_g.mapsTo.comp ball_conj)
  let H := C.f ∘ D
  have dH := C.diff_f.comp d md
  have mH := C.bij_f.mapsTo.comp md
  have H0 : H 0=0 := by simp [H,D,C.g_zero,C.f_zero]
  let v := C.reciprocal 0
  have hv : v≠0 := C.reciprocal_ne_zero ha hz
  have cv : conj v=v := by simp only [v,mark,map_neg,Complex.conj_ofReal]
  have tv : (0-(a:ℂ))⁻¹∈invertedExterior K a := Or.inr (by simpa using hz)
  have gv : C.g v=(0-(a:ℂ))⁻¹ := C.inverse.1 tv
  have Hv : H v=v := by simp only [H,D,comp_apply,cv,gv,map_inv₀,map_sub,map_zero,Complex.conj_ofReal]; rfl
  have Ds : dslope H 0 v = 1 := by simp [dslope_of_ne _ hv,slope_def_module,Hv,H0,hv]
  have HH : MapsTo H (ball 0 1) (ball (H 0) 1) := by rw [H0]; exact mH
  have rigi := Complex.affine_of_mapsTo_ball_of_exists_norm_dslope_eq_div dH HH (C.reciprocal_mem hz)
    (show ‖dslope H 0 v‖=(1:ℝ)/1 by simp [Ds])
  have fixed := rigi hw
  change H w=H 0+(w-0) • dslope H 0 v at fixed
  simp only [H0,zero_add,sub_zero,Ds,smul_eq_mul,mul_one] at fixed
  exact C.bij_f.injOn (md hw) (C.bij_g.mapsTo hw) (fixed.trans (C.inverse.2 hw).symm)

theorem DiskChart.real_g {K : Set ℂ} {a : ℝ} (C : DiskChart K a) (hK : IsCompact K)
    (hs : MapsTo conj K K) (ha : (a:ℂ)∈K) (hz : (0:ℂ)∉K)
    {r : ℝ} (mark : C.reciprocal 0= -(r:ℂ)) {t : ℝ} (ht : ‖(t:ℂ)‖<1) :
    ((C.g (t:ℂ)).re:ℂ)=C.g (t:ℂ) := by
  have h := C.conj_g hK hs ha hz mark (w:=(t:ℂ)) (mem_ball_zero_iff.mpr ht)
  rw [Complex.conj_ofReal] at h
  exact Complex.ext (by simp) (by have q := congrArg Complex.im h; simp at q ⊢; linarith)

end QuadraticRate.ExteriorChart
