import FaberVerifiedRate
import GreenCornerBound
import GreenSchur
import PlateauSector

noncomputable section
namespace ICML.GreenCorner
open Set Metric QuadraticRate QuadraticRate.ExteriorChart ICML.PlateauEscapeUpper

/-- Pull back the uniformizing disk map to the physical exterior.
The holomorphic extension at infinity is exhibited explicitly in the chart 2/w. -/
theorem schur_of_chart {δ m : ℝ} (hm : 0<m) (hm1 : m<1) (hd : 0<δ) (hd1 : δ<1)
    {f : ℂ→ℂ} (hf : DifferentiableOn ℂ f (invertedExterior (diskHull m 1 δ) 1))
    (hmap : MapsTo f (invertedExterior (diskHull m 1 δ) 1) (ball 0 1)) (hf0 : f 0=0) :
    ExteriorSchur (diskHull m 1 δ) (fun z => f (z-1)⁻¹) := by
  let K := diskHull m 1 δ
  have op := isOpen_invertedExterior (diskHull_compact (δ:=δ) hm hm1) 1
  have reg (w : ℂ) (hw : w∈invertedExterior K 1) := (hf w hw).differentiableAt (op.mem_nhds hw)
  have inz (z : ℂ) (hz : z∉K) : (z-1)⁻¹ ∈ invertedExterior K 1 := by
    apply Or.inr; simpa only [inv_inv,add_sub_cancel] using hz
  have nz (z : ℂ) (hz : z∉K) : z-1≠0 := by
    intro he
    exact hz (sub_eq_zero.mp he ▸ interior_subset (by simpa using (diskHull_interior (μ:=m) (L:=1) zero_lt_one hd)))
  refine ⟨fun z hz => (reg _ (inz z hz)).comp z ((differentiableAt_id.sub_const _).inv (nz z hz)),
    fun z hz => mem_ball_zero_iff.mp (hmap (inz z hz)),?_⟩
  let q := fun w : ℂ => w/(2-w)
  have dn (w : ℂ) (hw : w∈ball (0:ℂ) 1) : 2-w≠0 := by
    intro he
    have H := mem_ball_zero_iff.mp hw
    rw [←sub_eq_zero.mp he,Complex.norm_ofNat] at H
    linarith
  have alg (w : ℂ) (hw : w∈ball (0:ℂ) 1) (hn : w≠0) : q w=(2/w-1)⁻¹ := by
    dsimp [q]; field_simp [dn w hw,hn]
  have chart (w : ℂ) (hw : w∈ball (0:ℂ) 1) : q w ∈ invertedExterior K 1 := by
    by_cases hn : w=0
    · simp [hn,q]
    rw [alg w hw hn]
    apply inz
    intro ins
    have bound := (disks_in_sector hm hm1.le hd.le hd1 ins).1
    have hwlt := mem_ball_zero_iff.mp hw
    rw [norm_div,Complex.norm_ofNat,div_le_iff₀ (norm_pos_iff.mpr hn)] at bound
    linarith
  refine ⟨fun w => f (q w),?_,by simpa [q] using hf0,?_⟩
  · intro w hw
    exact ((reg _ (chart w hw)).comp w (differentiableAt_id.div
      ((differentiableAt_const _).sub differentiableAt_id) (dn w hw))).differentiableWithinAt
  · intro w hw hn
    exact congrArg f (alg w (mem_ball_zero_iff.mpr hw) hn)


/-- Absolute corner estimate for the genuine two-disk conformal rate. -/
theorem greenRate_uniform {δ m : ℝ} (hm : 0<m) (hm1 : m<1) (hd : 0<δ) (hd1 : δ<1) :
    Real.log 2/192 * (m*(1-δ))^(ICML.PlateauSharp.exponent δ) ≤
      1-greenRate hm hm1 hd := by
  let C := endpointChart hm hm1 hd
  have diff : DifferentiableOn ℂ C.f (invertedExterior (diskHull m 1 δ) 1) := by
    simpa only [Complex.ofReal_one] using C.diff_f
  have maps : MapsTo C.f (invertedExterior (diskHull m 1 δ) 1) (ball 0 1) := by
    simpa only [Complex.ofReal_one] using C.bij_f.mapsTo
  have h := uniform_deficit hm hm1.le hd hd1 (schur_of_chart hm hm1 hd hd1 diff maps C.f_zero)
  simpa only [greenRate, DiskChart.reciprocal,Complex.ofReal_one] using h

end ICML.GreenCorner
