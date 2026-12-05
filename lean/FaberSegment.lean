import FaberRange
import GreenSegment

namespace QuadraticRate
open Polynomial
open scoped InnerProductSpace
noncomputable section

theorem scalar_faber_bound {μ L δ : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0≤δ)
    {F : ℝ[X]} (h : ConvexFaberBound (diskHull μ L δ) F)
    {t : ℝ} (ht : t∈Set.Icc μ L) : |F.eval t| ≤ 2 := by
  let C : Module.End ℝ ℝ := algebraMap ℝ (Module.End ℝ ℝ) t
  have rng (x y : ℝ) (unit : ‖x‖^2+‖y‖^2=1) : pairValue C x y ∈ diskHull μ L δ := by
    have idn : x^2+y^2=1 := by simpa only [Real.norm_eq_abs,sq_abs] using unit
    have p : pairValue C x y = (t:ℂ) := by
      apply Complex.ext
      · simp only [pairValue,C,Module.algebraMap_end_apply,smul_eq_mul,Complex.ofReal_re]
        change (t*x)*x+(t*y)*y=t
        calc _ = t*(x^2+y^2) := by ring
             _ = _ := by rw [idn,mul_one]
      · simp only [pairValue,C,Module.algebraMap_end_apply,smul_eq_mul,Complex.ofReal_im]
        change (t*y)*x-(t*x)*y=0; ring
    rw [p]
    apply single_disk_subset μ L δ t hm hL ht
    change ‖(t:ℂ)-t‖ ≤ δ*t
    simpa using (mul_nonneg hd (hm.le.trans ht.1))
  have b := h ℝ C rng 1
  rw [show aeval C F = algebraMap ℝ (Module.End ℝ ℝ) (F.eval t) from
    aeval_algebraMap_apply_eq_algebraMap_eval t F] at b
  simpa only [Module.algebraMap_end_apply,smul_eq_mul,mul_one,norm_one,Real.norm_eq_abs] using b

/-- The interval comparison for the Green radius follows from the disk transfer on the explicit
Joukowski map and the degree-j Faber bounds for all j. No Green monotonicity input is needed. -/
theorem similarity_from_segment {μ L δ r : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0≤δ)
    (hr : 0<r) (hr1 : r<1) (F : ℕ→ℝ[X]) (degree : ∀ j, (F j).natDegree≤j)
    (op : ∀ j, ConvexFaberBound (diskHull μ L δ) (F j))
    (low : ∀ j, (r^j)⁻¹-r ≤ |(F j).eval 0|) :
    Real.sqrt (L/μ) ≤ (1+r)/(1-r) := by
  let a := Real.sqrt μ
  let d := Real.sqrt L
  let q := (d-a)/(d+a)
  have ha : 0<a := Real.sqrt_pos.mpr hm
  have had : a<d := Real.sqrt_lt_sqrt hm.le hL
  have hp : 0<d+a := by linarith
  have hq : 0<q := div_pos (sub_pos.mpr had) hp
  have hq1 : q<1 := (div_lt_one hp).mpr (by linarith)
  have hqr : q≤r := by
    by_contra! h'
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (3:ℝ) ((one_lt_div hr).mpr h')
    have h := ICML.GreenTransfer.segment_evaluation hm hL j ((F j).map Complex.ofRealHom)
      (natDegree_map_le.trans (degree j)) (M:=2) <| by
        intro t ht
        rw [eval_map, show (t:ℂ)=Complex.ofRealHom t from rfl, eval₂_at_apply]
        simpa using scalar_faber_bound hm hL hd (op j) ht
    rw [show (0:ℂ)=Complex.ofRealHom 0 from rfl, eval_map,eval₂_at_apply] at h
    change ‖(((F j).eval 0:ℝ):ℂ)‖ ≤ (q^j)⁻¹*2 at h
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    have b := mul_le_mul_of_nonneg_right ((low j).trans h) (pow_pos hq j).le
    have e : ((q^j)⁻¹*2)*q^j=2 := by field_simp
    rw [e,sub_mul,← div_eq_inv_mul,← div_pow] at b
    have qj : q^j≤1 := pow_le_one₀ hq.le hq1.le
    have rr := mul_le_mul_of_nonneg_left qj hr.le
    linarith
  have cmp := (div_le_iff₀ hp).mp hqr
  rw [Real.sqrt_div (hm.le.trans hL.le)]
  apply (div_le_div_iff₀ ha (sub_pos.mpr hr1)).mpr
  change d*(1-r) ≤ (1+r)*a
  linarith only [cmp]

end
end QuadraticRate
