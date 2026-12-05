import FaberVerifiedPeak

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Complex Function
open scoped ComplexConjugate

/-- With a moving support point c_j, a linear upper bound on its distance
from the conformal level forces arbitrarily late points of large radial
logarithmic derivative, beyond every fixed b<1. -/
theorem DiskChart.eventual_peak {K : Set ℂ} {a : ℂ} (A : DiskChart K a)
    (hK : IsCompact K) (ha : a∈K) {t : ℕ→ℝ} {u c : ℕ→ℂ} {η l : ℂ}
    (hη : ‖η‖=1) (hl : l∈K) (ht : ∀ j, 0<t j ∧ t j<1) (hu : ∀ j, ‖u j‖=1)
    (tc : Tendsto t atTop (𝓝 1)) (uc : Tendsto u atTop (𝓝 η)) (cin : ∀ j, c j∈K)
    (cc : Tendsto c atTop (𝓝 l)) {C : ℝ} (Cp : 0<C)
    (small : ∀ j, ‖A.physical ((t j:ℂ)*u j)-c j‖≤C*(1-t j))
    (b : ℝ) (bp : 0<b) (b1 : b<1) :
    ∀ᶠ j : ℕ in atTop, ∃ s∈Ioo b (t j), b*b≤(1-s)*(A.kernel (c j) ((s:ℂ)*u j)).re := by
  let E := fun j => A.recenter hK ha (cin j)
  have normRay (x : ℝ) (x0 : 0≤x) {y : ℂ} (yn : ‖y‖=1) : ‖(x:ℂ)*y‖=x := by
    rw [norm_mul,Complex.norm_of_nonneg x0,yn,mul_one]
  have inside {x : ℝ} (x0 : 0≤x) (x1 : x<1) {y : ℂ} (yn : ‖y‖=1) :
      (x:ℂ)*y∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr ((normRay x x0 yn).symm ▸ x1)
  have nonzero {x : ℝ} (x0 : 0<x) {y : ℂ} (yn : ‖y‖=1) : (x:ℂ)*y≠0 :=
    norm_pos_iff.mp ((normRay x x0.le yn).symm ▸ x0)
  have ray0 := inside bp.le b1 hη
  have wn := nonzero bp hη
  have pn : A.physical ((b:ℂ)*η)-l ≠ 0 := sub_ne_zero.mpr (fun h => A.physical_out ray0 wn (h ▸ hl))
  let z := fun j : ℕ => (b:ℂ)*u j
  have zc : Tendsto z atTop (𝓝 ((b:ℂ)*η)) := tendsto_const_nhds.mul uc
  have gc := (A.diff_g.differentiableAt (isOpen_ball.mem_nhds ray0)).continuousAt.tendsto.comp zc
  have ph : Tendsto (fun j => A.physical (z j)) atTop (𝓝 (A.physical ((b:ℂ)*η))) :=
    tendsto_const_nhds.add (gc.inv₀ (A.g_ne ray0 wn))
  have ini : Tendsto (fun j => (E j).g (z j)) atTop (𝓝 ((A.physical ((b:ℂ)*η)-l)⁻¹)) := by
    apply ((ph.sub cc).inv₀ pn).congr
    intro j
    exact (A.recenter_g_physical hK ha (cin j) (inside bp.le b1 (hu j)) (nonzero bp (hu j))).symm
  let M := Real.log ‖(A.physical ((b:ℂ)*η)-l)⁻¹‖ + b*Real.log (1-b)
  have ic : Tendsto (fun j => Real.log ‖(E j).g (z j)‖ + b*Real.log (1-b)) atTop (𝓝 M) :=
    (ini.norm.log (norm_ne_zero_iff.mpr (inv_ne_zero pn))).add tendsto_const_nhds
  have approach : Tendsto (fun j => 1-t j) atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub tc,Eventually.of_forall fun j => sub_pos.mpr (ht j).2⟩
  have fall : Tendsto (fun j => Real.log (1-t j)) atTop atBot := Real.tendsto_log_nhdsGT_zero.comp approach
  have rise : Tendsto (fun j => (b-1)*Real.log (1-t j)) atTop atTop :=
    fall.const_mul_atBot_of_neg (sub_neg.mpr b1)
  filter_upwards [tc (eventually_gt_nhds b1),ic (eventually_lt_nhds (show M<M+1 by linarith)),
    rise.eventually_gt_atTop (M+1+Real.log C)] with j bj low high
  have pos := sub_pos.mpr (ht j).2
  let D := ‖A.physical ((t j:ℂ)*u j)-c j‖
  have dp : 0<D := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he =>
    A.physical_out (inside (ht j).1.le (ht j).2 (hu j)) (nonzero (ht j).1 (hu j)) (he ▸ cin j)))
  have late : ‖(E j).g ((t j:ℂ)*u j)‖=D⁻¹ := by
    rw [show (E j).g ((t j:ℂ)*u j) = _ from
      A.recenter_g_physical hK ha (cin j) (inside (ht j).1.le (ht j).2 (hu j)) (nonzero (ht j).1 (hu j)),norm_inv]
  have ld := Real.log_le_log dp (small j)
  rw [Real.log_mul Cp.ne' pos.ne'] at ld
  have incr : Real.log (‖(E j).g ((b:ℂ)*u j)‖^2)/2 +b*Real.log (1-b) <
      Real.log (‖(E j).g ((t j:ℂ)*u j)‖^2)/2 + b*Real.log (1-t j) := by
    simp only [Real.log_pow, Nat.cast_ofNat,late,Real.log_inv]
    change Real.log ‖(E j).g ((b:ℂ)*u j)‖ + b*Real.log (1-b)<M+1 at low
    linarith
  obtain ⟨s,sin,hh⟩ := (E j).radial_peak (hu j) bp bj (ht j).2 bp.le incr
  refine ⟨s,sin,?_⟩
  rw [A.kernel_eq_recenter hK ha (cin j) (inside (bp.trans sin.1).le (sin.2.trans (ht j).2) (hu j))]
  exact hh

end QuadraticRate.ExteriorChart
