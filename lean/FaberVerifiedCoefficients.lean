import FaberVerifiedStarlike
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.Analytic.Uniqueness

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Complex Real MeasureTheory
open scoped ComplexConjugate NNReal

private theorem norm_circleAverage_le {h : ℂ → ℂ} {R : ℝ} :
    ‖circleAverage h 0 R‖ ≤ circleAverage (fun z => ‖h z‖) 0 R := by
  simp only [circleAverage,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr two_pi_pos.le),
    smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm two_pi_pos.le)
    (inv_nonneg.mpr two_pi_pos.le)

/-- The positive and negative Fourier modes of the real part recover every
non-constant Taylor coefficient, with the sharp universal factor two. -/
private theorem cauchy_coefficient_on_radius {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hn : ∀ z ∈ ball (0:ℂ) 1, 0≤(f z).re)
    {R : ℝ} (hR : 0<R) (h1 : R<1) {n : ℕ} (hN : n≠0) :
    ‖cauchyPowerSeries f 0 R n (fun _ => (R:ℂ))‖ ≤ 2*(f 0).re := by
  let E (z : ℂ) := (z/(R:ℂ))^n
  let H (z : ℂ) := conj (E z) * f z
  let J (z : ℂ) := E z * f z
  have Rc : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
  have on : sphere (0:ℂ) |R| ⊆ ball 0 1 := by
    rw [abs_of_pos hR]; exact sphere_subset_closedBall.trans (closedBall_subset_ball h1)
  have cont : ContinuousOn f (sphere 0 |R|) := hf.continuousOn.mono on
  have eC : Continuous E := (continuous_id.div_const _).pow n
  have cH : CircleIntegrable H 0 R :=
    ((Complex.continuous_conj.comp eC).continuousOn.mul cont).circleIntegrable'
  have cJ : CircleIntegrable J 0 R := (eC.continuousOn.mul cont).circleIntegrable'
  have unit {z : ℂ} (hz : z ∈ sphere (0:ℂ) |R|) : ‖E z‖=1 := by
    have eq : ‖z‖=R := by simpa only [mem_sphere, dist_zero_right,abs_of_pos hR] using hz
    simp only [E,norm_pow,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,eq,div_self hR.ne',one_pow]
  have cr : cauchyPowerSeries f 0 R n (fun _ => (R:ℂ)) = circleAverage H 0 R := by
    rw [cauchyPowerSeries_apply,circleAverage_eq_circleIntegral hR.ne']
    congr 1
    apply circleIntegral.integral_congr hR.le
    intro z hz
    have hEz : ‖E z‖=1 := unit (by simpa [abs_of_pos hR] using hz)
    have e : conj (E z) = (E z)⁻¹ := by
      rw [← one_div]
      apply (eq_div_iff (norm_ne_zero_iff.mp (hEz ▸ one_ne_zero))).mpr
      rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,hEz]
      norm_num
    simp only [H,e,E,← inv_pow,inv_div,sub_zero,smul_eq_mul]; ring
  have mean (g : ℂ → ℂ) (hd : DifferentiableOn ℂ g (ball 0 1)) : circleAverage g 0 R=g 0 :=
    circleAverage_of_differentiable_on (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds
      ((closedBall_subset_ball (by simpa [abs_of_pos hR] using h1)) hz)))
  have jmean : circleAverage J 0 R = 0 := by
    rw [mean J (((differentiableOn_id.div_const _).pow n).mul hf)]
    simp [J,E,hN]
  have conjJ : circleAverage (fun z => conj (J z)) 0 R = 0 := by
    have a := (Complex.conjCLE.toContinuousLinearMap.circleAverage_comp_comm cJ)
    simpa [Function.comp_def,jmean] using a
  let V (z : ℂ) := conj (E z) * (2*(f z).re:ℂ)
  have meanH : circleAverage H 0 R = circleAverage V 0 R := by
    have eq : V = H + (fun z => conj (J z)) := by
      funext z
      simp only [V,H,J,Pi.add_apply,map_mul,← mul_add]
      congr 1
      rw [Complex.add_conj]
      push_cast
      ring
    have ic : CircleIntegrable (fun z => conj (J z)) 0 R :=
      (Complex.continuous_conj.comp_continuousOn (eC.continuousOn.mul cont)).circleIntegrable'
    rw [eq,circleAverage_add cH ic,conjJ,add_zero]
  have eqNorm : circleAverage (fun z => ‖V z‖) 0 R =
      circleAverage (fun z => 2*(f z).re) 0 R := by
    apply circleAverage_congr_sphere
    intro z hz
    simp only [V,norm_mul,Complex.norm_conj,unit hz,one_mul]
    rw [Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (hn z (on hz))]
  have meanRe := Complex.reCLM.circleAverage_comp_comm cont.circleIntegrable'
  rw [cr,meanH]
  apply norm_circleAverage_le.trans
  rw [eqNorm]
  change circleAverage ((2:ℝ) • (Complex.reCLM ∘ f)) 0 R ≤ _
  rw [circleAverage_smul,meanRe,mean f hf]
  rfl

/-- Carathéodory's sharp Taylor-coefficient estimate, in the formal
power series representation at zero, at every positive index. -/
theorem caratheodory_coefficient {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hP : HasFPowerSeriesAt f p 0)
    (hn : ∀ z ∈ ball (0:ℂ) 1, 0≤(f z).re) {n : ℕ} (hn0 : n≠0) :
    ‖p n (fun _ => 1)‖ ≤ 2*(f 0).re := by
  have near : ∀ᶠ R : ℝ in 𝓝[<] 1, ‖p n (fun _ => (R:ℂ))‖ ≤ 2*(f 0).re := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [eventually_gt_nhds (show (0:ℝ)<1 by norm_num)] with R hR hR1
    let Rn : ℝ≥0 := ⟨R,hR.le⟩
    have D : DifferentiableOn ℂ f (closedBall (0:ℂ) Rn) := hf.mono (closedBall_subset_ball hR1)
    have a := (D.hasFPowerSeriesOnBall (R:=Rn) (show 0<Rn from hR)).hasFPowerSeriesAt
    rw [hP.eq_formalMultilinearSeries a]
    exact cauchy_coefficient_on_radius hf hn hR hR1 hn0
  have hc : Continuous (fun R : ℝ => ‖p n (fun _ => (R:ℂ))‖) :=
    ((p n).cont.comp (continuous_pi (fun _ => Complex.continuous_ofReal))).norm
  simpa using le_of_tendsto (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) near

theorem DiskChart.taylor_bound {K : Set ℂ} {a : ℂ} (C : DiskChart K a)
    (hK : IsCompact K) (hk : Convex ℝ K) (ha : a∈K)
    {p : FormalMultilinearSeries ℂ ℂ ℂ} (hp : HasFPowerSeriesAt C.logDerivative p 0)
    {n : ℕ} (hn : n≠0) : ‖p n (fun _ => 1)‖ ≤ 2 := by
  simpa [C.logDerivative_zero] using caratheodory_coefficient C.logDerivative_diff hp
    (fun _ h => (C.logDerivative_pos hK hk ha h).le) hn

#print axioms DiskChart.taylor_bound
end QuadraticRate.ExteriorChart
