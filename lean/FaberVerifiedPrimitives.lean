import FaberVerifiedRMTMain
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Set Filter Metric Topology MeasureTheory Complex

set_option maxHeartbeats 1500000

namespace QuadraticRate.ExteriorChart

/-- Radial integration gives a holomorphic primitive on an open star domain. -/
theorem starDomain_hasPrimitives {U : Set ℂ} (ho : IsOpen U) (hs : StarConvex ℝ 0 U) :
    has_primitives U := by
  intro f hf
  let F (z : ℂ) (t : ℝ) : ℂ := z * f (t * z)
  let D (z : ℂ) (t : ℝ) : ℂ := f (t * z) + z * (deriv f (t * z) * t)
  let P (z : ℂ) := ∫ t in (0 : ℝ)..1, F z t
  have hsegment {z : ℂ} (hz : z ∈ U) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
      (t : ℂ) * z ∈ U := by simpa only [← Complex.real_smul] using hs.smul_mem hz ht.1 ht.2
  have Fcont {z : ℂ} (hz : z ∈ U) : ContinuousOn (F z) (Icc (0:ℝ) 1) :=
    continuousOn_const.mul (hf.continuousOn.comp
      ((Complex.continuous_ofReal.mul continuous_const).continuousOn) (fun _ ht => hsegment hz ht))
  have derivcont : ContinuousOn (deriv f) U := (hf.deriv ho).continuousOn
  have Dcont {z : ℂ} (hz : z ∈ U) : ContinuousOn (D z) (Icc (0:ℝ) 1) := by
    have htz : ContinuousOn (fun t : ℝ => (t:ℂ) * z) (Icc 0 1) := (Complex.continuous_ofReal.mul (continuous_const (y := z))).continuousOn
    have hm : MapsTo (fun t : ℝ => (t:ℂ) * z) (Icc 0 1) U := fun _ ht => hsegment hz ht
    exact (hf.continuousOn.comp htz hm).add
      (continuousOn_const.mul ((derivcont.comp htz hm).mul Complex.continuous_ofReal.continuousOn))
  have dP {z : ℂ} (hz : z ∈ U) : HasDerivAt P (f z) z := by
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hz)
    let T := (Icc (0:ℝ) 1) ×ˢ closedBall z ε
    have htK : IsCompact T := isCompact_Icc.prod (isCompact_closedBall z ε)
    have hm : MapsTo (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) T U :=
      fun _ hp => hsegment (hball hp.2) hp.1
    have hc : Continuous (fun p : ℝ × ℂ => (p.1 : ℂ) * p.2) :=
      (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
    have hD : ContinuousOn (fun p : ℝ × ℂ => D p.2 p.1) T :=
      (hf.continuousOn.comp hc.continuousOn hm).add (continuous_snd.continuousOn.mul
      ((derivcont.comp hc.continuousOn hm).mul (Complex.continuous_ofReal.comp continuous_fst).continuousOn))
    obtain ⟨B, hB⟩ := htK.bddAbove_image hD.norm
    let μ := volume.restrict (Ioc (0:ℝ) 1)
    have hmem : ∀ᵐ t ∂μ, t ∈ Icc (0:ℝ) 1 :=
      (ae_restrict_mem measurableSet_Ioc).mono (fun _ ht => Ioc_subset_Icc_self ht)
    have hint := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
      (F := F) (F' := D) (bound := fun _ => B) hε
      (by filter_upwards [ho.mem_nhds hz] with x hx
          exact ((Fcont hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (by exact ((Fcont hz).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
      (((Dcont hz).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (hmem.mono (fun t ht x hx => hB ⟨(t,x), (show (t,x) ∈ T from ⟨ht, ball_subset_closedBall hx⟩), rfl⟩))
      (integrable_const B)
      (hmem.mono (fun t ht x hx => by
        have hd := (hf.differentiableAt (ho.mem_nhds (hsegment (hball (ball_subset_closedBall hx)) ht))).hasDerivAt
        simpa [F, D] using (hasDerivAt_id x).mul (hd.comp x ((hasDerivAt_id x).const_mul (t:ℂ)))))
    have htderiv : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => (t:ℂ) * f (t * z)) (D z t) t := by
      intro t ht
      rw [uIcc_of_le zero_le_one] at ht
      have hd := (hf.differentiableAt (ho.mem_nhds (hsegment hz ht))).hasDerivAt
      convert ((hasDerivAt_id (t:ℂ)).mul
        (hd.comp (t:ℂ) ((hasDerivAt_id _).mul_const z))).comp_ofReal using 1
      dsimp [D]
      ring
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt htderiv
      ((Dcont hz).intervalIntegrable_of_Icc zero_le_one)
    simp only [ofReal_one, one_mul, ofReal_zero, zero_mul, sub_zero] at hval
    rw [intervalIntegral.integral_of_le zero_le_one] at hval
    rw [← hval]
    simpa only [P, intervalIntegral.integral_of_le zero_le_one] using hint.2
  exact ⟨P, fun z hz => (dP hz).differentiableAt.differentiableWithinAt,
    fun _ hz => (dP hz).deriv⟩

end QuadraticRate.ExteriorChart
