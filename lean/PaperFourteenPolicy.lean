import PaperCurve
import FreeRandomFourteenUniform

namespace ICML.Paper
open FiniteHorizon.Dynamic QuadraticRate.ExteriorChart
noncomputable section

/-- A strict margin survives rounding to the factor 14 at each finite budget,
including the exact-gradient endpoint. -/
theorem paper_fourteen_strict {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ) (hu : δ<1) (T : ℕ) :
    sSup (primalValues T μ L δ) < (14*(paperRate hm hg δ)^T)^2 := by
  rcases hd.eq_or_lt with rfl|pos
  · let r := paperRate hm hg 0
    have rp : 0<r := paperRate_pos hm hg (by norm_num)
    have h : Real.sqrt (sInf (changingGuarantees T μ L 0))≤2*r^T/(1+r^(2*T)) := by
      simpa [r,paperRate] using (ICML.NoiselessRate.noiseless_envelope hm hg T).2
    have lim : 2*r^T/(1+r^(2*T)) < 14*r^T :=
      (div_le_self (by positivity) (by linarith [pow_nonneg rp.le (2*T)])).trans_lt
        (mul_lt_mul_of_pos_right (by norm_num) (pow_pos rp T))
    rw [(full_span_values T hm hg le_rfl).2.1] at h
    exact (Real.sqrt_lt' (by positivity : 0<14*r^T)).mp (h.trans_lt lim)
  · simpa only [paperRate,dif_pos pos] using physical_fourteen_strict hm hg pos hu T

theorem manuscript_upper_policy {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ) (hu : δ<1) (T : ℕ) :
    let target := (14*(paperRate hm hg δ)^T)^2
    target∈conditionalSpanGuarantees T μ L δ ∧ target∈changingGuarantees T μ L δ ∧
    target∈randomFreeConditional T μ L δ ∧ randomPointwiseSuccess T μ L δ target 1 := by
  have strict := paper_fourteen_strict hm hg hd hu T
  have span := conditional_span_above_nonnegative_error hm hg hd strict
  exact ⟨span,conditional_span_subset_changing μ L δ span,randomFreeConditional_upper hm hg hd strict,
    pointwise_success_above_primal hm hg hd le_rfl strict⟩

#print axioms manuscript_upper_policy
end
end ICML.Paper
