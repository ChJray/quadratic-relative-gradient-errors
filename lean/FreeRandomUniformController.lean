import FreeRandomRMS
import NoiselessRate

open scoped InnerProductSpace
open MeasureTheory
noncomputable section
namespace FiniteHorizon.Dynamic

/-- One coefficient array and one readout are selected before the ambient
dimension, the instance, the initial anchor, and any reporting process. -/
def UniformPhysicalController (T : ℕ) (μ L δ η : ℝ) : Prop :=
    ∃ (c : ℕ→ℕ→ℝ) (q : ℕ→ℝ), (∀ j<T, c j 0≠0 ∧ c j j≠0) ∧
      ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        (A : Module.End ℝ V), A.IsSymmetric →
        (∀ x, μ*‖x‖^2≤⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ≤L*‖x‖^2) → ∀ s z : V,
        (∀ o : Reporter V, (∀ j<T, let x := run c s o j; let u := query c s j x
          ‖o j x u-A (u-z)‖^2≤δ^2*‖A (u-z)‖^2) →
          ‖output q s (run c s o T) T-z‖^2 ≤ η*‖s-z‖^2) ∧
        ∀ (Ω : Type*) [mΩ : MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
          (hist : ℕ→{m : MeasurableSpace Ω // m≤mΩ}) (o : Ω→Reporter V),
          (∀ j<T, AEStronglyMeasurable (observed c s o j) ρ) →
          ConditionalReportBudget ρ hist c A s z o T δ →
          Integrable (fun ω => ‖output q s (run c s (o ω) T) T-z‖^2) ρ ∧
            ∫ ω, ‖output q s (run c s (o ω) T) T-z‖^2 ∂ρ ≤ η*‖s-z‖^2

/-- Every squared target strictly above the three-moment SDP is achieved with
predetermined coefficients and exactly T queries, including at zero noise. -/
theorem uniform_controller_above_primal {μ L δ η : ℝ} (T : ℕ) (hm : 0<μ)
    (hg : μ<L) (hd : 0≤δ) (hi : sSup (primalValues T μ L δ)<η) :
    UniformPhysicalController T μ L δ η := by
  obtain ⟨b,bpos,db,hb⟩ : ∃ b : ℝ, 0<b ∧ δ≤b ∧ sSup (primalValues T μ L b)<η := by
    rcases hd.eq_or_lt with hz|hz
    · subst δ
      obtain ⟨b,bp,_,bs⟩ := positive_radius_below_target hm hg hi
      exact ⟨b,bp,bp.le,bs⟩
    · exact ⟨δ,hz,le_rfl,hi⟩
  obtain ⟨c,q,hn,cert⟩ := uniform_certificates_above_primal hm hg bpos hb
  refine ⟨c,q,hn,?_⟩
  intro V _ _ _ A hs hc s z
  have δsq := (sq_le_sq₀ hd bpos.le).mpr db
  constructor
  · intro o hbud
    exact dynamic_sound A b η c q T s z o hn (cert V A hs hc) (fun j hj =>
      (hbud j hj).trans (mul_le_mul_of_nonneg_right δsq (sq_nonneg _)))
  · intro Ω _ ρ _ hist o hme hbud
    have widened : ConditionalReportBudget ρ hist c A s z o T b := by
      intro j hj E hE
      apply (hbud j hj E hE).trans
      apply lintegral_mono
      intro ω
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right δsq (sq_nonneg _))
    exact (rms_from_nonnegative_budget ρ hist A T b η c q hn (cert V A hs hc) s z o hme widened).2

/-- The zero-noise Chebyshev sandwich leaves a strict margin against the
literal constant 14 at every budget, including zero. -/
theorem noiseless_fourteen_strict {μ L : ℝ} (T : ℕ) (hm : 0<μ) (hg : μ<L) :
    let r := (Real.sqrt L-Real.sqrt μ)/(Real.sqrt L+Real.sqrt μ)
    sSup (primalValues T μ L 0)<(14*r^T)^2 := by
  intro r
  have lp := hm.trans hg
  have hr : 0<r := div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hm.le hg)) (by positivity)
  have p := pow_pos hr T
  have h := (ICML.NoiselessRate.noiseless_envelope hm hg T).2
  change Real.sqrt (sInf (changingGuarantees T μ L 0))≤2*r^T/(1+r^(2*T)) at h
  have cap : 2*r^T/(1+r^(2*T))≤2*r^T :=
    div_le_self (by positivity) (by linarith [pow_nonneg hr.le (2*T)])
  have v := (Real.sqrt_le_iff.mp (h.trans cap)).2
  rw [(full_span_values T hm hg le_rfl).2.1] at v
  apply v.trans_lt
  exact (sq_lt_sq₀ (by positivity) (by positivity)).mpr (by linarith)

end FiniteHorizon.Dynamic
