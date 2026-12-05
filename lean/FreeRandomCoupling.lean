import FreeRandomReveal
import FreeRandomRMS
import HaarBall

/-! Transfer from a joint law of the orientation and independent raw probes
to the two risks of a randomized algorithm on a fixed physical instance. -/
open scoped InnerProductSpace
open MeasureTheory Set ICML.Haar ICML.Plateau
namespace FiniteHorizon.Dynamic
noncomputable section
variable {T s M n : ℕ} {μ L δ : ℝ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

def rotatedOracle (I : FixedOracle V μ L δ) (U : Orth V) :=
  I.transport (orthoEquiv U).symm

theorem rotated_initial_meas (I : FixedOracle V μ L δ) :
    Measurable (fun U : Orth V => (rotatedOracle I U).v) := by
  have h := (measurable_ortho_apply (V:=V)).comp
    ((measurable_inv : Measurable (fun U : Orth V => U⁻¹)).prodMk (measurable_const (a:=I.v)))
  simpa only [Function.comp_def,map_inv] using h

theorem rotated_report_meas (I : FixedOracle V μ L δ) :
    Measurable (fun z : Orth V × V => (rotatedOracle I z.1).report z.2) := by
  have h : Measurable I.report := (I.op.continuous_of_finiteDimensional.measurable).comp
    (measurable_const.add measurable_id)
  have H := (measurable_ortho_apply (V:=V)).comp
    ((measurable_inv.comp measurable_fst).prodMk (h.comp measurable_ortho_apply))
  simpa only [rotatedOracle,FixedOracle.transport_report,LinearIsometryEquiv.symm_symm,
    Function.comp_apply,map_inv] using H

def FreeRule.Borel (r : FreeRule V T) : Prop :=
  (∀ j, Measurable (r.ask j)) ∧ Measurable r.finish

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem MeasurableFreePolicy.borel {S : Type} [MeasurableSpace S] (a : MeasurableFreePolicy S V T)
    (p : S) : (a.rule p).Borel :=
  ⟨fun j => (a.ask_meas j).comp (measurable_const.prodMk measurable_id),
    a.finish_meas.comp (measurable_const.prodMk measurable_id)⟩

theorem fixedRule_loss_meas {Θ : Type} [MeasurableSpace Θ] (I : Θ → FixedOracle V μ L δ)
    (hv : Measurable (fun u => (I u).v)) (hf : Measurable (fun z : Θ×V => (I z.1).report z.2))
    {r : FreeRule V T} (hr : r.Borel) : Measurable (fun u => (I u).loss r) := by
  let p : MeasurableFreePolicy Unit V T := ⟨fun _ => r,
    fun j => (hr.1 j).comp measurable_snd,hr.2.comp measurable_snd⟩
  have joint := fixedLoss_joint p I hv hf
  have map : Measurable (fun u : Θ => (u,())) := measurable_id.prodMk measurable_const
  exact joint.comp map

theorem rotated_loss_meas (I : FixedOracle V μ L δ) {r : FreeRule V T} (hr : r.Borel) :
    Measurable (fun u : Orth V => (rotatedOracle I u).loss r) :=
  fixedRule_loss_meas (rotatedOracle I) (rotated_initial_meas I) (rotated_report_meas I) hr

/-- Both marginals are fixed in advance. The proposed coupling may depend on
the deterministic policy, while its rotation marginal is always normalized Haar. -/
def ReplicaOutputCoupling (I : FixedOracle (Multiplicity s) μ L δ) (i : Fin M)
    (hd : 0≤δ) (n : ℕ) (r : FreeRule (Replica s (Multiplicity M)) T) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (_ : IsProbabilityMeasure ρ)
    (U : Ω → Orth (Replica s (Multiplicity M))) (X : Ω → RawBallSamples s M n),
    MeasurePreserving U ρ (probabilityHaar _) ∧ MeasurePreserving X ρ (rawBallLaw s M n) ∧
    ∀ᵐ a ∂ρ, let e := (EuclideanSpace.basisFun (Fin M) ℝ) i
      let F := rotatedOracle (I.replicate e hd) (U a)
      orthoEquiv (U a) (freeOutput r F.report) ∈ physicalReveal I.op I.v e (X a) T

private theorem law_integral {Ω W : Type} [MeasurableSpace Ω] [MeasurableSpace W]
    {ρ : Measure Ω} {targetMeasure : Measure W} {m : Ω→W} (hm : MeasurePreserving m ρ targetMeasure)
    (f : W→ℝ) (hf : Measurable f) : (∫ a, f (m a) ∂ρ) = ∫ w,f w ∂targetMeasure := by
  rw [← integral_map hm.measurable.aemeasurable hf.aestronglyMeasurable,hm.map_eq]

theorem coupled_replica_risks (I : FixedOracle (Multiplicity s) μ L δ) (i : Fin M)
    (hd : 0≤δ) (hn : ‖I.v‖^2=1) (r : FreeRule (Replica s (Multiplicity M)) T) (hr : r.Borel)
    (h : ReplicaOutputCoupling I i hd n r) :
    let e := (EuclideanSpace.basisFun (Fin M) ℝ) i
    let F := fun U => rotatedOracle (I.replicate e hd) U
    let d := ‖(krylov I.op I.v T)ᗮ.starProjection I.v‖^2
    (1-((n*s:ℕ):ℝ)/M)*d ≤ ∫ U,min 1 ((F U).loss r) ∂probabilityHaar _ ∧
      ∀ c : ℝ, 0<c → (probabilityHaar _).real {U | (F U).loss r < (1-c)*d} ≤ (((n*s:ℕ):ℝ)/M)/c := by
  obtain ⟨Ω,m,ρ,hρ,U,X,hu,hx,contained⟩ := h
  letI := m
  letI := hρ
  let e := (EuclideanSpace.basisFun (Fin M) ℝ) i
  let K := krylov I.op I.v T
  let F := fun U => rotatedOracle (I.replicate e hd) U
  let W := fun a => sampleToColumns (X a)
  let f := fun U => (F U).loss r
  have hf : Measurable f := rotated_loss_meas _ hr
  have hm : Measurable (fun u => min 1 (f u)) := measurable_const.min hf
  have hh : Measurable W := sampleToColumns_continuous.measurable.comp hx.measurable
  have hE : (∫ a,rowLeak i (W a) ∂ρ) ≤ ((n*s:ℕ):ℝ)/M := by
    have H := law_integral hx (fun x => rowLeak i (sampleToColumns x))
      ((measurable_rowLeak i).comp sampleToColumns_continuous.measurable)
    exact H.le.trans (ball_samples_mean_projection i)
  let x := fun a => orthoEquiv (U a) (freeOutput r (F (U a)).report)
  have norm1 : ‖signal I.v e‖^2=1 := by
    rw [signal_norm_sq,hn,show ‖e‖=1 from (EuclideanSpace.basisFun (Fin M) ℝ).orthonormal.norm_eq_one i]
    norm_num
  have eqn (a : Ω) : ‖signal I.v e+x a‖^2=f (U a) := by
    change _ = ‖(orthoEquiv (U a)).symm (signal I.v e)+freeOutput r (F (U a)).report‖^2
    conv_rhs => rw [← (orthoEquiv (U a)).norm_map (_+_),map_add,LinearIsometryEquiv.apply_symm_apply]
  constructor
  · change _ ≤ ∫ U,min 1 (f U) ∂probabilityHaar _
    rw [← law_integral hu _ hm]
    apply replica_coupled_mean ρ W hh K I.v i hE
    · apply (integrable_const (1:ℝ)).mono' (hm.comp hu.measurable).aestronglyMeasurable
      filter_upwards with a
      rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
      exact min_le_left .. 
    · filter_upwards [contained] with a ha
      by_cases low : f (U a) ≤ 1
      · exact ⟨x a,ha,by rw [min_eq_right low,eqn]⟩
      · exact ⟨0,Submodule.zero_mem _,by rw [min_eq_left (le_of_lt (lt_of_not_ge low)),add_zero,norm1]⟩
  · intro c hc
    change (probabilityHaar _).real {u | f u < _} ≤ _
    rw [← hu.map_eq,map_measureReal_apply hu.measurable (measurableSet_lt hf measurable_const)]
    apply replica_coupled_success ρ W hh K I.v i hE (fun a => f (U a)) hc
    filter_upwards [contained] with a ha
    exact ⟨x a,ha,(eqn a).le⟩

end
end FiniteHorizon.Dynamic
