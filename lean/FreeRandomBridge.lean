import HaarProgram
import FreeRandomTranscript
import FreeRandomEnd

open MeasureTheory ICML.Haar
namespace FiniteHorizon.Dynamic
noncomputable section

/-- The raw multiplicity dimension is sufficient for all forward and inverse
half-steps, including the free final output. -/
theorem replica_finrank {s M : ℕ} : Module.finrank ℝ (Replica s (Multiplicity M))=s*M := by
  rw [(WithLp.linearEquiv 2 ℝ (Fin s→Multiplicity M)).finrank_eq,Module.finrank_pi_fintype]
  simp [Multiplicity]

/-- Instantiate the general bidirectional Haar experiment on the genuine
physical oracle, keeping the complete algorithm/instance quantifier order. -/
theorem couplings_of_dual_program (T : ℕ) {μ L δ : ℝ} (hd : 0≤δ)
    (program : ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      [MeasurableSpace V] [BorelSpace V] (fw : ℕ→Bool) (qu : Questions V) (n : ℕ),
      (∀ i, Measurable (qu i)) → n≤Module.finrank ℝ V →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (_ : IsProbabilityMeasure ρ)
        (U : Ω→Orth V) (R : Ω→ℕ→V), MeasurePreserving U ρ (probabilityHaar (Orth V)) ∧
        MeasurePreserving (fun z (i : Fin n) => R z i.val) ρ (Measure.pi (fun _ => unitBallLaw V)) ∧
        ∀ᵐ z ∂ρ, ∀ j<n, fw j=true → dualTrace fw qu (U z) j ∈ dualSpan fw qu (U z) (R z) (j+1)) :
    HasReplicaCouplings T μ L δ hd := by
  intro s M hs hM I r hr i
  let V := Replica s (Multiplicity M)
  let e := (EuclideanSpace.basisFun (Fin M) ℝ) i
  let F := I.replicate e hd
  have mf : Measurable F.report := F.op.continuous_of_finiteDimensional.measurable.comp
    (measurable_const.add measurable_id)
  have dim : 2*T+1≤Module.finrank ℝ V := by
    rw [show Module.finrank ℝ V=s*M from replica_finrank]
    exact hM.le.trans (Nat.le_mul_of_pos_left _ hs)
  obtain ⟨Ω,m,ρ,hρ,U,R,hU,hR,out⟩ := program V oracleForward (oracleAsk r F.report) (2*T+1)
    (oracleAsk_meas hr mf) dim
  letI := m
  letI := hρ
  refine ⟨Ω,m,ρ,hρ,U,fun z (i : Fin (2*T+1)) => R z i.val,hU,hR,?_⟩
  filter_upwards [out] with z hz
  exact dualSpan_actual_return I e hd r (U z) (R z) hz

end
end FiniteHorizon.Dynamic
