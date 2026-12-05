import HaarStage
import HaarBasis

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ICML.Haar
open FiniteHorizon.Dynamic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Before observing a query, the flag is zero and the actual hidden orientation
has its full Haar law. The empty prefix has exactly the empty product law. -/
def startStage (fw : ℕ→Bool) (qu : Questions V) : Stage fw qu 0 where
  Ω := Fin 0 → V
  ms := inferInstance
  ρ := Measure.pi (fun _ : Fin 0 => unitBallLaw V)
  prob := inferInstance
  W := ⊥
  dim := by simp
  P := fun _ => 1
  Q := fun _ => 1
  obs := fun _ _ => 0
  raw := fun _ _ => 0
  mP := measurable_const
  mQ := measurable_const
  mObs := fun _ => measurable_const
  mRaw := fun _ => measurable_const
  uniform := by
    simpa only [mixedOrientation,one_mul,inv_one,mul_one,Function.comp_def] using
      (fixing_bot_law (V:=V)).comp (measurePreserving_snd (μ:=Measure.pi (fun _ : Fin 0 => unitBallLaw V)))
  iid := by
    convert MeasurePreserving.id (Measure.pi (fun _ : Fin 0 => unitBallLaw V)) using 1
  good := Filter.Eventually.of_forall fun _ => by
    refine ⟨fun _ i hi => (Nat.not_lt_zero i hi).elim,?_,fun i hi => (Nat.not_lt_zero i hi).elim⟩
    intro z hz
    rw [show z=0 from hz,map_zero]; exact Submodule.zero_mem _

end ICML.Haar
