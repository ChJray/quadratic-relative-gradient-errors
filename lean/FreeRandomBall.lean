import FreeRandomGeometry
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.ConditionalProbability
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace

open scoped InnerProductSpace BigOperators
open MeasureTheory Set Metric
namespace FiniteHorizon.Dynamic
noncomputable section
section Ball
variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V]

/-- Uniform probability on the closed unit ball in the full ambient space. -/
def unitBallLaw : Measure V := ProbabilityTheory.cond volume (closedBall 0 1)

instance unitBallLaw_probability : IsProbabilityMeasure (unitBallLaw V) :=
  ProbabilityTheory.cond_isProbabilityMeasure_of_finite
    (measure_closedBall_pos volume 0 (by norm_num : (0:ℝ)<1)).ne' measure_closedBall_lt_top.ne

variable {V}
theorem unitBallLaw_preserving (e : V ≃ₗᵢ[ℝ] V) :
    MeasurePreserving e (unitBallLaw V) (unitBallLaw V) := by
  let B := closedBall (0:V) 1
  have ep : e ⁻¹' B=B := by ext x; simp [B]
  have h := e.measurePreserving.restrict_preimage (s:=B) measurableSet_closedBall
  rw [ep] at h
  refine ⟨e.continuous.measurable,?_⟩
  change Measure.map e ((volume B)⁻¹ • volume.restrict B) = _
  rw [Measure.map_smul,h.map_eq]
  rfl

theorem unitBallLaw_subspace (D : Submodule ℝ V) (hD : D ≠ ⊤) : unitBallLaw V D = 0 :=
  ProbabilityTheory.cond_absolutelyContinuous (Measure.addHaar_submodule volume D hD)

end Ball
variable {s M n : ℕ}
abbrev RawBallSamples (s M n : ℕ) := Fin n → Replica s (Multiplicity M)
def sampleToColumns (X : RawBallSamples s M n) : ColumnSample M (n*s) :=
  fun i j => X (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2 i

theorem sampleToColumns_continuous :
    Continuous (sampleToColumns (s:=s) (M:=M) (n:=n)) := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  exact (PiLp.continuous_apply 2 _ i).comp
    ((PiLp.continuous_apply 2 _ (finProdFinEquiv.symm j).2).comp (continuous_apply _))

def rawBallLaw (s M n : ℕ) : Measure (RawBallSamples s M n) :=
  Measure.pi (fun _ => unitBallLaw (Replica s (Multiplicity M)))
instance rawBallLaw_probability : IsProbabilityMeasure (rawBallLaw s M n) := by
  unfold rawBallLaw; infer_instance

/-- Reshaping n independent ball draws in sM dimensions into ns rows gives
the manuscript's expected coordinate leakage. The rows in an individual
ball draw need not be independent. -/
theorem ball_samples_mean_projection (i : Fin M) :
    (∫ X : RawBallSamples s M n, rowLeak i (sampleToColumns X) ∂rawBallLaw s M n) ≤ ((n*s:ℕ):ℝ)/M := by
  let b := EuclideanSpace.basisFun (Fin M) ℝ
  let rows := fun (X : RawBallSamples s M n) => rowsOf (sampleToColumns X)
  let D := fun (X : RawBallSamples s M n) => rowSpace (sampleToColumns X)
  apply exchangeable_rows_mean_projection (rawBallLaw s M n) b rows i (D:=D) (hD:=fun _ => rfl)
  · intro k
    exact integrable_rowLeak _ _ sampleToColumns_continuous.measurable k
  · intro j
    let p := Equiv.swap i j
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ p
    let Q := LinearIsometryEquiv.piLpCongrRight 2 (fun _ : Fin s => U)
    let σ := MeasurableEquiv.piCongrRight (fun _ : Fin n => Q.toHomeomorph.toMeasurableEquiv)
    refine ⟨U,σ,measurePreserving_pi _ _ (fun _ => unitBallLaw_preserving Q),?_,?_⟩
    · simp only [b,EuclideanSpace.basisFun_apply,U,EuclideanSpace.piLpCongrLeft_single]
      rw [show p i=j from Equiv.swap_apply_left i j]
    · intro X
      rw [show D X=Submodule.span ℝ (Set.range (rows X)) from rfl,Submodule.map_span,←Set.range_comp]
      change Submodule.span ℝ (Set.range (fun k => U (rows X k))) =
        Submodule.span ℝ (Set.range (fun k => rows (σ X) k))
      congr 2
end
end FiniteHorizon.Dynamic
