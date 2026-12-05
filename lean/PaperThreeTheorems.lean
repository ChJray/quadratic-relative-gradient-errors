import PaperFourteenPolicy
import FreeRandomClosedController
import CurvatureScaling
import FaberVerifiedEscapeWitness
import FaberVerifiedSuccessBudget
import NoiselessExact
import GradedPrimal
import PrimalBasisMatrices

/-! Manuscript entry points, in order of appearance: finite-horizon
equivalence, distance envelope and complexity, and first strict improvement.
The public statements below can be inspected with `#check` in Lean. -/
noncomputable section
namespace ICML.Paper
open QuadraticRate.ExteriorChart FiniteHorizon.Dynamic MeasureTheory

theorem manuscript_upper_controller {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ) (hu : δ<1) (T : ℕ) :
    UniformPhysicalController T μ L δ ((14*(paperRate hm hg δ)^T)^2) :=
  uniform_controller_above_primal T hm hg hd (paper_fourteen_strict hm hg hd hu T)

theorem pre_escape_finite_randomized_witness {μ L δ ε : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ)
    (hu : δ<1) (T : ℕ) (before : T<escapeTime μ L δ) (he : 0<ε) :
    ∃ s M : ℕ, ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (p : MeasurableFreePolicy S (Replica s (Multiplicity M)) T),
      ∃ F : FixedOracle (Replica s (Multiplicity M)) μ L δ, ‖F.v‖^2=1 ∧
        1-ε < ∫ z,min 1 (F.loss (p.rule z)) ∂ν := by
  have one := (pre_escape_randomized_value hm hg hd hu T before).1
  rw [(full_span_values T hm hg hd.le).2.1] at one
  exact finite_fixed_randomized_witness hg hd.le (one ▸ (primal_attained T hm hg hd.le hu.le).1) he

-- Theorem 1
#print axioms graded_finite_horizon
#print axioms graded_primal_values_eq
#print axioms finite_horizon_all_curvatures
#print axioms uniform_controller_above_primal_closed
#print axioms equal_curvature_games
#print axioms finite_fixed_randomized_witness_closed
#print axioms noiseless_exact_distance

-- Theorem 2
#print axioms paper_rate_is_exterior
#print axioms manuscript_envelope
#print axioms manuscript_upper_controller
#print axioms manuscript_random_and_conditional
#print axioms manuscript_finite_witness
#print axioms manuscript_root
#print axioms uniform_span_and_minimax_times
#print axioms uniform_least_accuracy_time
#print axioms uniform_success_times

-- Theorem 3
#print axioms physical_escape_halving_theta_all_scales
#print axioms escape_time_attained
#print axioms pre_escape_fixed_oracle
#print axioms pre_escape_randomized_value
#print axioms pre_escape_finite_randomized_witness
end ICML.Paper
