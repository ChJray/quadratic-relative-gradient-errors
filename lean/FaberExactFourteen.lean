import FaberCompactLimit
import FaberVerifiedBoundaryLimit
import FaberVerifiedPositive
import FreeRandomGreen

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Polynomial Filter Topology FiniteHorizon.Dynamic

/-- The sharp exterior correction on the entire complement of a compact convex set. -/
theorem DiskChart.faber_remainder_bound_sharp {K : Set ℂ} {a : ℂ} (A : DiskChart K a)
    (hK : IsCompact K) (hk : Convex ℝ K) (ha : a∈K) (n : ℕ) {z : ℂ} (hz : z∉K) :
    ‖(A.faberPolynomial n).eval z-(A.reciprocal z)⁻¹^n‖≤‖A.reciprocal z‖ := by
  apply A.sharp_of_no_bad ha n _ hz
  apply A.no_bad_of_boundary_limit hK hk ha n
  intro v c η l hη hl hv hp vc cin cc C Cp small
  exact A.boundary_limit_bound hK hk ha n hη hl hv hp vc cin cc Cp small

/-- The two physical disks produce every input to the sharp Faber envelope. -/
def physicalClassicalFaber {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) (hd1 : δ<1) :
    ClassicalFaber μ L δ (greenRate hm hg hd) := by
  let K := diskHull μ L δ
  let A := markedEndpointChart hm hg hd hd1
  have compact := diskHull_compact (δ:=δ) hm hg
  have conv : Convex ℝ K := convex_convexHull ℝ _
  have anchor : (L:ℂ)∈K := interior_subset (diskHull_interior (hm.trans hg) hd)
  have out := zero_outside_diskHull hm hg hd1
  have mark := markedEndpointChart_zero hm hg hd hd1
  have hr := greenRate_bounds hm hg hd hd1
  choose F deg eqF using A.real_faberPolynomial compact (diskHull_conj hm hg) anchor out mark
  refine { Φ := fun z => (A.reciprocal z)⁻¹, F := F, degree := deg,
           radius := ?_, operator := ?_, remainder := ?_, ray := fun _ => endpoint_faberRay hm hg hd hd1 }
  · rw [norm_inv,show A.reciprocal 0 = -((greenRate hm hg hd:ℝ):ℂ) from mark,norm_neg,Complex.norm_of_nonneg hr.1.le]
  · intro j
    apply Complexification.convexFaberBound_of_complex
    intro Z _ _ _ C hrange
    rw [eqF j]
    exact A.faber_operator_bound compact conv anchor C hrange j
  · intro j z hz
    change ‖((F j).map (algebraMap ℝ ℂ)).eval z-(A.reciprocal z)⁻¹^j‖ ≤ ‖(A.reciprocal z)⁻¹‖⁻¹
    rw [eqF j,norm_inv,inv_inv]
    exact A.faber_remainder_bound_sharp compact conv anchor j hz

/-- The finite-horizon constant and the root limit are in distance (RMS) units. -/
theorem physical_fourteen {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) (hu : δ<1) (T : ℕ) :
    let r := greenRate hm hg hd
    FixedPolynomialCap T μ L δ (14*r^T) ∧
    r^T ≤ Real.sqrt (sInf (changingGuarantees T μ L δ)) ∧
    Real.sqrt (sInf (changingGuarantees T μ L δ)) ≤ 14*r^T := by
  have H := physicalClassicalFaber hm hg hd hu
  have hr := greenRate_bounds hm hg hd hu
  exact ⟨faber_polynomial_envelope hm hg hu hr.1 hr.2 (H.inputs hm hg hd.le hu hr.1 hr.2) T,
    ((physical_green_root hm hg hd hu).1 T).1,
    (classical_faber_game_distance H hm hg hd hu hr.1 hr.2 T).2.1⟩

#print axioms DiskChart.faber_remainder_bound_sharp
#print axioms physicalClassicalFaber
#print axioms physical_fourteen
end QuadraticRate.ExteriorChart
