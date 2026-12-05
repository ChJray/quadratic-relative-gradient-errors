import HaarDisintegration
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.Unique

noncomputable section
open MeasureTheory Set Metric
namespace ICML.Haar

variable (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
/-- Real orthogonal group with its operator-norm topology. -/
abbrev Orth := unitary (V →L[ℝ] V)
instance : MeasurableSpace (Orth V) := borel _
instance : BorelSpace (Orth V) := ⟨rfl⟩

instance : CompactSpace (Orth V) := by
  apply isCompact_iff_compactSpace.mp
  apply (isCompact_closedBall (0 : V →L[ℝ] V) 1).of_isClosed_subset
  · change IsClosed ({u : V →L[ℝ] V | star u * u = 1} ∩ {u | u * star u=1})
    exact (isClosed_eq (continuous_star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_star) continuous_const)
  · intro a ha
    change ‖a-0‖≤1
    rw [sub_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
      rw [ContinuousLinearMap.norm_map_of_mem_unitary ha,one_mul])

section CompactGroup
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
/-- Normalized Haar measure, pinned to value one on the full group. -/
def probabilityHaar : Measure G := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts G)
instance : (probabilityHaar G).IsHaarMeasure := by unfold probabilityHaar; infer_instance
instance : IsProbabilityMeasure (probabilityHaar G) where
  measure_univ := by simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
    (Measure.haarMeasure_self (K₀:=(⊤ : TopologicalSpace.PositiveCompacts G)))
instance : (probabilityHaar G).IsMulRightInvariant where
  map_mul_right_eq_self g := by
    let μ := probabilityHaar G
    haveI : IsProbabilityMeasure (μ.map (· * g)) := Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure _ _
end CompactGroup

variable {V}
def orthoEquiv : Orth V ≃* (V ≃ₗᵢ[ℝ] V) := unitary.linearIsometryEquiv
@[simp] theorem orthoEquiv_apply (u : Orth V) (x : V) : orthoEquiv u x = u.val x := rfl

/-- Fixing one observed vector is a closed subgroup. -/
def stabilizer (e : V) : Subgroup (Orth V) where
  carrier := {u | orthoEquiv u e=e}
  one_mem' := rfl
  mul_mem' := by intro a b (ha : orthoEquiv a e=e) (hb : orthoEquiv b e=e)
                 change orthoEquiv a (orthoEquiv b e)=e; rw [hb,ha]
  inv_mem' := by
    intro a (ha : orthoEquiv a e=e)
    change (orthoEquiv a⁻¹) e=e
    rw [map_inv]; change (orthoEquiv a).symm e=e
    exact (orthoEquiv a).symm_apply_eq.mpr ha.symm

instance stabCompact (e : V) : CompactSpace (stabilizer e) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  exact isClosed_eq ((ContinuousLinearMap.apply ℝ V e).continuous.comp continuous_subtype_val) continuous_const

end ICML.Haar
