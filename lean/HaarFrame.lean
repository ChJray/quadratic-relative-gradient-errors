import HaarCompletion

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ICML.Haar
open FiniteHorizon.Dynamic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- An input already in the old flag consumes an arbitrary fresh filler. -/
def selectInput (W : Submodule ℝ V) (x fallback : V) : V := by
  classical
  exact if Wᗮ.starProjection x=0 then fallback else x

theorem measurable_selectInput (W : Submodule ℝ V) : Measurable (Function.uncurry (selectInput W)) :=
  measurable_snd.ite (measurableSet_eq_fun (Wᗮ.starProjection.continuous.measurable.comp measurable_fst) measurable_const) measurable_fst

theorem zero_perp_mem (W : Submodule ℝ V) {x : V} (h : Wᗮ.starProjection x=0) : x∈W := by
  have t := W.starProjection_add_starProjection_orthogonal x
  rw [h,add_zero] at t
  rw [← t]
  exact (W.orthogonalProjection x).prop

theorem extend_known {W : Submodule ℝ V} {e : V} (g : fixing W) {x : V} (hx : x∈W) :
    orthoEquiv (g.val)⁻¹ x∈W ⊔ (ℝ ∙ e) := by
  rw [mem_fixing.mp ((fixing W).inv_mem g.prop) x hx]
  exact (le_sup_left : W≤W ⊔ (ℝ ∙ e)) hx

/-- In the updated source frame all of the requested vector is exposed, even
if the request was in the previously known span. -/
theorem input_known {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1) (x f : V) :
    orthoEquiv (frame he (selectInput W x f)).val⁻¹ x ∈ W ⊔ (ℝ ∙ e) := by
  classical
  by_cases hz : Wᗮ.starProjection x=0
  · exact extend_known _ (zero_perp_mem W hz)
  · rw [show selectInput W x f=x by unfold selectInput; rw [if_neg hz]]
    let F := frame he x
    have h : x = orthoEquiv F.val (W.starProjection x + ‖Wᗮ.starProjection x‖ • e) := by
      rw [map_add,map_smul,mem_fixing.mp F.prop (W.starProjection x) (W.orthogonalProjection x).prop,
        frame_axis he hn,radius_direction,W.starProjection_add_starProjection_orthogonal]
    have eqn : orthoEquiv F.val⁻¹ x = W.starProjection x + ‖Wᗮ.starProjection x‖ • e := by
      rw [map_inv]
      exact (orthoEquiv F.val).symm_apply_eq.mpr h
    rw [eqn]
    exact Submodule.add_mem_sup (W.orthogonalProjection x).prop
      ((ℝ ∙ e).smul_mem _ (Submodule.mem_span_singleton_self e))

/-- If x is not in the old span, the new axis lies in span(W,x). -/
theorem frame_bound {W C : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1)
    (P : Orth V) (x : V) (old : ∀ z∈W, orthoEquiv P z∈C)
    (fresh : orthoEquiv P x ∈ C) (hz : Wᗮ.starProjection x≠0) :
    ∀ z∈W ⊔ (ℝ ∙ e), orthoEquiv (P*(frame he x).val) z ∈ C := by
  let A := (orthoEquiv (P*(frame he x).val)).toLinearEquiv.toLinearMap
  change W ⊔ (ℝ ∙ e) ≤ C.comap A
  apply sup_le
  · intro z h
    change orthoEquiv P (orthoEquiv (frame he x).val z) ∈ C
    rw [mem_fixing.mp (frame he x).prop z h]
    exact old z h
  · apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    change orthoEquiv P (orthoEquiv (frame he x).val e) ∈ C
    rw [frame_axis he hn,direction,if_neg hz,map_smul]
    apply C.smul_mem
    rw [W.starProjection_orthogonal_val,map_sub]
    exact C.sub_mem fresh (old _ (W.orthogonalProjection x).prop)

section Invert
variable (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [SecondCountableTopology G]
instance : (probabilityHaar G).IsInvInvariant where
  inv_eq_self := by
    let μ := probabilityHaar G
    haveI : IsProbabilityMeasure μ.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
    haveI : μ.inv.IsHaarMeasure := {}
    exact Measure.isHaarMeasure_eq_of_isProbabilityMeasure μ.inv μ
end Invert

set_option maxHeartbeats 3000000 in
/-- Sample a source/target-coordinate update. The source frame may depend
arbitrarily (measurably) on the complete old history and a private filler.
The target uses an independent uniform ball, and the new residual is Haar. -/
theorem complete_between {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1)
    (P : Orth V) (S : fixing W) :
    let μ := probabilityHaar (fixing W)
    let ν := probabilityHaar (fixing (W ⊔ ℝ ∙ e))
    let B := unitBallLaw V
    let ι := liftFixing (W:=W) (S:=W ⊔ ℝ ∙ e) le_sup_left
    MeasurePreserving (fun p : V × fixing (W ⊔ ℝ ∙ e) =>
      frame he (orthoEquiv P⁻¹ p.1) * ι p.2 * S⁻¹) (B.prod ν) μ := by
  intro μ ν B ι
  have pr := (unitBallLaw_preserving (orthoEquiv P⁻¹)).prod (MeasurePreserving.id ν)
  have h := (complete_law he hn).comp pr
  exact ((measurePreserving_mul_right μ S⁻¹).comp h : _)

set_option maxHeartbeats 3000000 in
/-- Symmetric case for a query addressed in latent coordinates. -/
theorem complete_between_reverse {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1)
    (P : Orth V) (S : fixing W) :
    let μ := probabilityHaar (fixing W)
    let ν := probabilityHaar (fixing (W ⊔ ℝ ∙ e))
    let B := unitBallLaw V
    let ι := liftFixing (W:=W) (S:=W ⊔ ℝ ∙ e) le_sup_left
    MeasurePreserving (fun p : V × fixing (W ⊔ ℝ ∙ e) =>
      S * ι p.2 * (frame he (orthoEquiv P⁻¹ p.1))⁻¹) (B.prod ν) μ := by
  intro μ ν B ι
  have pr := (MeasurePreserving.id B).prod (Measure.measurePreserving_inv ν)
  have h := (Measure.measurePreserving_inv μ).comp ((complete_between he hn P S).comp pr)
  convert h using 1
  funext ⟨x,g⟩
  apply Subtype.ext
  change S.val*g.val*(frame he (orthoEquiv P⁻¹ x)).val⁻¹ =
    ((frame he (orthoEquiv P⁻¹ x)).val*g.val⁻¹*S.val⁻¹)⁻¹
  simp [mul_assoc]

end ICML.Haar
