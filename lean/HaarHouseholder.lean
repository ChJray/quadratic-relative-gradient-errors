import HaarOrientation
import Mathlib.Analysis.Normed.Operator.Bilinear
open scoped InnerProductSpace
open MeasureTheory
noncomputable section
namespace ICML.Haar
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The rank-one map x ↦ ⟪u,x⟫u, as a norm-continuous function of u. -/
private def rankOne (u : V) : V →L[ℝ] V :=
  (ContinuousLinearMap.smulRightL ℝ V V) (InnerProductSpace.toDual ℝ V u) u
private theorem rank_cont : Continuous (rankOne (V:=V)) :=
  ((ContinuousLinearMap.smulRightL ℝ V V).continuous.comp (InnerProductSpace.toDual ℝ V).continuous).clm_apply continuous_id

def flip (u : V) : Orth V := orthoEquiv.symm ((ℝ ∙ u)ᗮ.reflection)

private theorem flip_formula (u : V) :
    (flip u).val = ContinuousLinearMap.id ℝ V - (2/(‖u‖^2)) • rankOne u := by
  ext x
  change (ℝ ∙ u)ᗮ.reflection x = x - (2/‖u‖^2) • (⟪u,x⟫_ℝ • u)
  rw [Submodule.reflection_orthogonal_apply,Submodule.reflection_singleton_apply,neg_sub,smul_smul]
  congr 1
  rw [two_smul,←add_smul]
  congr 1
  change ⟪u,x⟫_ℝ / (‖u‖:ℝ)^2 + ⟪u,x⟫_ℝ / (‖u‖:ℝ)^2 = _
  ring

theorem flip_measurable [MeasurableSpace V] [BorelSpace V] : Measurable (flip (V:=V)) := by
  letI : MeasurableSpace (V →L[ℝ] V) := borel _
  letI : BorelSpace (V →L[ℝ] V) := ⟨rfl⟩
  change @Measurable _ _ _ (borel (Orth V)) _
  rw [borel_comap]
  apply (measurable_iff_comap_le).2
  rw [MeasurableSpace.comap_comp]
  apply (measurable_iff_comap_le).1
  change Measurable (fun u : V => (flip u).val)
  simp only [flip_formula]
  exact measurable_const.sub (((measurable_const.div (continuous_norm.measurable.pow_const 2))).smul rank_cont.measurable)

def sectionAt (e y : V) : Orth V := flip (e-y)
theorem sectionAt_apply {e y : V} (h : ‖e‖=‖y‖) : orthoEquiv (sectionAt e y) e=y := by
  change (ℝ ∙ (e-y))ᗮ.reflection e=y
  exact Submodule.reflection_sub h

private def remainder (e : V) (g : Orth V) : stabilizer e :=
  ⟨(sectionAt e (orthoEquiv g e))⁻¹*g, by
    change (orthoEquiv (sectionAt e (orthoEquiv g e))⁻¹) (orthoEquiv g e)=e
    rw [map_inv]
    exact (orthoEquiv _).symm_apply_eq.mpr (sectionAt_apply ((orthoEquiv g).norm_map e).symm).symm⟩

theorem eval_measurable [MeasurableSpace V] [BorelSpace V] (e : V) :
    Measurable (fun g : Orth V => orthoEquiv g e) :=
  ((ContinuousLinearMap.apply ℝ V e).continuous.comp continuous_subtype_val).measurable

private theorem rem_measurable [MeasurableSpace V] [BorelSpace V] (e : V) :
    Measurable (remainder e) := by
  apply Measurable.subtype_mk
  exact (flip_measurable.comp (measurable_const.sub (eval_measurable e))).inv.mul measurable_id

/-- The revealed image g(e) of any fixed vector under normalized orthogonal
Haar, and its residual orthogonal transformation fixing e, have product law.
The section is a concrete Borel Householder reflection. -/
theorem peel [MeasurableSpace V] [BorelSpace V] (e : V) :
    let μ := probabilityHaar (Orth V)
    let ν := probabilityHaar (stabilizer e)
    MeasurePreserving (fun g : Orth V => (orthoEquiv g e, remainder e g))
      μ ((μ.map (fun g => orthoEquiv g e)).prod ν) := by
  intro μ ν
  apply split μ ν Subtype.val _ _ measurable_subtype_coe (eval_measurable e) (rem_measurable e)
  · intro g k
    change orthoEquiv g (orthoEquiv k.val e)=orthoEquiv g e
    rw [show orthoEquiv k.val e=e from k.prop]
  · intro g k
    apply Subtype.ext
    let s := sectionAt e (orthoEquiv g e)
    change (sectionAt e (orthoEquiv g (orthoEquiv k.val e)))⁻¹*(g*k.val) = (s⁻¹*g)*k.val
    rw [show orthoEquiv k.val e=e from k.prop]
    exact (mul_assoc ..).symm

end ICML.Haar
