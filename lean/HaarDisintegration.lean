import Mathlib.MeasureTheory.Group.Prod

/-! Splitting a Haar isometry into an observed orbit coordinate and a fresh
independent Haar stabilizer. All formulas are for the joint law, including
observations of probability zero. -/
noncomputable section
open MeasureTheory Function
namespace ICML.Haar
variable {G H X Z : Type*} [Group G] [Group H]
  [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace X] [MeasurableSpace Z]
  [MeasurableMul₂ G] [MeasurableMul₂ H]

omit [Group H] [MeasurableMul₂ H] in
/-- If right translations preserve the full group law, acting by an
independent group element from a measurable subgroup preserves that law. -/
theorem independently_rotate (μ : Measure G) (ν : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [μ.IsMulRightInvariant]
    (ι : H → G) (hi : Measurable ι) :
    MeasurePreserving (fun p : G × H => p.1 * ι p.2) (μ.prod ν) μ := by
  have s := (MeasurePreserving.id ν).skew_product (μc:=μ)
    (g:=fun k g => g * ι k) (measurable_snd.mul (hi.comp measurable_fst))
    (ae_of_all _ (fun k => (measurePreserving_mul_right μ (ι k)).map_eq))
  exact (measurePreserving_snd.comp s).comp Measure.measurePreserving_swap

/-- Observing an orbit point of a right-invariant group element and retaining
its residual stabilizer coordinate produces the exact product of the orbit
and stabilizer laws. In particular the stabilizer is independent of the
observed orbit point, without a chosen regular conditional kernel. -/
theorem split (μ : Measure G) (ν : Measure H)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [μ.IsMulRightInvariant] [ν.IsMulLeftInvariant]
    (ι : H → G) (o : G → X) (d : G → H)
    (hi : Measurable ι) (ho : Measurable o) (hd : Measurable d)
    (orbit : ∀ g k, o (g*ι k)=o g)
    (residual : ∀ g k, d (g*ι k)=d g*k) :
    MeasurePreserving (fun g => (o g,d g)) μ ((μ.map o).prod ν) := by
  let f := fun g : G => (o g,d g)
  have hf : Measurable f := ho.prodMk hd
  have h₁ := independently_rotate μ ν ι hi
  have h₂ := (show MeasurePreserving o μ (μ.map o) from ⟨ho,rfl⟩).skew_product
    (g:=fun g k => d g*k) ((hd.comp measurable_fst).mul measurable_snd)
    (ae_of_all _ (fun g => (measurePreserving_mul_left ν (d g)).map_eq))
  refine ⟨hf,?_⟩
  conv_lhs => rw [← h₁.map_eq,Measure.map_map hf h₁.measurable]
  convert h₂.map_eq using 1
  congr 1
  funext p
  exact Prod.ext (orbit p.1 p.2) (residual p.1 p.2)

omit [Group G] [Group H] [MeasurableMul₂ G] [MeasurableMul₂ H] in
/-- A measurable choice of what coordinate system to use may depend on the
entire observed history, as long as the incoming unknown group element is
fresh. This is the update step for a sequence of adaptive reveals. -/
theorem adaptive_split
    (ρ : Measure Z) (μ : Measure G) (ν : Measure H) (ω : Measure X)
    [SFinite ρ] [SFinite μ] (next : Z → G → X × H)
    (hm : Measurable (uncurry next))
    (law : ∀ z, MeasurePreserving (next z) μ (ω.prod ν)) :
    MeasurePreserving (fun p : Z × G => (p.1, next p.1 p.2)) (ρ.prod μ) (ρ.prod (ω.prod ν)) :=
  (MeasurePreserving.id ρ).skew_product hm (ae_of_all _ fun z => (law z).map_eq)

end ICML.Haar
