import HaarFlag
import FreeRandomBall

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ICML.Haar
open FiniteHorizon.Dynamic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem measurable_ortho_apply : Measurable (fun p : Orth V × V => orthoEquiv p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).clm_apply continuous_snd).measurable

/-- Canonically rotate a sample onto its positive radius along e while fixing W. -/
def align {W : Submodule ℝ V} {e : V} (he : e ∈ Wᗮ) (x : V) : fixing W :=
  let b := Wᗮ.starProjection x
  ⟨sectionAt b (‖b‖ • e),section_fixing (Wᗮ.orthogonalProjection x).prop (Wᗮ.smul_mem _ he)⟩

theorem measurable_align {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) :
    Measurable (align he) := by
  apply Measurable.subtype_mk
  exact flip_measurable.comp (Wᗮ.starProjection.continuous.measurable.sub
    (Wᗮ.starProjection.continuous.norm.measurable.smul measurable_const))

theorem align_apply {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1) (x : V) :
    orthoEquiv (align he x).val x = W.starProjection x + ‖Wᗮ.starProjection x‖ • e := by
  let r := align he x
  let b := Wᗮ.starProjection x
  have h : ‖b‖ = ‖‖b‖ • e‖ := by simp [norm_smul,hn]
  calc
    orthoEquiv r.val x = orthoEquiv r.val (W.starProjection x + b) := congrArg _ (W.starProjection_add_starProjection_orthogonal x).symm
    _ = _ := by rw [map_add,mem_fixing.mp r.prop (W.starProjection x) (W.orthogonalProjection x).prop]; congr 1; exact sectionAt_apply h

def radialDraw (W : Submodule ℝ V) (x y : V) : V := W.starProjection x + ‖Wᗮ.starProjection x‖ • y

theorem measurable_radialDraw (W : Submodule ℝ V) :
    Measurable (Function.uncurry (radialDraw W)) :=
  ((W.starProjection.continuous.comp continuous_fst).add
    ((Wᗮ.starProjection.continuous.norm.comp continuous_fst).smul continuous_snd)).measurable

/-- In an arbitrary previously revealed reference subspace W, the fresh
unit-ball draw can use exactly the direction g(e) that the real query reveals.
Its W component and its residual radius come from a separate fresh ball. -/
theorem radialDraw_law {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1) :
    let μ := probabilityHaar (fixing W)
    let B := unitBallLaw V
    MeasurePreserving (fun p : V × fixing W => radialDraw W p.1 (orthoEquiv p.2.val e)) (B.prod μ) B := by
  intro μ B
  have shift := (MeasurePreserving.id B).skew_product (μc:=μ)
    (g:=fun x g => g*align he x) (measurable_snd.mul ((measurable_align he).comp measurable_fst))
    (ae_of_all _ fun x => (measurePreserving_mul_right μ (align he x)).map_eq)
  have act := (MeasurePreserving.id μ).skew_product (μc:=B)
    (g:=fun (g : fixing W) (x : V) => orthoEquiv g.val x)
    (measurable_ortho_apply.comp ((measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd))
    (ae_of_all _ fun g => (unitBallLaw_preserving (orthoEquiv g.val)).map_eq)
  have result := ((measurePreserving_snd.comp act).comp Measure.measurePreserving_swap).comp shift
  convert result using 1
  funext ⟨x,g⟩
  change _ = orthoEquiv g.val (orthoEquiv (align he x).val x)
  rw [align_apply he hn,map_add,map_smul,mem_fixing.mp g.prop (W.starProjection x) (W.orthogonalProjection x).prop]
  rfl

/-- The new ball and the remaining unobserved matrix are independent. -/
theorem radialDraw_joint {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1) :
    let μ := probabilityHaar (fixing W)
    let ν := probabilityHaar (fixing (W ⊔ ℝ ∙ e))
    let B := unitBallLaw V
    MeasurePreserving (fun p : V × fixing W => (radialDraw W p.1 (orthoEquiv p.2.val e),flagPart he p.2))
      (B.prod μ) (B.prod ν) := by
  intro μ ν B
  let o := fun g : fixing W => orthoEquiv g.val e
  have ho : Measurable o := (eval_measurable e).comp measurable_subtype_coe
  have ho' : MeasurePreserving o μ (μ.map o) := ⟨ho,rfl⟩
  have prod := (MeasurePreserving.id B).prod (peel_flag he)
  have rearr := (measurePreserving_prodAssoc B (μ.map o) ν).symm
  have arg := rearr.comp prod
  have draw : MeasurePreserving (Function.uncurry (radialDraw W)) (B.prod (μ.map o)) B := by
    refine ⟨measurable_radialDraw _,?_⟩
    have h := (MeasurePreserving.id B).prod ho'
    rw [← h.map_eq,Measure.map_map (measurable_radialDraw _) h.measurable]
    exact (radialDraw_law he hn).map_eq
  exact (draw.prod (MeasurePreserving.id ν)).comp arg

end ICML.Haar
