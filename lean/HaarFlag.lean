import HaarHouseholder

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ICML.Haar
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Pointwise stabilizer of the coordinates revealed to date. -/
def fixing (W : Submodule ℝ V) : Subgroup (Orth V) := ⨅ x : W, stabilizer (x : V)

@[simp] theorem mem_fixing {W : Submodule ℝ V} {g : Orth V} :
    g ∈ fixing W ↔ ∀ x ∈ W, orthoEquiv g x = x := by
  simp only [fixing, Subgroup.mem_iInf]
  exact ⟨fun h x hx => h ⟨x,hx⟩, fun h x => h x x.prop⟩

instance fixingCompact (W : Submodule ℝ V) : CompactSpace (fixing W) := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  rw [show ((fixing W : Subgroup (Orth V)) : Set (Orth V)) =
      ⋂ x : W, {g : Orth V | orthoEquiv g x = x} by ext g; simp [mem_fixing]]
  exact isClosed_iInter (fun x =>
    isClosed_eq ((ContinuousLinearMap.apply ℝ V (x:V)).continuous.comp continuous_subtype_val)
      continuous_const)

def liftFixing {W S : Submodule ℝ V} (h : W≤S) (g : fixing S) : fixing W :=
  ⟨g.val, mem_fixing.mpr fun x hx => mem_fixing.mp g.prop x (h hx)⟩

theorem image_orthogonal {W : Submodule ℝ V} (g : fixing W) {x : V} (hx : x∈Wᗮ) :
    orthoEquiv g.val x ∈ Wᗮ := by
  intro y hy
  change ⟪y,orthoEquiv g.val x⟫_ℝ = 0
  rw [← mem_fixing.mp g.prop y hy, (orthoEquiv g.val).inner_map_map]
  exact hx y hy

theorem section_fixing {W : Submodule ℝ V} {x y : V} (hx : x∈Wᗮ) (hy : y∈Wᗮ) :
    sectionAt x y ∈ fixing W := by
  apply mem_fixing.mpr
  intro z hz
  change (ℝ ∙ (x-y))ᗮ.reflection z=z
  apply Submodule.reflection_mem_subspace_eq_self
  apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
  exact Submodule.inner_right_of_mem_orthogonal hz (Wᗮ.sub_mem hx hy)

theorem fixing_extend {W : Submodule ℝ V} {g : Orth V} (hg : g ∈ fixing W) {e : V}
    (he : orthoEquiv g e=e) : g ∈ fixing (W ⊔ ℝ ∙ e) := by
  apply mem_fixing.mpr
  let F := LinearMap.ker ((orthoEquiv g).toLinearEquiv.toLinearMap-LinearMap.id)
  have h (x : V) : x ∈ F ↔ orthoEquiv g x=x := by simp [F,sub_eq_zero]
  have l : W ⊔ (ℝ ∙ e) ≤ F := sup_le (fun x hx => (h x).mpr (mem_fixing.mp hg x hx))
    ((Submodule.span_singleton_le_iff_mem _ _).mpr ((h e).mpr he))
  exact fun x hx => (h x).mp (l hx)

def flagPart {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (g : fixing W) :
    fixing (W ⊔ ℝ ∙ e) :=
  ⟨(sectionAt e (orthoEquiv g.val e))⁻¹*g.val, fixing_extend
    ((fixing W).mul_mem ((fixing W).inv_mem (section_fixing he (image_orthogonal g he))) g.prop) (by
      change (orthoEquiv (sectionAt e (orthoEquiv g.val e))⁻¹) (orthoEquiv g.val e)=e
      rw [map_inv]
      exact (orthoEquiv _).symm_apply_eq.mpr (sectionAt_apply ((orthoEquiv g.val).norm_map e).symm).symm)⟩

variable [MeasurableSpace V] [BorelSpace V]

theorem measurable_flagPart {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) :
    Measurable (flagPart he) := by
  apply Measurable.subtype_mk
  exact (flip_measurable.comp (measurable_const.sub ((eval_measurable e).comp measurable_subtype_coe))).inv.mul measurable_subtype_coe

/-- An exact product decomposition of Haar for each stage of an orthogonal flag. -/
theorem peel_flag {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) :
    let μ := probabilityHaar (fixing W)
    let ν := probabilityHaar (fixing (W ⊔ ℝ ∙ e))
    let o := fun g : fixing W => orthoEquiv g.val e
    MeasurePreserving (fun g => (o g,flagPart he g)) μ ((μ.map o).prod ν) := by
  intro μ ν o
  let ι := liftFixing (W:=W) (S:=W ⊔ ℝ ∙ e) le_sup_left
  apply split μ ν ι o (flagPart he) (Measurable.subtype_mk measurable_subtype_coe)
    ((eval_measurable e).comp measurable_subtype_coe) (measurable_flagPart he)
  · intro g k
    change orthoEquiv g.val (orthoEquiv k.val e)=orthoEquiv g.val e
    rw [mem_fixing.mp k.prop e (show e ∈ W ⊔ (ℝ ∙ e) from (le_sup_right : (ℝ ∙ e) ≤ W ⊔ (ℝ ∙ e)) (Submodule.mem_span_singleton_self e))]
  · intro g k
    apply Subtype.ext
    change (sectionAt e (orthoEquiv g.val (orthoEquiv k.val e)))⁻¹*(g.val*k.val) =
      ((sectionAt e (orthoEquiv g.val e))⁻¹*g.val)*k.val
    rw [mem_fixing.mp k.prop e (show e ∈ W ⊔ (ℝ ∙ e) from (le_sup_right : (ℝ ∙ e) ≤ W ⊔ (ℝ ∙ e)) (Submodule.mem_span_singleton_self e))]
    exact (mul_assoc ..).symm

end ICML.Haar
