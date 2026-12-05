import HaarBall

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ICML.Haar
open FiniteHorizon.Dynamic
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- The next frame axis. A vector lying in the old flag uses the reference axis. -/
def direction (W : Submodule ℝ V) (e x : V) : V := by
  classical
  exact if Wᗮ.starProjection x=0 then e else ‖Wᗮ.starProjection x‖⁻¹ • Wᗮ.starProjection x

theorem direction_measurable (W : Submodule ℝ V) (e : V) : Measurable (direction W e) :=
  measurable_const.ite (measurableSet_eq_fun Wᗮ.starProjection.continuous.measurable measurable_const)
    (Wᗮ.starProjection.continuous.norm.measurable.inv.smul Wᗮ.starProjection.continuous.measurable)

theorem direction_mem {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (x : V) : direction W e x∈Wᗮ := by
  unfold direction; split
  · exact he
  · exact Wᗮ.smul_mem _ (Wᗮ.orthogonalProjection x).prop

theorem direction_norm {W : Submodule ℝ V} {e : V} (hn : ‖e‖=1) (x : V) : ‖direction W e x‖=1 := by
  unfold direction; split
  · exact hn
  · rename_i h
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

theorem radius_direction (W : Submodule ℝ V) (e x : V) :
    ‖Wᗮ.starProjection x‖ • direction W e x = Wᗮ.starProjection x := by
  unfold direction; split
  · rename_i h; simp [h]
  · rename_i h; rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr h),one_smul]

def frame {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (x : V) : fixing W :=
  ⟨sectionAt e (direction W e x),section_fixing he (direction_mem he x)⟩

theorem frame_measurable {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) :
    Measurable (frame he) :=
  (flip_measurable.comp (measurable_const.sub (direction_measurable W e))).subtype_mk

theorem frame_axis {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1) (x : V) :
    orthoEquiv (frame he x).val e = direction W e x :=
  sectionAt_apply (hn.trans (direction_norm hn x).symm)

theorem radial_dir {W : Submodule ℝ V} {e y x : V} (hy : y∈Wᗮ) (hn : ‖y‖=1)
    (hx : Wᗮ.starProjection x≠0) : direction W e (radialDraw W x y)=y := by
  let r := ‖Wᗮ.starProjection x‖
  have hpos : 0<r := norm_pos_iff.mpr hx
  have h1 : Wᗮ.starProjection (W.starProjection x)=0 := by
    change ((Wᗮ.orthogonalProjection (W.starProjection x)):V)=0
    rw [Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero]; rfl
    simpa using (W.orthogonalProjection x).prop
  have h2 : Wᗮ.starProjection y=y := (Submodule.starProjection_eq_self_iff).mpr hy
  have h3 : Wᗮ.starProjection (radialDraw W x y)=r•y := by rw [radialDraw,map_add,map_smul,h1,h2,zero_add]
  have hy0 : y≠0 := fun h => by simp [h] at hn
  simp [direction,h3,smul_ne_zero hpos.ne' hy0,norm_smul,hn,Real.norm_eq_abs,abs_of_pos hpos,smul_smul,hpos.ne']

theorem radius_ae {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1) :
    ∀ᵐ x ∂unitBallLaw V, Wᗮ.starProjection x≠0 := by
  have hw : W ≠ ⊤ := by
    rintro rfl
    simp at he
    simp [he] at hn
  have hx : ∀ᵐ x ∂unitBallLaw V, x∉W := by
    rw [ae_iff]; simpa using unitBallLaw_subspace W hw
  filter_upwards [hx] with x hx
  intro hz
  apply hx
  have h := W.starProjection_add_starProjection_orthogonal x
  rw [hz,add_zero] at h
  rw [← h]
  exact (W.orthogonalProjection x).prop

/-- Complete a Haar element fixing W from an iid ball sample and independent
Haar stabilizer of the next flag. W and e may be any fixed flag and unit axis. -/
theorem complete_law {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1) :
    let μ := probabilityHaar (fixing W)
    let ν := probabilityHaar (fixing (W ⊔ ℝ ∙ e))
    let B := unitBallLaw V
    let ι := liftFixing (W:=W) (S:=W ⊔ ℝ ∙ e) le_sup_left
    MeasurePreserving (fun p : V × fixing (W ⊔ ℝ ∙ e) => frame he p.1 * ι p.2) (B.prod ν) μ := by
  intro μ ν B ι
  let f := fun p : V × fixing (W ⊔ ℝ ∙ e) => frame he p.1 * ι p.2
  have hι : Measurable ι := Measurable.subtype_mk measurable_subtype_coe
  have hf : Measurable f := ((frame_measurable he).comp measurable_fst).mul (hι.comp measurable_snd)
  let u := fun p : V × fixing W => (radialDraw W p.1 (orthoEquiv p.2.val e),flagPart he p.2)
  have hu : MeasurePreserving u (B.prod μ) (B.prod ν) := radialDraw_joint he hn
  refine ⟨hf,?_⟩
  rw [← hu.map_eq,Measure.map_map hf hu.measurable]
  have h : f ∘ u =ᵐ[B.prod μ] Prod.snd := by
    filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae (radius_ae he hn)] with p hp
    apply Subtype.ext
    change sectionAt e (direction W e (radialDraw W p.1 (orthoEquiv p.2.val e))) *
      ((sectionAt e (orthoEquiv p.2.val e))⁻¹*p.2.val) = p.2.val
    rw [radial_dir (image_orthogonal p.2 he) (((orthoEquiv p.2.val).norm_map e).trans hn) hp,mul_inv_cancel_left]
  rw [Measure.map_congr h]
  exact measurePreserving_snd.map_eq

end ICML.Haar
