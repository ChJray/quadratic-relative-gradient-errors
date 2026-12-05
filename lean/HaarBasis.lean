import HaarFlag
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open MeasureTheory Set Module
open scoped InnerProductSpace
namespace ICML.Haar
section Geometry
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

theorem exists_unit_complement (W : Submodule ℝ V) (h : finrank ℝ W<finrank ℝ V) :
    ∃ e : V, e∈Wᗮ ∧ ‖e‖=1 := by
  have hd := W.finrank_add_finrank_orthogonal
  have hp : 0<finrank ℝ Wᗮ := by omega
  obtain ⟨u,hu⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hp
  have hn : (u:V) ≠ 0 := by simpa using hu
  refine ⟨‖(u:V)‖⁻¹ • (u:V),Wᗮ.smul_mem _ u.property,?_⟩
  simp [norm_smul,hn]

theorem finrank_extend_le (W : Submodule ℝ V) (e : V) :
    finrank ℝ (W ⊔ ℝ ∙ e : Submodule ℝ V) ≤ finrank ℝ W+1 := by
  apply (W.finrank_add_le_finrank_add_finrank _).trans
  apply Nat.add_le_add_left
  exact finrank_span_le_card ({e} : Set V)

theorem fixing_bot_law : MeasurePreserving (fun g : fixing (⊥ : Submodule ℝ V) => g.val)
    (probabilityHaar (fixing (⊥ : Submodule ℝ V))) (probabilityHaar (Orth V)) := by
  apply MonoidHom.measurePreserving (f:=(fixing (⊥ : Submodule ℝ V)).subtype) continuous_subtype_val _ (by simp)
  intro g
  refine ⟨⟨g,mem_fixing.mpr ?_⟩,rfl⟩
  intro x hx
  rw [show x=0 from hx, map_zero]
end Geometry

variable {S V : Type*} [MeasurableSpace S] [MeasurableSpace V] {ν : Measure S} {μ : Measure V}
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] {n : ℕ} {F : S→Fin n→V}

theorem snoc_draw (h : MeasurePreserving F ν (Measure.pi fun _ => μ)) :
    MeasurePreserving (fun p : S×V => Fin.snoc (F p.1) p.2)
      (ν.prod μ) (Measure.pi fun _ : Fin (n+1) => μ) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => V) (Fin.last n)
  have mp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) (Fin.last n)).symm
  have H := (mp.comp Measure.measurePreserving_swap).comp (h.prod (MeasurePreserving.id μ))
  convert H using 1
  funext p
  exact (Fin.insertNth_last' p.2 (F p.1)).symm

theorem snoc_first_draw (h : MeasurePreserving F ν (Measure.pi fun _ => μ)) :
    MeasurePreserving (fun p : (S×V)×V => Fin.snoc (F p.1.1) p.1.2)
      ((ν.prod μ).prod μ) (Measure.pi fun _ : Fin (n+1) => μ) :=
  (snoc_draw h).comp measurePreserving_fst

theorem snoc_second_draw (h : MeasurePreserving F ν (Measure.pi fun _ => μ)) :
    MeasurePreserving (fun p : (S×V)×V => Fin.snoc (F p.1.1) p.2)
      ((ν.prod μ).prod μ) (Measure.pi fun _ : Fin (n+1) => μ) :=
  (snoc_draw h).comp (measurePreserving_fst.prod (MeasurePreserving.id μ))

end ICML.Haar
