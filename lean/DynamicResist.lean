import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

open scoped BigOperators InnerProductSpace
namespace FiniteHorizon.Dynamic
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A single Householder reflection puts an arbitrary query into an enlarged
revealed subspace, fixing every vector in the old revealed subspace. -/
theorem steer_query (W P : Submodule ℝ V) (hWP : W≤P) (u : V) (hu : u∈Wᗮ) (hP : u∈P)
    (hn : ‖u‖=1) (x : V) :
    ∃ R : V ≃ₗᵢ[ℝ] V, (∀ z∈W, R z=z) ∧ R x∈P := by
  let w := W.starProjection x
  let a := Wᗮ.starProjection x
  let b := ‖a‖ • u
  have hw : w∈W := (W.orthogonalProjection x).prop
  have ha : a∈Wᗮ := (Wᗮ.orthogonalProjection x).prop
  have hb : b∈Wᗮ := Wᗮ.smul_mem _ hu
  have hn' : ‖a‖=‖b‖ := by simp [b,norm_smul,hn]
  let R := (ℝ ∙ (a-b))ᗮ.reflection
  have hfix (z : V) (hz : z∈W) : R z=z := by
    apply Submodule.reflection_mem_subspace_eq_self
    apply Submodule.mem_orthogonal_singleton_iff_inner_left.mpr
    exact Submodule.inner_right_of_mem_orthogonal hz (Wᗮ.sub_mem ha hb)
  refine ⟨R,hfix,?_⟩
  rw [← show w+a=x from W.starProjection_add_starProjection_orthogonal x,map_add,hfix w hw,
    show R a=b from Submodule.reflection_sub hn']
  exact P.add_mem (hWP hw) (P.smul_mem _ hP)

/-- Deterministic oracle methods unrestricted in how their next query or final
estimate depends on the previous actual answers. -/
structure FreeRule (V : Type) (T : ℕ) where
  ask : (j : ℕ) → (Fin j → V) → V
  finish : (Fin T → V) → V

namespace FreeRule
def asked {T : ℕ} (r : FreeRule V T) (d : ℕ → V) (i : ℕ) := r.ask i (fun k => d k.val)
end FreeRule

/-- Induction over the actual oracle transcript. At each call a reflection
fixes every earlier latent query and answer. After steering the output, the
entire transcript is supplied by a single fixed conjugate of the oracle. -/
theorem resisting_transcript {T : ℕ} (r : FreeRule V T) (aff : V → V)
    (W P : ℕ → Submodule ℝ V)
    (win : ∀ i≤T, W i≤P i) (step : ∀ i<T, P i≤W (i+1))
    (axis : ∀ i≤T, ∃ u : V, u∈(W i)ᗮ ∧ u∈P i ∧ ‖u‖=1)
    (ans : ∀ i<T, ∀ x∈P i, aff x∈W (i+1)) :
    ∃ (U : V ≃ₗᵢ[ℝ] V) (d : ℕ → V),
      (∀ i<T, U (d i)=aff (U (r.asked d i))) ∧
        U (r.finish (fun i => d i.val))∈P T := by
  classical
  have ind (j : ℕ) (hj : j≤T) : ∃ (U : V ≃ₗᵢ[ℝ] V) (d : ℕ → V), ∀ i<j,
      U (r.asked d i)∈W j ∧ U (d i)∈W j ∧ U (d i)=aff (U (r.asked d i)) := by
    induction j with
    | zero => exact ⟨LinearIsometryEquiv.refl ℝ V,fun _ => 0,by omega⟩
    | succ j ih =>
      have hj' : j<T := hj
      have hjt := hj'.le
      obtain ⟨U,d,history⟩ := ih hjt
      obtain ⟨u,hu,hp,hn⟩ := axis j hjt
      obtain ⟨R,hfix,hq⟩ := steer_query (W j) (P j) (win j hjt) u hu hp hn (U (r.asked d j))
      let U' := U.trans R
      let a := U'.symm (aff (U' (r.asked d j)))
      let d' := Function.update d j a
      have agree (i : ℕ) (hi : i≤j) : r.asked d' i = r.asked d i := by
        apply congrArg (r.ask i)
        funext k
        exact Function.update_of_ne (by omega : k.val≠j) _ _
      have inc : W j≤W (j+1) := (win j hjt).trans (step j hj')
      refine ⟨U',d',?_⟩
      intro i hi
      rw [agree i (by omega)]
      by_cases he : i=j
      · subst i
        rw [show d' j=a from Function.update_self ..]
        simp only [a,LinearIsometryEquiv.apply_symm_apply]
        exact ⟨step j hj' hq,ans j hj' _ hq,True.intro⟩
      · rw [show d' i=d i from Function.update_of_ne he _ _]
        obtain ⟨hq',ha',hd'⟩ := history i (by omega)
        change R (U (r.asked d i))∈_ ∧ R (U (d i))∈_ ∧ R (U (d i))=aff (R (U (r.asked d i)))
        rw [hfix _ hq',hfix _ ha']
        exact ⟨inc hq',inc ha',hd'⟩
  obtain ⟨U,d,history⟩ := ind T le_rfl
  obtain ⟨u,hu,hp,hn⟩ := axis T le_rfl
  obtain ⟨R,hfix,hfin⟩ := steer_query (W T) (P T) (win T le_rfl) u hu hp hn
    (U (r.finish (fun i => d i.val)))
  refine ⟨U.trans R,d,?_,hfin⟩
  intro i hi
  obtain ⟨hq,ha,h⟩ := history i hi
  change R (U (d i))=aff (R (U (r.asked d i)))
  rwa [hfix _ ha,hfix _ hq]

end
end FiniteHorizon.Dynamic
