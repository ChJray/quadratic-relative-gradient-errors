import DynamicFixed
import Plateau

namespace ICML.Cert
open FiniteHorizon.Dynamic ICML.Plateau
open scoped BigOperators InnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem orbit_powers (B : V →ₗ[ℝ] V) (v : V) (j : ℕ) : powers B v j=(B^j) v := by
  induction j with
  | zero => simp [powers]
  | succ j ih => rw [powers,ih,pow_succ']; rfl

/-- Krylov membership supplies ordinary coefficients even when the previous
queries selected their coefficients from their past transcript. -/
theorem coefficients_of_krylov (B : V →ₗ[ℝ] V) (v : V) (T : ℕ) {x : V}
    (hx : x ∈ krylov B v T) :
    ∃ c : ℕ → ℝ, x=weightedPrefix c (fun i => powers B v (i+1)) T := by
  apply Submodule.span_induction (p:=fun y _ => ∃ c : ℕ → ℝ,
    y=weightedPrefix c (fun i => powers B v (i+1)) T) _ _ _ _ hx
  · rintro _ ⟨j,hj,ht,rfl⟩
    refine ⟨fun k => if k=j-1 then 1 else 0,?_⟩
    have hmem : j-1 ∈ Finset.range T := Finset.mem_range.mpr (by omega)
    simp [weightedPrefix, ite_smul, hmem, orbit_powers, show j-1+1=j by omega]
  · exact ⟨fun _ => 0, by simp [weightedPrefix]⟩
  · rintro a b _ _ ⟨u,rfl⟩ ⟨w,rfl⟩
    exact ⟨fun j => u j+w j, by simp [weightedPrefix,add_smul,Finset.sum_add_distrib]⟩
  · rintro k a _ ⟨u,rfl⟩
    exact ⟨fun j => k*u j, by simp [weightedPrefix,Finset.smul_sum,smul_smul]⟩

theorem fixed_lower_to_transcripts (B : V →ₗ[ℝ] V) (v : V) (T : ℕ) (h : ℝ)
    (hp : ∀ c : ℕ → ℝ, h ≤ ‖v + weightedPrefix c (fun i => powers B v (i+1)) T‖^2)
    (q d : ℕ → V) (hq : ∀ i<T, q i ∈ replies d i)
    (hd : ∀ i<T, d i=B (v+q i)) (out : V) (hout : out ∈ replies d T) :
    h ≤ ‖v+out‖^2 := by
  obtain ⟨c,eq⟩ := coefficients_of_krylov _ _ _ (adaptive_replies_le_krylov B v q d T hq hd hout)
  exact eq ▸ hp c

end ICML.Cert
