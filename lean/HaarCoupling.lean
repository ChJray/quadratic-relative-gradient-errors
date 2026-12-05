import HaarStep
import HaarStart

noncomputable section
open MeasureTheory Set
namespace ICML.Haar
open FiniteHorizon.Dynamic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-- Every measurable adaptive finite sequence of arbitrary forward and inverse
queries of the SAME Haar isometry can be coupled with IID ambient unit balls.
Each forward response is in the span of all balls to date and all vectors
previously queried in latent coordinates, including adaptively chosen vectors. -/
theorem dual_coupling (fw : ℕ→Bool) (qu : Questions V) (n : ℕ) (hq : ∀ i, Measurable (qu i))
    (dim : n ≤ Module.finrank ℝ V) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ρ : Measure Ω) (_ : IsProbabilityMeasure ρ)
      (U : Ω→Orth V) (R : Ω→ℕ→V),
      MeasurePreserving U ρ (probabilityHaar (Orth V)) ∧
      MeasurePreserving (fun z i => R z (i : Fin n).val) ρ (Measure.pi (fun _ => unitBallLaw V)) ∧
      ∀ᵐ z ∂ρ, ∀ j<n, fw j=true → dualTrace fw qu (U z) j ∈ dualSpan fw qu (U z) (R z) (j+1) := by
  classical
  have exists_stage (i : ℕ) (hi : i≤Module.finrank ℝ V) : Nonempty (Stage fw qu i) := by
    induction i with
    | zero => exact ⟨startStage fw qu⟩
    | succ i ih =>
      obtain ⟨s⟩ := ih (by omega)
      exact ⟨extendStage s (hq i) (by omega)⟩
  obtain ⟨s⟩ := exists_stage n dim
  let ν := probabilityHaar (fixing s.W)
  let ρ := s.ρ.prod ν
  let U := fun z : s.Ω×fixing s.W => mixedOrientation (s.P z.1) (s.Q z.1) z.2
  let R := fun z : s.Ω×fixing s.W => s.raw z.1
  refine ⟨_,inferInstance,ρ,inferInstance,U,R,s.uniform,s.iid.comp measurePreserving_fst,?_⟩
  have p : MeasurePreserving Prod.fst ρ s.ρ := measurePreserving_fst
  filter_upwards [p.quasiMeasurePreserving.ae s.good] with z hz
  intro j hj hf
  have h := hz.2.2 j hj hf
  rw [hz.1 z.2 j hj,←histSpan_actual]
  rw [histSpan_congr fw qu (a:=dualTrace fw qu (U z)) (b:=s.obs z.1) (x:=R z) (y:=s.raw z.1)
    (fun i hi => hz.1 z.2 i (by omega)) (fun _ _ => rfl)]
  exact h

end ICML.Haar
