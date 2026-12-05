import FreeRandomFourteen

open scoped InnerProductSpace
open MeasureTheory FiniteHorizon.Dynamic
noncomputable section
namespace QuadraticRate.ExteriorChart

/-- For each budget the very same deterministic coefficients work in every
dimension for all pointwise reporters and for every conditional RMS process. -/
theorem physical_fourteen_uniform_controller {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L)
    (hd : 0<δ) (hu : δ<1) (T : ℕ) :
    let η := (14*(greenRate hm hg hd)^T)^2
    ∃ (c : ℕ→ℕ→ℝ) (q : ℕ→ℝ), (∀ j<T, c j 0≠0 ∧ c j j≠0) ∧
      ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        (A : Module.End ℝ V), A.IsSymmetric →
        (∀ x, μ*‖x‖^2≤⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ≤L*‖x‖^2) → ∀ s z : V,
        (∀ o : Reporter V, (∀ j<T, let x := run c s o j; let u := query c s j x
          ‖o j x u-A (u-z)‖^2≤δ^2*‖A (u-z)‖^2) →
          ‖output q s (run c s o T) T-z‖^2 ≤ η*‖s-z‖^2) ∧
        ∀ (Ω : Type*) [mΩ : MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
          (hist : ℕ→{m : MeasurableSpace Ω // m≤mΩ}) (o : Ω→Reporter V),
          (∀ j<T, AEStronglyMeasurable (observed c s o j) ρ) →
          ConditionalReportBudget ρ hist c A s z o T δ →
          Integrable (fun ω => ‖output q s (run c s (o ω) T) T-z‖^2) ρ ∧
            ∫ ω, ‖output q s (run c s (o ω) T) T-z‖^2 ∂ρ ≤ η*‖s-z‖^2 := by
  intro η
  obtain ⟨c,q,hn,cert⟩ := uniform_certificates_above_primal hm hg hd (physical_fourteen_strict hm hg hd hu T)
  refine ⟨c,q,hn,?_⟩
  intro V _ _ _ A hs hb s z
  refine ⟨fun o h => dynamic_sound A δ η c q T s z o hn (cert V A hs hb) h,?_⟩
  intro Ω _ ρ _ hist o hme hbud
  exact (rms_from_nonnegative_budget ρ hist A T δ η c q hn (cert V A hs hb) s z o hme hbud).2

end QuadraticRate.ExteriorChart
