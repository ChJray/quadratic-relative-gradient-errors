import FreeRandomRMS
open scoped InnerProductSpace ENNReal
open MeasureTheory
namespace FiniteHorizon.Dynamic
noncomputable section
/-- Algorithms may use arbitrary Borel queries and private coins, and the
adversary may change its reply on every call under the pointwise bound. -/
def randomFreeChanging (T : ℕ) (μ L δ : ℝ) : Set ℝ :=
  {r | ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V], ∃ (S : Type) (_ : MeasurableSpace S) (ν : Measure S)
    (_ : IsProbabilityMeasure ν) (p : MeasurableFreePolicy S V T),
      ∀ (Ω : Type) [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
        (seed : Ω → S), MeasurePreserving seed ρ ν →
        ∀ (A : Module.End ℝ V) (v : V) (d : Ω → ℕ → V),
        A.IsSymmetric → (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) →
        (∀ j < T, AEStronglyMeasurable (fun ω => d ω j) ρ) →
        (∀ j < T, ∀ᵐ ω ∂ρ,
          let grad := A (v + (p.rule (seed ω)).ask j (fun i => d ω i.val))
          ‖d ω j-grad‖^2 ≤ δ^2*‖grad‖^2) →
        Integrable (fun ω => ‖v + (p.rule (seed ω)).finish (fun i => d ω i.val)‖^2) ρ ∧
        ∫ ω, ‖v + (p.rule (seed ω)).finish (fun i => d ω i.val)‖^2 ∂ρ ≤ r*‖v‖^2}

variable {T : ℕ} {μ L δ η : ℝ}

theorem randomFreeConditional_subset_changing : randomFreeConditional T μ L δ ⊆
    randomFreeChanging T μ L δ := by
  intro r hr V _ _ _ _ _
  obtain ⟨S,m,ν,hν,p,hp⟩ := hr V
  letI := m
  letI := hν
  refine ⟨S,m,ν,hν,p,?_⟩
  intro Ω mΩ ρ _ seed hseed A v d hA hc hme hb
  let hist := fun _ : ℕ => (⟨mΩ,le_rfl⟩ : {m' : MeasurableSpace Ω // m'≤mΩ})
  apply hp Ω ρ seed hseed hist A v d hA hc hme
  intro j hj E _
  apply lintegral_mono_ae
  exact ae_restrict_of_ae ((hb j hj).mono (fun x hx => ENNReal.ofReal_le_ofReal hx))

theorem randomFreeChanging_subset_fixed (hd : 0≤δ) :
    randomFreeChanging T μ L δ ⊆ randomFreeFixed T μ L δ := by
  intro r hr V _ _ _ _ _
  obtain ⟨S,m,ν,hν,p,hp⟩ := hr V
  letI := m
  letI := hν
  refine ⟨S,m,ν,hν,p,?_⟩
  intro I
  let d := fun s => freeAnswers (p.rule s) I.report
  have hf : Measurable (fun z : Unit×V => I.report z.2) :=
    ((I.A+I.E.comp I.A).continuous_of_finiteDimensional.measurable).comp
      (measurable_const.add measurable_snd)
  apply hp S ν id (MeasurePreserving.id ν) I.A I.v d I.symmetric I.curvature
  · intro j _
    exact ((freeAnswers_joint p (fun _ : Unit => I.report) hf j).comp
      (measurable_const (a:=()).prodMk measurable_id)).aestronglyMeasurable
  · intro j _
    filter_upwards with s
    let g := I.A (I.v + (p.rule s).ask j (fun i => d s i.val))
    have eqn : d s j = g + I.E g := by
      change freeAnswers (p.rule s) I.report j=_
      rw [freeAnswers]
      rfl
    change ‖d s j-g‖^2 ≤ δ^2*‖g‖^2
    rw [eqn,add_sub_cancel_left]
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).2 (I.budget g)

end
end FiniteHorizon.Dynamic
