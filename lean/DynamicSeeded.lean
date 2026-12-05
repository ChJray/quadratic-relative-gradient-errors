import DynamicRMSGames

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory ICML.FirstImprovement

namespace FiniteHorizon.Dynamic
noncomputable section

/-- Policies may draw a seed from a probability space of their choice. A joint
experiment can extend that seed by arbitrary oracle randomness, preserving its
law. The fixed-response measurability condition guarantees that every fixed
oracle may actually be tested on the policy's original seed space. -/
def seededSpanGuarantees (T : ℕ) (μ L δ : ℝ) : Set ℝ :=
  {r | ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    ∃ (S : Type) (_ : MeasurableSpace S) (ν : Measure S) (_ : IsProbabilityMeasure ν)
      (rules : S → Rule V T),
      (∀ (B : V →ₗ[ℝ] V) (v : V) (j : ℕ), j<T →
        AEStronglyMeasurable (fun s => answerTape (rules s) B v j) ν) ∧
      ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
        (seed : Ω → S), MeasurePreserving seed ρ ν →
        ∀ (hist : ℕ → {m : MeasurableSpace Ω // m≤mΩ}) (A : V →ₗ[ℝ] V) (v : V) (d : Ω → ℕ → V),
        A.IsSymmetric → (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) →
        (∀ j < T, AEStronglyMeasurable (fun ω => d ω j) ρ) →
        (∀ j < T, ∀ E : Set Ω, MeasurableSet[(hist j).val] E →
          let grad := fun ω => A (v + (rules (seed ω)).ask j (fun i => d ω i.val))
          (∫⁻ ω in E, ENNReal.ofReal (‖d ω j - grad ω‖^2) ∂ρ) ≤
            ∫⁻ ω in E, ENNReal.ofReal (δ^2 * ‖grad ω‖^2) ∂ρ) →
        Integrable (fun ω => ‖v + (rules (seed ω)).finish (fun i => d ω i.val)‖^2) ρ ∧
        ∫ ω, ‖v + (rules (seed ω)).finish (fun i => d ω i.val)‖^2 ∂ρ ≤ r*‖v‖^2}

theorem conditional_subset_seeded (T : ℕ) (μ L δ : ℝ) :
    conditionalSpanGuarantees T μ L δ ⊆ seededSpanGuarantees T μ L δ := by
  intro r hr V _ _ _
  obtain ⟨a,ha⟩ := hr V
  letI : MeasurableSpace Unit := ⊤
  let ν := Measure.dirac ()
  haveI : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
  exact ⟨Unit,⊤,ν,inferInstance,fun _ => a,fun _ _ _ _ => aestronglyMeasurable_const,
    fun Ω _ ρ _ _ _ => ha Ω ρ⟩

/-- A single physical fixed oracle lower-bounds the bias-allowed stochastic
game against randomized, adaptively chosen span methods. It is selected
before the seed and works on every seed individually. -/
theorem seeded_lower_of_primal {T : ℕ} {μ L δ h r : ℝ} (hgap : μ<L) (hδ : 0≤δ)
    (hp : h ∈ primalValues T μ L δ) (hr : r ∈ seededSpanGuarantees T μ L δ) : h ≤ r := by
  obtain ⟨A,E,v,hs,hb,he,hn,hpoly⟩ := standard_hard_instance μ L δ h hgap hδ hp
  obtain ⟨S,m,ν,hν,rules,hm,hmethod⟩ := hr (HardSpace T)
  letI := m
  letI := hν
  let B := A+E.comp A
  let d := fun s => answerTape (rules s) B v
  let x := fun s (j : ℕ) => (rules s).ask j (fun i => d s i.val)
  have ans (s : S) (j : ℕ) : d s j = B (v+x s j) := by
    change answerTape (rules s) B v j = _
    rw [answerTape]
  have hi := fun j hj => hm B v j hj
  let hist := fun _ : ℕ => (⟨m,le_rfl⟩ : {m' : MeasurableSpace S // m'≤m})
  obtain ⟨hint,hu⟩ := hmethod S ν id (MeasurePreserving.id ν) hist A v d hs hb hi (by
    intro j hj event hme
    apply lintegral_mono
    intro s
    apply ENNReal.ofReal_le_ofReal
    change ‖d s j-A (v+x s j)‖^2 ≤ δ^2 * ‖A (v+x s j)‖^2
    rw [ans,show B (v+x s j)=A (v+x s j)+E (A (v+x s j)) by rfl,add_sub_cancel_left]
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).2 (he (A (v+x s j))))
  have hlo : (∫ _ : S, h ∂ν) ≤ ∫ s, ‖v+(rules s).finish (fun i => d s i.val)‖^2 ∂ν := by
    apply integral_mono (integrable_const h) hint
    intro s
    exact ICML.Cert.fixed_lower_to_transcripts B v T h hpoly (x s) (d s)
      (fun j _ => (rules s).ask_mem j (d s)) (fun j _ => ans s j) _ ((rules s).finish_mem (d s))
  simpa only [integral_const,measureReal_univ_eq_one,one_smul,hn,mul_one] using hlo.trans hu

theorem conditional_randomized_span_minimax (T : ℕ) {μ L δ : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0<δ) :
    IsGLB (seededSpanGuarantees T μ L δ) (sSup (primalValues T μ L δ)) ∧
      sInf (seededSpanGuarantees T μ L δ) = sSup (primalValues T μ L δ) := by
  let w := sSup (primalValues T μ L δ)
  have hne : (primalValues T μ L δ).Nonempty := by
    obtain ⟨p,hp,hD,hR⟩ := SDPBridge.strictPoint T (ε := 1) hm hL hd
    obtain ⟨G,K,H,h,hf,_⟩ := mixture_lifts_to_primal μ L δ 1 p hp hD.posSemidef hR.posSemidef
    exact ⟨h,G,K,H,hf⟩
  have ho (ε : ℝ) (he : 0<ε) : w+ε ∈ seededSpanGuarantees T μ L δ :=
    conditional_subset_seeded _ _ _ _
      (conditional_span_above_primal hm hL hd (lt_add_of_pos_right _ he))
  have hh : IsGLB (seededSpanGuarantees T μ L δ) w :=
    minimax_limit (fun _ hr => csSup_le hne (fun _ hp => seeded_lower_of_primal hL hd.le hp hr))
      (fun ε he => ⟨w+ε,ho ε he,le_rfl⟩)
  exact ⟨hh,hh.csInf_eq ⟨w+1,ho 1 zero_lt_one⟩⟩

end
end FiniteHorizon.Dynamic
