import DynamicGames
import DynamicRMSOptimal
import SDPBridgeUpper

open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory ICML.FirstImprovement

namespace FiniteHorizon.Dynamic
noncomputable section

/-- Deterministic adaptive span policies evaluated on arbitrary conditionally
admissible stochastic report processes, with squared RMS loss. -/
def conditionalSpanGuarantees (T : ℕ) (μ L δ : ℝ) : Set ℝ :=
  {r | ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V],
    ∃ a : Rule V T,
      ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
        (hist : ℕ → {m : MeasurableSpace Ω // m≤mΩ}) (A : V →ₗ[ℝ] V) (v : V) (d : Ω → ℕ → V),
        A.IsSymmetric → (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) →
        (∀ j < T, AEStronglyMeasurable (fun ω => d ω j) ρ) →
        (∀ j < T, ∀ E : Set Ω, MeasurableSet[(hist j).val] E →
          let grad := fun ω => A (v + a.ask j (fun i => d ω i.val))
          (∫⁻ ω in E, ENNReal.ofReal (‖d ω j - grad ω‖^2) ∂ρ) ≤
            ∫⁻ ω in E, ENNReal.ofReal (δ^2 * ‖grad ω‖^2) ∂ρ) →
        Integrable (fun ω => ‖v + a.finish (fun i => d ω i.val)‖^2) ρ ∧
        ∫ ω, ‖v + a.finish (fun i => d ω i.val)‖^2 ∂ρ ≤ r*‖v‖^2}

theorem conditional_span_above_primal {T : ℕ} {μ L δ η : ℝ}
    (hm : 0<μ) (hL : μ<L) (hd : 0<δ) (hη : sSup (primalValues T μ L δ)<η) :
    η ∈ conditionalSpanGuarantees T μ L δ := by
  obtain ⟨c,q,hn,hcert⟩ := uniform_certificates_above_primal.{0} hm hL hd hη
  intro V _ _ _
  refine ⟨replayRule T c q,?_⟩
  intro Ω _ ρ _ history A v d hs hb hme hbud
  let o : Ω → Reporter V := fun ω j _ _ => d ω j
  have budget : ConditionalReportBudget ρ history c A 0 (-v) o T δ := by
    intro j hj E hE
    simpa only [observed,gradientAt,sub_neg_eq_add,add_comm,replayRule,replay_extend]
      using hbud j hj E hE
  obtain ⟨_,hi,hu⟩ := rms_from_nonnegative_budget ρ history A T δ η c q hn (hcert V A hs hb)
    0 (-v) o hme budget
  simpa only [replayRule,replay_extend,sub_neg_eq_add,zero_add,add_zero,add_comm] using And.intro hi hu

/-- A deterministic transcript is a legal probability-one experiment. This is
the lower-bound direction for policies required to handle stochastic reports. -/
theorem conditional_span_subset_changing {T : ℕ} (μ L δ : ℝ) :
    conditionalSpanGuarantees T μ L δ ⊆ changingGuarantees T μ L δ := by
  intro r hr V _ _ _
  obtain ⟨a,h⟩ := hr V
  refine ⟨a,?_⟩
  intro A v d hs hb ho
  letI : MeasurableSpace Unit := ⊤
  let ρ := Measure.dirac ()
  haveI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  let hist := fun _ : ℕ => (⟨⊤,le_rfl⟩ : {m : MeasurableSpace Unit // m≤⊤})
  have ht := (h Unit ρ hist A v (fun _ => d) hs hb
    (fun _ _ => aestronglyMeasurable_const) (by
      intro j hj E hE
      exact lintegral_mono (fun _ => ENNReal.ofReal_le_ofReal (ho j hj)))).2
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using ht

theorem conditional_deterministic_span_minimax (T : ℕ) {μ L δ : ℝ}
    (hm : 0<μ) (hL : μ<L) (hd : 0<δ) :
    IsGLB (conditionalSpanGuarantees T μ L δ) (sSup (primalValues T μ L δ)) ∧
      sInf (conditionalSpanGuarantees T μ L δ) = sSup (primalValues T μ L δ) := by
  let v := sSup (primalValues T μ L δ)
  have hpos (ε : ℝ) (hε : 0<ε) : v+ε ∈ conditionalSpanGuarantees T μ L δ :=
    conditional_span_above_primal hm hL hd (lt_add_of_pos_right v hε)
  have lower := (deterministic_span_minimax T hm hL hd).2.1
  have hh : IsGLB (conditionalSpanGuarantees T μ L δ) v :=
    minimax_limit (fun r hr => lower (conditional_span_subset_changing μ L δ hr))
      (fun ε hε => ⟨v+ε,hpos ε hε,le_rfl⟩)
  exact ⟨hh, hh.csInf_eq ⟨v+1,hpos 1 zero_lt_one⟩⟩

end
end FiniteHorizon.Dynamic
