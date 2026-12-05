import FreeRandomPointwise
import SDPBridgeUpper

open scoped InnerProductSpace ENNReal
open MeasureTheory Filter Set
namespace FiniteHorizon.Dynamic
noncomputable section

/-- Uniform probability of success against arbitrary coupled, pointwise legal replies. -/
def randomPointwiseSuccess (T : ℕ) (μ L δ target prob : ℝ) : Prop :=
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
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
        prob ≤ ρ.real {ω | ‖v + (p.rule (seed ω)).finish (fun i => d ω i.val)‖^2 ≤ target*‖v‖^2}

variable {T : ℕ} {μ L δ target prob : ℝ}

/-- A predetermined polynomial replay policy succeeds for almost every legal
transcript, simultaneously covering adversarial replies and private coins. -/
theorem pointwise_success_above_primal (hm : 0<μ) (hg : μ<L) (hd : 0≤δ) (hu : prob≤1)
    (hi : sSup (primalValues T μ L δ)<target) : randomPointwiseSuccess T μ L δ target prob := by
  obtain ⟨b,bpos,db,hb⟩ : ∃ b : ℝ, 0<b ∧ δ≤b ∧ sSup (primalValues T μ L b)<target := by
    rcases hd.eq_or_lt with hz|hz
    · subst δ
      obtain ⟨b,bp,_,bs⟩ := positive_radius_below_target hm hg hi
      exact ⟨b,bp,bp.le,bs⟩
    · exact ⟨δ,hz,le_rfl,hi⟩
  obtain ⟨c,q,_,method⟩ := SDPBridge.method_above_primal.{0} hm hg bpos hb
  intro V _ _ _ _ _
  refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,measurableReplay T c q,?_⟩
  intro Ω _ ρ _ seed _ A v d hs hc _ budget
  have simultaneous := (ae_all_iff.mpr (fun j : Fin T => budget j.val j.isLt))
  have success : ∀ᵐ ω ∂ρ, ‖v + ((measurableReplay T c q).rule (seed ω)).finish
      (fun i => d ω i.val)‖^2 ≤ target*‖v‖^2 := by
    filter_upwards [simultaneous] with ω hw
    have h := method V A hs hc (0:V) (-v) (fun i _ _ => d ω i) (by
      intro j hj
      have z := hw ⟨j,hj⟩
      dsimp only at z
      simp only [measurableReplay,replayRule,replay_extend,sub_neg_eq_add,add_comm] at z ⊢
      exact z.trans (mul_le_mul_of_nonneg_right ((sq_le_sq₀ hd bpos.le).mpr db) (sq_nonneg _)))
    simpa only [measurableReplay,replayRule,replay_extend,sub_neg_eq_add,zero_add,add_zero,add_comm] using h
  have eqn : {ω | ‖v + ((measurableReplay T c q).rule (seed ω)).finish
      (fun i => d ω i.val)‖^2 ≤ target*‖v‖^2} =ᵐ[ρ] (univ : Set Ω) := by
    filter_upwards [success] with ω hw
    exact propext ⟨fun _ => trivial,fun _ => hw⟩
  rw [measureReal_congr eqn,measureReal_univ_eq_one]
  exact hu

end
end FiniteHorizon.Dynamic
