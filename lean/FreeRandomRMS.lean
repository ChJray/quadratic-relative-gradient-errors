import FreeRandomPolicy
import DynamicZeroGames

open scoped InnerProductSpace ENNReal
open MeasureTheory
namespace FiniteHorizon.Dynamic
noncomputable section

/-- Unrestricted randomized algorithms against the same conditional squared
relative-error budgets as the span game. Any coupling of seed and reports
preserving the seed marginal is allowed. -/
def randomFreeConditional (T : ℕ) (μ L δ : ℝ) : Set ℝ :=
  {r | ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V], ∃ (S : Type) (_ : MeasurableSpace S) (ν : Measure S)
    (_ : IsProbabilityMeasure ν) (p : MeasurableFreePolicy S V T),
      ∀ (Ω : Type) [mΩ : MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
        (seed : Ω → S), MeasurePreserving seed ρ ν →
        ∀ (hist : ℕ → {m : MeasurableSpace Ω // m≤mΩ}) (A : Module.End ℝ V) (v : V) (d : Ω → ℕ → V),
        A.IsSymmetric → (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) →
        (∀ j < T, AEStronglyMeasurable (fun ω => d ω j) ρ) →
        (∀ j < T, ∀ E : Set Ω, MeasurableSet[(hist j).val] E →
          let grad := fun ω => A (v + (p.rule (seed ω)).ask j (fun i => d ω i.val))
          (∫⁻ ω in E, ENNReal.ofReal (‖d ω j-grad ω‖^2) ∂ρ) ≤
            ∫⁻ ω in E, ENNReal.ofReal (δ^2*‖grad ω‖^2) ∂ρ) →
        Integrable (fun ω => ‖v + (p.rule (seed ω)).finish (fun i => d ω i.val)‖^2) ρ ∧
        ∫ ω, ‖v + (p.rule (seed ω)).finish (fun i => d ω i.val)‖^2 ∂ρ ≤ r*‖v‖^2}

variable {T : ℕ} {μ L δ η : ℝ}

theorem randomFreeConditional_subset_fixed (hd : 0≤δ) :
    randomFreeConditional T μ L δ ⊆ randomFreeFixed T μ L δ := by
  intro r hr V _ _ _ _ _
  obtain ⟨S,m,ν,hν,p,hp⟩ := hr V
  letI := m
  letI := hν
  refine ⟨S,m,ν,hν,p,?_⟩
  intro I
  let d := fun s => freeAnswers (p.rule s) I.report
  let hist := fun _ : ℕ => (⟨m,le_rfl⟩ : {m' : MeasurableSpace S // m'≤m})
  have hf : Measurable (fun z : Unit×V => I.report z.2) :=
    ((I.A+I.E.comp I.A).continuous_of_finiteDimensional.measurable).comp
      (measurable_const.add measurable_snd)
  apply hp S ν id (MeasurePreserving.id ν) hist I.A I.v d I.symmetric I.curvature
  · intro j _
    exact ((freeAnswers_joint p (fun _ : Unit => I.report) hf j).comp
      (measurable_const (a:=()).prodMk measurable_id)).aestronglyMeasurable
  · intro j _ E _
    apply lintegral_mono
    intro s
    apply ENNReal.ofReal_le_ofReal
    let g := I.A (I.v + (p.rule s).ask j (fun i => d s i.val))
    have eqn : d s j = g + I.E g := by
      change freeAnswers (p.rule s) I.report j=_
      rw [freeAnswers]
      rfl
    change ‖d s j-g‖^2 ≤ δ^2*‖g‖^2
    rw [eqn,add_sub_cancel_left]
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).2 (I.budget g)

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem continuous_prefix_data {X : Type} [TopologicalSpace X]
    (w : ℕ → ℝ) (d : X → ℕ → V) (h : ∀ i,Continuous (fun x => d x i)) (n : ℕ) :
    Continuous (fun x => weightedPrefix w (d x) n) :=
  continuous_finset_sum _ (fun i _ => continuous_const.smul (h i))

private theorem continuous_replay_data {X : Type} [TopologicalSpace X]
    (c : ℕ→ℕ→ℝ) (d : X→ℕ→V) (hd : ∀ i,Continuous (fun x => d x i)) (j i : ℕ) :
    Continuous (fun x => replay c (d x) j i) := by
  induction j generalizing i with
  | zero => exact continuous_const
  | succ j ih =>
    change Continuous (fun x => Function.update (replay c (d x) j) j
      ((c j j)⁻¹ • (c j 0 • d x j-weightedPrefix (c j) (replay c (d x) j) j)) i)
    by_cases h : i=j
    · subst i
      simp only [Function.update_self]
      exact continuous_const.smul ((continuous_const.smul (hd j)).sub
        (continuous_prefix_data _ _ ih _))
    · simp only [Function.update_of_ne h]
      exact ih i

/-- Finite-history arithmetic of the SDP upper algorithm is continuous,
including the zero-diagonal convention for real reciprocals. -/
def measurableReplay [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (T : ℕ)
    (c : ℕ→ℕ→ℝ) (q : ℕ→ℝ) : MeasurableFreePolicy Unit V T where
  rule _ := ⟨(replayRule T c q).ask,(replayRule T c q).finish⟩
  ask_meas j := by
    let d := fun (x : Unit × (Fin j→V)) (i : ℕ) => if h : i<j then x.2 ⟨i,h⟩ else 0
    have hd (i : ℕ) : Continuous (fun x => d x i) := by
      by_cases h : i<j
      · simpa [d,h] using (continuous_apply (⟨i,h⟩ : Fin j)).comp
          (continuous_snd : Continuous (Prod.snd : Unit × (Fin j→V) → _))
      · simp [d,h,continuous_const]
    change Measurable (fun x => (0:V)+(c j 0)⁻¹ • weightedPrefix (fun i=>c j (i+1)) (replay c (d x) j) j)
    exact (continuous_const.add (continuous_const.smul
      (continuous_prefix_data _ _ (continuous_replay_data c d hd j) _))).measurable
  finish_meas := by
    let d := fun (x : Unit × (Fin T→V)) (i : ℕ) => if h : i<T then x.2 ⟨i,h⟩ else 0
    have hd (i : ℕ) : Continuous (fun x => d x i) := by
      by_cases h : i<T
      · simpa [d,h] using (continuous_apply (⟨i,h⟩ : Fin T)).comp
          (continuous_snd : Continuous (Prod.snd : Unit × (Fin T→V) → _))
      · simp [d,h,continuous_const]
    change Measurable (fun x => (0:V)+weightedPrefix q (replay c (d x) T) T)
    exact (continuous_const.add
      (continuous_prefix_data _ _ (continuous_replay_data c d hd T) _)).measurable

theorem randomFreeConditional_upper (hm : 0<μ) (hl : μ<L) (hd : 0≤δ)
    (hv : sSup (primalValues T μ L δ)<η) : η ∈ randomFreeConditional T μ L δ := by
  obtain ⟨d,hd',hdd,hv'⟩ : ∃ d : ℝ, 0<d ∧ δ≤d ∧ sSup (primalValues T μ L d)<η := by
    rcases hd.eq_or_lt with hz|hz
    · subst δ
      obtain ⟨d,h,_,v⟩ := positive_radius_below_target hm hl hv
      exact ⟨d,h,h.le,v⟩
    · exact ⟨δ,hz,le_rfl,hv⟩
  obtain ⟨c,q,hn,hcert⟩ := uniform_certificates_above_primal.{0} hm hl hd' hv'
  intro V _ _ _ _ _
  refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,measurableReplay T c q,?_⟩
  intro Ω _ ρ _ historySeed _ history A v replies hs hb hme hbud
  let o : Ω → Reporter V := fun ω j _ _ => replies ω j
  have budget : ConditionalReportBudget ρ history c A 0 (-v) o T d := by
    intro j hj E hE
    have H := hbud j hj E hE
    dsimp only at H
    apply le_trans (by simpa only [observed,gradientAt,sub_neg_eq_add,add_comm,measurableReplay,replayRule,replay_extend] using H)
    apply lintegral_mono
    intro ω
    apply ENNReal.ofReal_le_ofReal
    simp only [gradientAt,sub_neg_eq_add,add_comm]
    exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ hd hd'.le).mpr hdd) (sq_nonneg _)
  obtain ⟨_,hi,hu⟩ := rms_from_nonnegative_budget ρ history A T d η c q hn (hcert V A hs hb)
    0 (-v) o hme budget
  simpa only [measurableReplay,replayRule,replay_extend,sub_neg_eq_add,zero_add,add_zero,add_comm] using And.intro hi hu

end
end FiniteHorizon.Dynamic
