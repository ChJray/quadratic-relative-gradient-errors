import PlateauGames
import PlateauNormalRate
import DynamicSeeded

/-! The attained randomized-span plateau under conditional RMS errors,
and the accuracy-dependent dimension-free oracle lower bound. -/
noncomputable section
namespace ICML.PlateauSeeded
open MeasureTheory Real ICML.PlateauSharp ICML.FirstImprovement FiniteHorizon.Dynamic

private theorem anchor_conditional (T : ℕ) (m δ : ℝ) :
    (1:ℝ)∈conditionalSpanGuarantees T m 1 δ := by
  intro V _ _ _
  let rule : Rule V T := ⟨fun _ _ => 0,fun _ => 0,
    fun j d => (ICML.Plateau.replies d j).zero_mem,fun d => (ICML.Plateau.replies d T).zero_mem⟩
  refine ⟨rule,?_⟩
  intro Ω _ ρ _ hist A v d hA curv meas err
  simpa only [rule,add_zero,one_mul,integral_const,measureReal_univ_eq_one,one_smul] using
    And.intro (integrable_const (μ:=ρ) (‖v‖^2)) (le_rfl (a:=‖v‖^2))

/-- The conditional RMS plateau includes randomized adaptive span policies.
The anchor attains 1, including on arbitrary probability spaces. -/
theorem sharp_game_values (δ : ℝ) (hd : 0<δ) (hd1 : δ<1) :
    ∃ c κ₀ : ℝ, 0<c ∧ 0<κ₀ ∧ ∀ (κ : ℝ) (T : ℕ), κ₀<κ →
      (T:ℝ)≤c*κ^(exponent δ) →
      IsLeast (fixedGuarantees T (1/κ) 1 δ) 1 ∧
      IsLeast (changingGuarantees T (1/κ) 1 δ) 1 ∧
      IsLeast (conditionalSpanGuarantees T (1/κ) 1 δ) 1 ∧
      IsLeast (seededSpanGuarantees T (1/κ) 1 δ) 1 ∧ sSup (primalValues T (1/κ) 1 δ)=1 := by
  obtain ⟨c,κ₀,hc,hκ₀,old⟩ := ICML.PlateauGames.sharp_game_values δ hd hd1
  refine ⟨c,max 1 κ₀,hc,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro κ T hk ht
  have hκ1 : 1<κ := (le_max_left ..).trans_lt hk
  have hκ := zero_lt_one.trans hκ1
  have hm := one_div_pos.mpr hκ
  have hg := (div_lt_one hκ).mpr hκ1
  obtain ⟨hf,hc,hp⟩ := old κ T ((le_max_right ..).trans_lt hk) ht
  have anchor := anchor_conditional T (1/κ) δ
  have cr := (conditional_deterministic_span_minimax T hm hg hd).1.1
  have sr := (conditional_randomized_span_minimax T hm hg hd).1.1
  rw [hp] at cr sr
  exact ⟨hf,hc,⟨anchor,cr⟩,⟨conditional_subset_seeded _ _ _ _ anchor,sr⟩,hp⟩

/-- Here ε is a distance ratio, not a squared-error tolerance. -/
private theorem invert_rate {C κ p ε V : ℝ} (T : ℕ) (hC : 0<C) (hκ : 0<κ)
    (lower : (exp (C*T*κ^(-p)))⁻¹^2 ≤ V) (target : sqrt V ≤ ε) :
    κ^p*log (1/ε)/C ≤ T := by
  have lo := Real.sqrt_le_sqrt lower
  rw [Real.sqrt_sq (inv_pos.mpr (exp_pos _)).le,←Real.exp_neg] at lo
  have h := (Real.log_le_log (Real.exp_pos _) (lo.trans target))
  rw [Real.log_exp] at h
  have h₁ : log (1/ε) ≤ C*T/κ^p := by
    rw [one_div,Real.log_inv]
    rw [Real.rpow_neg hκ.le,←div_eq_mul_inv] at h
    linarith
  have h₂ := (le_div_iff₀ (Real.rpow_pos_of_pos hκ p)).mp h₁
  apply (div_le_iff₀ hC).mpr
  linarith only [h₂, mul_comm (log (1/ε)) (κ^p), mul_comm C (T:ℝ)]

/-- The minimax distance at accuracy ε needs at least
κ^p log(1/ε)/C calls. All four game guarantees obey the same bound. -/
theorem accuracy_lower_bound {δ : ℝ} (hd : 0<δ) (hd1 : δ<1) :
    ∃ C κ₀ : ℝ, 0<C ∧ 0<κ₀ ∧ ∀ (κ : ℝ) (T : ℕ) (ε : ℝ), κ₀<κ → 0<ε → ε<1 →
      (sqrt (sSup (primalValues T (1/κ) 1 δ)) ≤ ε ∨
        ε^2∈fixedGuarantees T (1/κ) 1 δ ∨ ε^2∈changingGuarantees T (1/κ) 1 δ ∨
        ε^2∈conditionalSpanGuarantees T (1/κ) 1 δ ∨ ε^2∈seededSpanGuarantees T (1/κ) 1 δ) →
      κ^(exponent δ)*log (1/ε)/C≤T := by
  obtain ⟨C,κ₀,hC,hκ₀,hard⟩ := ICML.PlateauNormalRate.normal_corner_rate hd hd1
  refine ⟨C,max 1 κ₀,hC,zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro κ T ε hk he _ target
  have hκ1 : 1<κ := (le_max_left ..).trans_lt hk
  have hκ := zero_lt_one.trans hκ1
  have hm := one_div_pos.mpr hκ
  have hg := (div_lt_one hκ).mpr hκ1
  obtain ⟨_,_,_,hl⟩ := hard κ T ((le_max_right ..).trans_lt hk)
  apply invert_rate T hC hκ hl
  rcases target with hit|hf|hc|hcond|hseed
  · exact hit
  all_goals
    apply (Real.sqrt_le_sqrt _).trans_eq (Real.sqrt_sq he.le)
  · exact (deterministic_span_minimax T hm hg hd).1.1 hf
  · exact (deterministic_span_minimax T hm hg hd).2.1 hc
  · exact (conditional_deterministic_span_minimax T hm hg hd).1.1 hcond
  · exact (conditional_randomized_span_minimax T hm hg hd).1.1 hseed

end ICML.PlateauSeeded
