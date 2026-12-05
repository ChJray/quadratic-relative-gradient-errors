import DynamicResistGame
import PlateauSeeded

/-! Manuscript-facing entry points for the finite-horizon results. The objective
in the SDP and in every game below is squared relative Euclidean distance. -/
noncomputable section
namespace ICML.Paper
open FiniteHorizon.Dynamic ICML.PlateauSharp

/-- At each budget the attained SDP value equals the two unrestricted
deterministic values, the two deterministic span values, and the two
conditional-moment span values (including private random algorithm coins). -/
theorem finite_horizon (T : ℕ) {μ L δ : ℝ} (hm : 0<μ) (hl : μ<L) (hd : 0≤δ) (hu : δ≤1) :
    ∃ h : ℝ, IsGreatest (primalValues T μ L δ) h ∧
      sInf (freeFixedGuarantees T μ L δ)=h ∧ sInf (freeChangingGuarantees T μ L δ)=h ∧
      sInf (fixedGuarantees T μ L δ)=h ∧ sInf (changingGuarantees T μ L δ)=h ∧
      sInf (conditionalSpanGuarantees T μ L δ)=h ∧ sInf (seededSpanGuarantees T μ L δ)=h := by
  obtain ⟨h,mx,f,c⟩ := deterministic_unrestricted_minimax T hm hl hd hu
  obtain ⟨v,mv,fs,cs,rs,ss⟩ := finite_budget_span_theorem T hm hl hd hu
  obtain rfl := mv.unique mx
  exact ⟨_,mx,f,c,fs,cs,rs,ss⟩

/-- Even an unrestricted deterministic algorithm cannot guarantee strict
improvement in the power-law plateau (dimension supremum at each horizon). -/
theorem unrestricted_plateau {δ : ℝ} (hd : 0<δ) (hu : δ<1) :
    ∃ c κ₀ : ℝ, 0<c ∧ 0<κ₀ ∧ ∀ κ : ℝ, κ₀<κ → ∀ T : ℕ,
      (T:ℝ)≤c*κ^(exponent δ) →
      sInf (freeFixedGuarantees T (1/κ) 1 δ)=1 ∧
      sInf (freeChangingGuarantees T (1/κ) 1 δ)=1 := by
  obtain ⟨c,κ₀,hc,hk,plateau⟩ := ICML.PlateauGames.sharp_game_values δ hd hu
  refine ⟨c,max 1 κ₀,hc,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro κ hκ T hT
  have above : 1<κ := (le_max_left ..).trans_lt hκ
  have H := plateau κ T ((le_max_right ..).trans_lt hκ) hT
  obtain ⟨v,mv,f,g,s,_⟩ := finite_horizon T (one_div_pos.mpr (zero_lt_one.trans above))
    ((div_lt_one (zero_lt_one.trans above)).mpr above) hd.le hu.le
  have eq : v=1 := s.symm.trans (H.1.isGLB.csInf_eq ⟨1,H.1.1⟩)
  exact ⟨f.trans eq,g.trans eq⟩
end ICML.Paper
