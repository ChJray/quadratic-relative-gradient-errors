import PlateauComplete
import DynamicGames

/-! Identification of the sharp fixed-witness plateau with the *same* squared
fixed and changing game values and SDP used for the finite-horizon theorem. -/
noncomputable section
namespace ICML.PlateauGames
open ICML.PlateauReal ICML.PlateauComplete ICML.FirstImprovement FiniteHorizon.Dynamic

theorem both_games_of_witness {I : Type} [Fintype I] {T : ℕ} {m δ : ℝ} (hd : 0 ≤ δ)
    (witness : HasFixedPlateau I m δ T) :
    IsLeast (fixedGuarantees T m 1 δ) 1 ∧ IsLeast (changingGuarantees T m 1 δ) 1 := by
  have stay : (1:ℝ) ∈ changingGuarantees T m 1 δ := by
    intro V _ _ _
    let rule : Rule V T := ⟨fun _ _ => 0,fun _ => 0,
      fun j d => (ICML.Plateau.replies d j).zero_mem,fun d => (ICML.Plateau.replies d T).zero_mem⟩
    exact ⟨rule,fun _ v _ _ _ _ => by simp [rule]⟩
  have incl := changing_subset_fixed T m 1 δ hd
  suffices lower : ∀ r ∈ fixedGuarantees T m 1 δ, 1 ≤ r from
    ⟨⟨incl stay,lower⟩,⟨stay,fun r hr => lower r (incl hr)⟩⟩
  intro r hr
  obtain ⟨A,E,B,v,ρ,unit,sym,curv,factor,_,hρ,budget,_,hard⟩ := witness
  obtain ⟨rule,guarantee⟩ := hr (Space I)
  let d := answerTape rule B v
  let x (j : ℕ) := rule.ask j (fun i => d i.val)
  have answer (j : ℕ) : d j = B (v+x j) := by
    change answerTape rule B v j = _
    rw [answerTape]
  have low := hard x d (fun j _ => rule.ask_mem j d) (fun j _ => answer j) _
    (rule.finish_mem d)
  have err (u : Space I) : ‖E u‖ ≤ δ*‖u‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp
    rw [mul_pow]
    exact (budget u).trans (mul_le_mul_of_nonneg_right hρ.le (sq_nonneg _))
  have up := guarantee A E v d (fun a b => (sym a b).symm)
    (fun u => by simpa only [one_mul] using curv u) err
    (fun j _ => (answer j).trans (factor _))
  rw [unit,one_pow,mul_one] at up
  nlinarith only [low,up,sq_nonneg (‖v+rule.finish (fun i => d i.val)‖-1)]

/-- Up to cδ κ^p, one is the attained least squared guarantee of both games,
and the three-moment primal SDP supremum equals one. -/
theorem sharp_game_values (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) :
    ∃ c κ₀ : ℝ, 0 < c ∧ 0 < κ₀ ∧ ∀ (κ : ℝ) (T : ℕ), κ₀ < κ →
      (T:ℝ) ≤ c*κ^(ICML.PlateauSharp.exponent δ) →
      IsLeast (fixedGuarantees T (1/κ) 1 δ) 1 ∧
      IsLeast (changingGuarantees T (1/κ) 1 δ) 1 ∧ sSup (primalValues T (1/κ) 1 δ) = 1 := by
  obtain ⟨c,k₀,hc,hk,h⟩ := sharp_stagnation δ hd hd1
  refine ⟨c,max 1 k₀,hc,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro κ T hκ hT
  have hk₁ : 1 < κ := (le_max_left _ _).trans_lt hκ
  obtain ⟨I,inst,hw⟩ := h κ T ((le_max_right _ _).trans_lt hκ) hT
  obtain ⟨hF,hC⟩ := both_games_of_witness hd.le hw
  refine ⟨hF,hC,?_⟩
  have hval := (deterministic_span_values T (one_div_pos.mpr (zero_lt_one.trans hk₁))
    ((div_lt_one (zero_lt_one.trans hk₁)).mpr hk₁) hd).1
  exact hval.symm.trans (hF.isGLB.csInf_eq ⟨1,hF.1⟩)

end ICML.PlateauGames
