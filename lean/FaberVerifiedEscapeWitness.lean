import FaberVerifiedLeastBudget

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Real FiniteHorizon.Dynamic ICML.PlateauSharp
open scoped InnerProductSpace

/-- Both stopping times are attained: the escape budget admits a changing-error
span policy with some strictly subunit squared guarantee, and the minimax
value at the first halving budget is at most one quarter. -/
theorem escape_time_attained {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ) (hu : δ<1) :
    (∃ r : ℝ, r<1 ∧ r∈changingGuarantees (escapeTime μ L δ) μ L δ) ∧
    sInf (changingGuarantees (halvingTime μ L δ) μ L δ)≤1/4 := by
  obtain ⟨T,_,b,_,_⟩ := uniform_accuracy_budget (ε:=1/2) hm hg hd hu (by norm_num) le_rfl
  have hit : sInf (changingGuarantees T μ L δ)≤1/4 := by
    rw [(full_span_values T hm hg hd).2.1]
    exact b.trans (by norm_num)
  have improve : sInf (changingGuarantees (escapeTime μ L δ) μ L δ)<1 :=
    Nat.sInf_mem (s:={n : ℕ | sInf (changingGuarantees n μ L δ)<1})
      ⟨T,show sInf (changingGuarantees T μ L δ)<1 by linarith⟩
  refine ⟨?_,Nat.sInf_mem (s:={n : ℕ | sInf (changingGuarantees n μ L δ)≤1/4}) ⟨T,hit⟩⟩
  let r := (sInf (changingGuarantees (escapeTime μ L δ) μ L δ)+1)/2
  have below : r<1 := by dsimp [r]; linarith
  have strict : sSup (primalValues (escapeTime μ L δ) μ L δ)<r := by
    rw [←(full_span_values (escapeTime μ L δ) hm hg hd).2.1]
    dsimp [r]
    linarith
  exact ⟨r,below,conditional_span_subset_changing μ L δ
    (conditional_span_above_nonnegative_error hm hg hd strict)⟩

/-- Before escape the same fixed affine instance thwarts every adaptive span
rule exactly. Its Hessian, perturbation and unit displacement are chosen
before the rule. -/
theorem pre_escape_fixed_oracle {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ)
    (hu : δ<1) (T : ℕ) (before : T<escapeTime μ L δ) :
    ∃ F : FixedOracle (HardSpace T) μ L δ, ‖F.v‖^2=1 ∧
      ∀ a : ICML.FirstImprovement.Rule (HardSpace T) T,
        let d := answerTape a (F.A+F.E.comp F.A) F.v
        1≤‖F.v+a.finish (fun i => d i.val)‖^2 := by
  have stay := (pre_escape_randomized_value hm hg hd hu T before).1
  rw [(full_span_values T hm hg hd.le).2.1] at stay
  have best := primal_attained T hm hg hd.le hu.le
  have hit : (1:ℝ)∈primalValues T μ L δ := stay ▸ best.1
  obtain ⟨A,E,v,sym,curv,bd,unit,hard⟩ := standard_hard_instance μ L δ 1 hg hd.le hit
  refine ⟨⟨A,E,v,sym,curv,bd⟩,unit,?_⟩
  intro a
  let B := A+E.comp A
  let d := answerTape a B v
  let x := fun n => a.ask n (fun i => d i.val)
  have ans (j : ℕ) : d j=B (v+x j) := by
    change answerTape a B v j=_
    rw [answerTape]
  exact ICML.Cert.fixed_lower_to_transcripts B v T 1 hard x d
    (fun j _ => a.ask_mem j d) (fun j _ => ans j) _ (a.finish_mem d)

#print axioms escape_time_attained
#print axioms pre_escape_fixed_oracle
end QuadraticRate.ExteriorChart
