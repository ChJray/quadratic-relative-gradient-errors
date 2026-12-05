import DynamicZeroGames

open scoped Topology
open Set Filter
namespace FiniteHorizon.Dynamic
noncomputable section

/-- The SDP supremum is attained by actual finite moment matrices for every
budget and every error radius in the closed unit interval. -/
theorem primal_attained (T : ℕ) {μ L δ : ℝ} (hm : 0<μ) (hl : μ<L) (hd : 0≤δ) (hu : δ≤1) :
    IsGreatest (primalValues T μ L δ) (sSup (primalValues T μ L δ)) := by
  let v := sSup (primalValues T μ L δ)
  have hne : (primalValues T μ L δ).Nonempty := ⟨0,
    primal_error_mono hl le_rfl hd (zero_primal_at_zero T hm hl)⟩
  let h := fun n : ℕ => v-1/((n:ℝ)+1)
  have ht : Tendsto h atTop (𝓝 v) := by
    simpa only [sub_zero] using tendsto_const_nhds (x:=v) |>.sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hp (n : ℕ) : h n ∈ primalValues T μ L δ := by
    have hlt : h n<v := sub_lt_self _ (by positivity)
    obtain ⟨r,hr,hv⟩ := exists_lt_of_lt_csSup hne hlt
    exact primal_downward hr hv.le
  choose G K H hf using hp
  obtain ⟨x,φ,hφ,hconv⟩ := feasible_moments_cluster hm.le hl (fun _ => δ) h G K H
    (fun _ => hd) (fun _ => hu) hf
  exact ⟨⟨x.1,x.2.1,x.2.2,standard_feasible_limit_varying hconv tendsto_const_nhds
    (ht.comp hφ.tendsto_atTop) (fun n => hf (φ n))⟩,fun _ hh => le_csSup (primalValues_bounded _ _ _ _) hh⟩

/-- Common squared minimax risk of the four span games equals the maximum
of the explicit three-moment SDP, including the exact-report endpoint. -/
theorem finite_budget_span_theorem (T : ℕ) {μ L δ : ℝ} (hm : 0<μ) (hl : μ<L)
    (hd : 0≤δ) (hu : δ≤1) :
    ∃ h : ℝ, IsGreatest (primalValues T μ L δ) h ∧
      sInf (fixedGuarantees T μ L δ)=h ∧ sInf (changingGuarantees T μ L δ)=h ∧
      sInf (conditionalSpanGuarantees T μ L δ)=h ∧ sInf (seededSpanGuarantees T μ L δ)=h :=
  ⟨_,primal_attained T hm hl hd hu,full_span_values T hm hl hd⟩

end
end FiniteHorizon.Dynamic
