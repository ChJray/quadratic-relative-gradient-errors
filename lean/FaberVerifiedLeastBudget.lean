import FaberVerifiedComplexity
import VasinUniformBudget

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Real FiniteHorizon.Dynamic ICML.PlateauSharp

theorem exponent_zero : exponent 0=1/2 := by
  unfold exponent
  rw [Real.arccos_zero]
  field_simp [Real.pi_ne_zero]
  ring

/-- The exact-gradient Chebyshev controller fits the identical complexity
scale and the same absolute constants as the positive-noise controller. -/
private theorem noiseless_accuracy_budget {μ L ε : ℝ} (hm : 0<μ) (hg : μ<L)
    (he : 0<ε) (he1 : ε≤1/2) :
    ∃ T : ℕ, (T:ℝ)≤(1345/log 2)*((L/μ)*(1+0)/(1-0))^(exponent 0)*log (1/ε) ∧
      sSup (primalValues T μ L 0) ≤ (ε/2)^2 := by
  let d := log 2/192*((μ/L)*(1-0))^(exponent 0)
  let T := ⌈log (48/ε)/d⌉₊
  have l := hm.trans hg
  have lo := Real.sqrt_pos.mpr hm
  have hi := Real.sqrt_pos.mpr l
  have gap := Real.sqrt_lt_sqrt hm.le hg
  let q := (√L-√μ)/(√L+√μ)
  have q0 : 0<q := div_pos (sub_pos.mpr gap) (by linarith)
  have le1 : log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  have defd : d=log 2/192*(√μ/√L) := by
    dsimp [d]
    rw [exponent_zero,← Real.sqrt_eq_rpow]
    simp [Real.sqrt_div hm.le]
  have dp : 0<d := defd ▸ mul_pos (div_pos l2 (by norm_num)) (div_pos lo hi)
  have gapd : d≤√μ/√L := by
    rw [defd]
    exact mul_le_of_le_one_left (div_nonneg lo.le hi.le) (by linarith)
  have qr : q ≤ 1-√μ/√L := by
    apply (div_le_iff₀ (add_pos hi lo)).mpr
    field_simp [hi.ne']
    nlinarith only [mul_nonneg lo.le (sub_nonneg.mpr gap.le)]
  have expbound : q ≤ Real.exp (-d) := by linarith [Real.add_one_le_exp (-d)]
  have upper := pow_le_pow_left₀ q0.le expbound T
  rw [← Real.exp_nat_mul] at upper
  have th := (div_le_iff₀ dp).mp (Nat.le_ceil (log (48/ε)/d))
  have b : q^T≤ε/48 := upper.trans (by
    calc
      _ ≤ Real.exp (-log (48/ε)) := Real.exp_le_exp.mpr (by nlinarith only [th])
      _ = _ := by rw [Real.exp_neg,Real.exp_log (div_pos (by norm_num) he),inv_div])
  have h := (ICML.NoiselessRate.noiseless_envelope hm hg T).2
  change _≤2*q^T/(1+q^(2*T)) at h
  have ub : Real.sqrt (sInf (changingGuarantees T μ L 0)) ≤ ε/2 := h.trans (by
    apply (div_le_iff₀ (by positivity : 0<1+q^(2*T))).mpr
    nlinarith only [b,he,mul_nonneg he.le (pow_nonneg q0.le (2*T))])
  have hsu := (Real.sqrt_le_iff.mp ub).2
  rw [(full_span_values T hm hg le_rfl).2.1] at hsu
  exact ⟨T,rounded_budget_size (δ:=0) hm hg le_rfl (by norm_num) he he1,hsu⟩

/-- One budget covers exact gradients and every positive tolerance. A strict
SDP margin supplies actual admissible policies at tolerance ε. -/
theorem uniform_accuracy_budget {μ L δ ε : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ)
    (hd1 : δ<1) (he : 0<ε) (he1 : ε≤1/2) :
    let K := (L/μ)*(1+δ)/(1-δ)
    ∃ T : ℕ, (T:ℝ)≤(1345/log 2)*K^(exponent δ)*log (1/ε) ∧
      sSup (primalValues T μ L δ)≤(ε/2)^2 ∧
      ε^2∈conditionalSpanGuarantees T μ L δ ∧ ε^2∈randomFreeConditional T μ L δ := by
  intro K
  have budget : ∃ T : ℕ, (T:ℝ)≤(1345/log 2)*K^(exponent δ)*log (1/ε) ∧
      sSup (primalValues T μ L δ)≤(ε/2)^2 := by
    rcases hd.eq_or_lt with z|pos
    · subst δ; exact noiseless_accuracy_budget hm hg he he1
    · obtain ⟨T,c,b,_⟩ := physical_accuracy_policy hm hg pos hd1 he he1
      rw [(deterministic_span_values T hm hg pos).2] at b
      exact ⟨T,c,b⟩
  obtain ⟨T,cap,bs⟩ := budget
  have strict : sSup (primalValues T μ L δ)<ε^2 := bs.trans_lt (by nlinarith only [sq_pos_of_pos he])
  exact ⟨T,cap,bs,conditional_span_above_nonnegative_error hm hg hd strict,randomFreeConditional_upper hm hg hd strict⟩

/-- Operational complexity: the smallest budget admitting an unrestricted
measurable randomized procedure with conditional squared RMS guarantee ε²
uniformly in every finite dimension. -/
def accuracyTime (μ L δ ε : ℝ) : ℕ := sInf {T : ℕ | ε^2∈randomFreeConditional T μ L δ}

/-- Two-sided manuscript query complexity including δ=0, with absolute
constants independent of the condition number, tolerance and target accuracy. -/
theorem uniform_least_accuracy_time {μ L δ ε : ℝ} (hm : 0<μ) (hk : 2*μ≤L)
    (hd : 0≤δ) (hu : δ<1) (he : 0<ε) (he1 : ε≤1/2) :
    let K := (L/μ)*(1+δ)/(1-δ)
    let b := K^(exponent δ)*log (1/ε)
    let D := accuracyTime μ L δ ε
    b/16≤(D:ℝ) ∧ (D:ℝ)≤(1345/log 2)*b ∧ ε^2∈randomFreeConditional D μ L δ := by
  intro K b D
  have gap : μ<L := by linarith
  obtain ⟨T,hi,_,_,actual⟩ := uniform_accuracy_budget hm gap hd hu he he1
  let S := {N : ℕ | ε^2∈randomFreeConditional N μ L δ}
  have hD : D∈S := Nat.sInf_mem (show S.Nonempty from ⟨T,actual⟩)
  obtain ⟨v,hv,_,_,hr,_⟩ := ICML.Paper.randomized_finite_horizon D hm gap hd hu.le
  have sdp : sSup (primalValues D μ L δ)≤ε^2 := by
    rw [hv.csSup_eq]
    exact randomized_fixed_lower_from_couplings gap hd (all_replica_couplings D hd) hv.1
      (randomFreeChanging_subset_fixed hd (randomFreeConditional_subset_changing hD))
  have low := QuadraticRate.Lens.uniform_budget_of_sdp hm hk hd hu he D sdp
  exact ⟨(div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr (by simpa [b,K,mul_comm] using low),
    ((show (D:ℝ)≤(T:ℝ) by exact_mod_cast (Nat.sInf_le (s:=S) actual))).trans
      (by simpa [b,K,mul_assoc] using hi),hD⟩

/-- Earliest attainable deterministic span guarantee and earliest budget
meeting the infimal minimax threshold. The latter does not assume an
optimal policy attains the infimum at a fixed horizon. -/
def spanAccuracyTime (μ L δ ε : ℝ) : ℕ := sInf {T : ℕ | ε^2∈changingGuarantees T μ L δ}

def minimaxAccuracyTime (μ L δ ε : ℝ) : ℕ :=
  sInf {T : ℕ | sInf (changingGuarantees T μ L δ)≤ε^2}

/-- Uniform query complexity for both deterministic formulations of D.
The first operational budget really has a changing-error span policy. -/
theorem uniform_span_and_minimax_times {μ L δ ε : ℝ} (hm : 0<μ) (hk : 2*μ≤L)
    (hd : 0≤δ) (hu : δ<1) (he : 0<ε) (he1 : ε≤1/2) :
    let K := (L/μ)*(1+δ)/(1-δ)
    let b := K^(exponent δ)*log (1/ε)
    let M := minimaxAccuracyTime μ L δ ε
    let D := spanAccuracyTime μ L δ ε
    b/16≤(M:ℝ) ∧ M≤D ∧ (D:ℝ)≤(1345/log 2)*b ∧
      sInf (changingGuarantees M μ L δ)≤ε^2 ∧ ε^2∈changingGuarantees D μ L δ := by
  intro K b M D
  have gap : μ<L := by linarith
  obtain ⟨T,hi,_,cs,_⟩ := uniform_accuracy_budget hm gap hd hu he he1
  let S := {N : ℕ | ε^2∈changingGuarantees N μ L δ}
  let H := {N : ℕ | sInf (changingGuarantees N μ L δ)≤ε^2}
  have hit : T∈S := conditional_span_subset_changing μ L δ cs
  have sub : S⊆H := by
    intro n hn
    have bd : BddBelow (changingGuarantees n μ L δ) := by
      rcases hd.eq_or_lt with z|h
      · subst δ; exact ⟨_,(exact_span_minimax n hm gap).2.1.1⟩
      · exact ⟨_,(deterministic_span_minimax n hm gap h).2.1⟩
    exact csInf_le bd hn
  have actual : D∈S := Nat.sInf_mem (show S.Nonempty from ⟨T,hit⟩)
  have infbound : M∈H := Nat.sInf_mem (show H.Nonempty from ⟨T,sub hit⟩)
  have eq := (full_span_values M hm gap hd).2.1
  have bd : sSup (primalValues M μ L δ)≤ε^2 := eq ▸ (show sInf (changingGuarantees M μ L δ)≤ε^2 from infbound)
  have lp := QuadraticRate.Lens.uniform_budget_of_sdp hm hk hd hu he M bd
  exact ⟨(div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr (by simpa [b,K,mul_comm] using lp),
    Nat.sInf_le (sub actual),((show (D:ℝ)≤(T:ℝ) by exact_mod_cast (Nat.sInf_le (s:=S) hit))).trans
      (by simpa [b,K,mul_assoc] using hi),infbound,actual⟩

/-- At every pre-escape horizon, the minimax value is exactly one, also
for unrestricted measurable randomized methods on fixed affine reports. -/
theorem pre_escape_randomized_value {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L)
    (hd : 0<δ) (hu : δ<1) (T : ℕ) (before : T < escapeTime μ L δ) :
    sInf (changingGuarantees T μ L δ)=1 ∧ sInf (randomFreeFixed T μ L δ)=1 ∧
    sInf (randomFreeChanging T μ L δ)=1 ∧ sInf (randomFreeConditional T μ L δ)=1 := by
  have value := (deterministic_span_minimax T hm hg hd).2
  have stay : (1:ℝ)∈changingGuarantees T μ L δ := by
    intro V _ _ _
    let r : ICML.FirstImprovement.Rule V T := ⟨fun _ _ => 0,fun _ => 0,
      fun j d => (ICML.Plateau.replies d j).zero_mem,fun d => (ICML.Plateau.replies d T).zero_mem⟩
    exact ⟨r,fun _ v _ _ _ _ => by simp [r]⟩
  have lo : 1≤sInf (changingGuarantees T μ L δ) := by
    by_contra! e
    have en : T∈{N : ℕ | sInf (changingGuarantees N μ L δ)<1} := e
    exact before.not_ge (Nat.sInf_le en)
  have val : sInf (changingGuarantees T μ L δ)=1 :=
    le_antisymm (csInf_le ⟨_,value.1⟩ stay) lo
  obtain ⟨v,hv,hf,hc,hr,_⟩ := ICML.Paper.randomized_finite_horizon T hm hg hd.le hu.le
  have p := (deterministic_span_values T hm hg hd).2
  rw [hv.csSup_eq,val] at p
  exact ⟨val,hf.trans p.symm,hc.trans p.symm,hr.trans p.symm⟩

#print axioms uniform_least_accuracy_time
#print axioms uniform_span_and_minimax_times
#print axioms pre_escape_randomized_value
end QuadraticRate.ExteriorChart
