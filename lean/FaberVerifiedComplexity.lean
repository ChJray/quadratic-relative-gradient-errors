import FaberVerifiedPositive
import PlateauGames
import DynamicRMSGames

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Real Polynomial Filter Topology FiniteHorizon.Dynamic ICML.PlateauSharp

/-- Rounding and the factor-two slack only affect an absolute constant
in the budget expressed using the paper's condition parameter K. -/
theorem rounded_budget_size {μ L δ ε : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ)
    (hd1 : δ<1) (he : 0<ε) (he1 : ε≤1/2) :
    let p := exponent δ
    let K := (L/μ)*(1+δ)/(1-δ)
    let d := log 2/192*((μ/L)*(1-δ))^p
    (⌈log (48/ε)/d⌉₊ : ℝ) ≤ (1345/log 2)*K^p*log (1/ε) := by
  intro p K d
  let t := (μ/L)*(1-δ)
  have l := hm.trans hg
  have a := sub_pos.mpr hd1
  have tp : 0<t := mul_pos (div_pos hm l) a
  have hangle := Real.arccos_nonneg δ
  have hpi := Real.pi_pos
  have pp : 0<p := by dsimp [p,exponent]; positivity
  have log2 : 0<log 2 := Real.log_pos (by norm_num)
  have x : 2≤1/ε := (le_div_iff₀ he).mpr (by linarith)
  have x0 := one_div_pos.mpr he
  have xl := Real.log_le_log (by norm_num : (0:ℝ)<2) x
  have k1 : 1≤K := by
    apply (le_div_iff₀ a).mpr
    have hope := (one_lt_div hm).mpr hg
    have pos := mul_pos (sub_pos.mpr hope) (add_pos_of_pos_of_nonneg zero_lt_one hd)
    nlinarith
  have kp := Real.one_le_rpow k1 pp.le
  have tk : t⁻¹≤K := by
    have eq : t⁻¹ = (L/μ)/(1-δ) := by dsimp [t]; field_simp
    rw [eq]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (div_nonneg l.le hm.le) (by linarith)) a.le
  have tkp : (t^p)⁻¹≤K^p := by
    rw [← Real.inv_rpow tp.le]
    exact Real.rpow_le_rpow (inv_nonneg.mpr tp.le) tk pp.le
  have logcap : log (48/ε) ≤ 7*log (1/ε) := by
    have six := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) x 6
    norm_num only [Nat.reducePow,OfNat.ofNat] at six
    have b : 48/ε ≤ (1/ε)^7 := by
      rw [pow_succ]
      calc
        48/ε = 48*(1/ε) := by ring
        _ ≤ (1/ε)^6*(1/ε) := mul_le_mul_of_nonneg_right ((by norm_num : (48:ℝ)≤64).trans six) x0.le
    simpa only [Real.log_pow,Nat.cast_ofNat] using Real.log_le_log (div_pos (by norm_num) he) b
  have posd : 0<d := mul_pos (div_pos log2 (by norm_num)) (Real.rpow_pos_of_pos tp _)
  have lp : 0≤log (48/ε) := Real.log_nonneg ((one_le_div he).mpr (by linarith))
  have q := (Nat.ceil_lt_add_one (div_nonneg lp posd.le)).le
  have frac : log (48/ε)/d=192/log 2*(t^p)⁻¹*log (48/ε) := by dsimp [d,t]; field_simp
  have main : log (48/ε)/d ≤ 192/log 2*K^p*(7*log (1/ε)) := by
    rw [frac]
    apply mul_le_mul _ logcap lp _
    · exact mul_le_mul_of_nonneg_left tkp (div_nonneg (by norm_num) log2.le)
    · positivity
  have extra : 1 ≤ 1/log 2*K^p*log (1/ε) := by
    have z := mul_le_mul_of_nonneg_right kp (log2.le.trans xl)
    have b : log 2≤K^p*log (1/ε) := xl.trans (by simpa only [one_mul] using z)
    have hh : 1≤(K^p*log (1/ε))/log 2 := (le_div_iff₀ log2).mpr (by simpa only [one_mul] using b)
    convert hh using 1
    ring
  calc
    _ ≤ log (48/ε)/d+1 := q
    _ ≤ 192/log 2*K^p*(7*log (1/ε)) + 1/log 2*K^p*log (1/ε) := add_le_add main extra
    _ = _ := by ring

/-- A single set of deterministic scalar policy coefficients is certified
over every finite dimension at the absolute O(K^p log(1/ε)) query bound.
The controller achieves this accuracy in the conditional-RMS and pointwise games. -/
theorem physical_accuracy_policy {μ L δ ε : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ)
    (hd1 : δ<1) (he : 0<ε) (he1 : ε≤1/2) :
    let K := (L/μ)*(1+δ)/(1-δ)
    ∃ T : ℕ, (T:ℝ)≤(1345/log 2)*K^(exponent δ)*log (1/ε) ∧
      sInf (changingGuarantees T μ L δ)≤(ε/2)^2 ∧
      ε^2∈conditionalSpanGuarantees T μ L δ ∧ ε^2∈changingGuarantees T μ L δ ∧
      ∃ (c : ℕ→ℕ→ℝ) (q : ℕ→ℝ), (∀ j<T, c j 0≠0 ∧ c j j≠0) ∧
        ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
          (A : V →ₗ[ℝ] V), A.IsSymmetric →
          (∀ x, μ*‖x‖^2 ≤ inner ℝ x (A x) ∧ inner ℝ x (A x) ≤ L*‖x‖^2) →
          Certificate A δ (ε^2) c q T := by
  intro K
  let d := log 2/192*((μ/L)*(1-δ))^(exponent δ)
  let T := ⌈log (48/ε)/d⌉₊
  have ep := half_pos he
  have eta : ε/2≤1 := by linarith
  have hgB := physical_green_budget hm hg hd hd1 ep eta
  have logeq : 24/(ε/2)=48/ε := by ring
  rw [logeq] at hgB
  change sInf (changingGuarantees T μ L δ)≤(ε/2)^2 at hgB
  have games := (deterministic_span_values T hm hg hd).2
  have strict : sSup (primalValues T μ L δ)<ε^2 := by
    rw [← games]
    exact hgB.trans_lt (by nlinarith only [sq_pos_of_pos he])
  have conditional := conditional_span_above_primal hm hg hd strict
  exact ⟨T,rounded_budget_size hm hg hd.le hd1 he he1,hgB,conditional,
    conditional_span_subset_changing μ L δ conditional,uniform_certificates_above_primal hm hg hd strict⟩

/-- The actual first strictly improving and first halving horizons for
the squared physical minimax value. -/
def escapeTime (μ L δ : ℝ) : ℕ := sInf {T : ℕ | sInf (changingGuarantees T μ L δ)<1}
def halvingTime (μ L δ : ℝ) : ℕ := sInf {T : ℕ | sInf (changingGuarantees T μ L δ)≤1/4}

/-- Both first budgets have the sharp condition-number power at each
fixed positive noise tolerance, including a worst-case plateau up to c κ^p. -/
theorem physical_escape_halving_theta {δ : ℝ} (hd : 0<δ) (hd1 : δ<1) :
    ∃ c C κ₀ : ℝ, 0<c ∧ 0<C ∧ 0<κ₀ ∧ ∀ κ : ℝ, κ₀<κ →
      c*κ^(exponent δ)<(escapeTime (1/κ) 1 δ:ℝ) ∧
      escapeTime (1/κ) 1 δ ≤ halvingTime (1/κ) 1 δ ∧
      (halvingTime (1/κ) 1 δ:ℝ)≤C*κ^(exponent δ) := by
  obtain ⟨c,k,hc,hk,plateau⟩ := ICML.PlateauGames.sharp_game_values δ hd hd1
  let fac := (1+δ)/(1-δ)
  have fp : 0<fac := div_pos (add_pos zero_lt_one hd) (sub_pos.mpr hd1)
  refine ⟨c,1345*fac^(exponent δ),max k 1,hc,mul_pos (by norm_num) (Real.rpow_pos_of_pos fp _),
    hk.trans_le (le_max_left ..),?_⟩
  intro κ hκ
  have hg := (le_max_right ..).trans_lt hκ
  have kp : 0<κ := zero_lt_one.trans hg
  have m := one_div_pos.mpr kp
  have gap := (div_lt_one kp).mpr hg
  obtain ⟨T,hT,b,_⟩ := physical_accuracy_policy m gap hd hd1 (by norm_num : 0<(1/2:ℝ)) le_rfl
  let E := {T : ℕ | sInf (changingGuarantees T (1/κ) 1 δ)<1}
  let H := {T : ℕ | sInf (changingGuarantees T (1/κ) 1 δ)≤1/4}
  have ht : T∈H := by change _≤(1:ℝ)/4; exact b.trans (by norm_num)
  have sub : H⊆E := fun _ hx => hx.trans_lt (by norm_num : (1:ℝ)/4<1)
  have hnon : H.Nonempty := ⟨T,ht⟩
  have enon : E.Nonempty := hnon.mono sub
  have eh : sInf E ≤ sInf H := Nat.sInf_le (sub (Nat.sInf_mem hnon))
  have low : c*κ^(exponent δ)<((sInf E:ℕ):ℝ) := by
    by_contra! he
    have glb := (plateau κ (sInf E) ((le_max_left ..).trans_lt hκ) he).2.1
    have one := glb.isGLB.csInf_eq ⟨1,glb.1⟩
    have lt : sInf (changingGuarantees (sInf E) (1/κ) 1 δ)<1 := Nat.sInf_mem enon
    rw [one] at lt; exact lt.false
  refine ⟨low,eh,?_⟩
  apply (show ((sInf H:ℕ):ℝ)≤(T:ℝ) by exact_mod_cast Nat.sInf_le ht).trans
  have kscale : 1/(1/κ)*(1+δ)/(1-δ) = κ*fac := by dsimp [fac]; field_simp
  rw [kscale,Real.mul_rpow kp.le fp.le] at hT
  have z : (1:ℝ)/(1/2)=2 := by norm_num
  rw [z] at hT
  convert hT using 1
  field_simp [Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)]

#print axioms physical_accuracy_policy
#print axioms physical_escape_halving_theta
end QuadraticRate.ExteriorChart
