import VasinLensRate
import FreeRandomGreen

open Real Set FiniteHorizon.Dynamic ICML.PlateauSharp
namespace QuadraticRate.Lens
noncomputable section

def innerFactor (μ L δ : ℝ) : ℝ :=
  let x := (μ*(1-δ)/L)^(exponent δ)
  (1-x)/(1+x)

theorem exponent_interval {δ : ℝ} (hd : 0≤δ) (_hu : δ<1) : 1/2≤exponent δ ∧ exponent δ≤1 := by
  rw [exponent_eq_corner]
  have θ0 := Real.arcsin_nonneg.mpr hd
  have θ1 := Real.arcsin_le_pi_div_two δ
  have pos : 0<2*(π-arcsin δ) := by linarith [Real.pi_pos]
  constructor
  · apply (le_div_iff₀ pos).mpr; linarith
  · apply (div_le_iff₀ pos).mpr; linarith

private theorem factor_at_zero {μ L : ℝ} (hm : 0<μ) (hl : 0<L) :
    innerFactor μ L 0 = (√L-√μ)/(√L+√μ) := by
  have e : exponent 0=1/2 := by rw [exponent_eq_corner,arcsin_zero,sub_zero]; field_simp [Real.pi_ne_zero]
  simp only [innerFactor,sub_zero,mul_one,e,←Real.sqrt_eq_rpow,Real.sqrt_div hm.le]
  field_simp [ne_of_gt (Real.sqrt_pos.mpr hl),ne_of_gt (Real.sqrt_pos.mpr hm)]

theorem innerFactor_nonneg {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ) (hu : δ<1) :
    0 ≤ innerFactor μ L δ := by
  have lp := hm.trans hg
  have pos := div_pos (mul_pos hm (sub_pos.mpr hu)) lp
  have ul : μ*(1-δ)/L≤1 := (div_le_one lp).mpr (by nlinarith [mul_nonneg hm.le hd])
  have pp := (exponent_interval hd hu).1
  have le := Real.rpow_le_one pos.le ul (by linarith : 0≤exponent δ)
  exact div_nonneg (sub_nonneg.mpr le) (by positivity)

theorem innerFactor_primal {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ) (hu : δ<1) (T : ℕ) :
    (innerFactor μ L δ)^(2*T)≤sSup (primalValues T μ L δ) := by
  rcases hd.eq_or_lt with eqn|pos
  · subst δ
    rw [factor_at_zero hm (hm.trans hg)]
    obtain ⟨h,hv,_,_,_,hc,_,_⟩ := ICML.Paper.finite_horizon T hm hg (by norm_num : (0:ℝ)≤0) (by norm_num)
    have lower := (ICML.NoiselessRate.noiseless_envelope hm hg T).1
    rw [hc] at lower
    have non := hv.2 (zero_primal_at_zero T hm hg)
    have rr : 0≤(√L-√μ)/(√L+√μ) :=
      div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hg.le)) (by positivity)
    have sq := pow_le_pow_left₀ (pow_nonneg rr T) lower 2
    rw [Real.sq_sqrt non,←pow_mul] at sq
    rw [hv.csSup_eq,Nat.mul_comm 2 T]
    exact sq
  · exact (pow_le_pow_left₀ (innerFactor_nonneg hm hg hd hu) (greenRate_lens_lower hm hg pos hu) (2*T)).trans
      (ExteriorChart.normal_lower_greenRate hm hg pos hu T).2.2.2

/-- For every admissible tolerance, including noiseless, and every condition
number at least two, the absolute constant 16 suffices in the query lower bound. -/
theorem uniform_budget_of_lens {μ L δ ε : ℝ} (hm : 0<μ) (hk : 2*μ≤L) (hd : 0≤δ) (hu : δ<1)
    (_he : 0<ε) (T : ℕ) (bound : innerFactor μ L δ ^ T ≤ ε) :
    ((L/μ)*(1+δ)/(1-δ))^(exponent δ) * Real.log (1/ε) ≤ 16*T := by
  let p := exponent δ
  let u := μ*(1-δ)/L
  let x := u^p
  let K := (L/μ)*(1+δ)/(1-δ)
  have Lp : 0<L := by linarith
  have u0 : 0<u := div_pos (mul_pos hm (sub_pos.mpr hu)) Lp
  have uh : u≤1/2 := (div_le_iff₀ Lp).mpr (by nlinarith [mul_nonneg hm.le hd])
  have pe := exponent_interval hd hu
  have pp : 0<p := (by norm_num : (0:ℝ)<1/2).trans_le pe.1
  have x0 : 0<x := Real.rpow_pos_of_pos u0 _
  have xb : x≤3/4 := by
    have U := Real.rpow_le_rpow_of_exponent_ge u0 (show u≤1 by linarith) pe.1
    rw [← Real.sqrt_eq_rpow] at U
    exact U.trans (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  have Kp : 0<K := div_pos (mul_pos (div_pos Lp hm) (by linarith)) (sub_pos.mpr hu)
  have prod : K*u=1+δ := by dsimp [K,u]; field_simp [hm.ne',Lp.ne',(sub_pos.mpr hu).ne']
  have book : K^p*x≤2 := by
    change K^p*u^p≤2
    rw [←Real.mul_rpow Kp.le u0.le,prod]
    have h := Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤1+δ) pe.2
    rw [Real.rpow_one] at h
    linarith
  let b := (1-x)/(1+x)
  have den : 0<1-x := by linarith
  have plus : 0<1+x := by linarith
  have bp : 0<b := div_pos den plus
  have invlog : -Real.log b ≤ 8*x := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr bp)
    rw [Real.log_inv] at h
    apply h.trans
    dsimp only [b]
    rw [inv_div]
    apply (sub_le_iff_le_add).mpr
    apply (div_le_iff₀ den).mpr
    nlinarith only [mul_nonneg x0.le (sub_nonneg.mpr xb)]
  have ord := Real.log_le_log (pow_pos bp T) (show b^T≤ε from bound)
  rw [Real.log_pow] at ord
  have logle : Real.log (1/ε) ≤ T*(8*x) := by
    rw [one_div,Real.log_inv]
    have m := mul_le_mul_of_nonneg_left invlog (Nat.cast_nonneg T)
    linarith
  have Kpow := (Real.rpow_pos_of_pos Kp p).le
  change K^p*Real.log (1/ε)≤_
  exact (mul_le_mul_of_nonneg_left logle Kpow).trans (by
    have m := mul_le_mul_of_nonneg_left book (Nat.cast_nonneg T)
    nlinarith only [m])

theorem uniform_budget_of_sdp {μ L δ ε : ℝ} (hm : 0<μ) (hk : 2*μ≤L) (hd : 0≤δ) (hu : δ<1)
    (he : 0<ε) (T : ℕ) (bound : sSup (primalValues T μ L δ) ≤ ε^2) :
    ((L/μ)*(1+δ)/(1-δ))^(exponent δ)*Real.log (1/ε)≤16*T := by
  have hg : μ<L := by linarith
  have h := (innerFactor_primal hm hg hd hu T).trans bound
  rw [Nat.mul_comm 2 T,pow_mul] at h
  exact uniform_budget_of_lens hm hk hd hu he T ((sq_le_sq₀ (pow_nonneg (innerFactor_nonneg hm hg hd hu) _) he.le).mp h)

/-- The same dimension-uniform query lower bound holds at every positive
fixed success probability for unrestricted measurable randomized procedures. -/
theorem uniform_randomized_success_budget {μ L δ ε prob : ℝ} (hm : 0<μ) (hk : 2*μ≤L) (hd : 0≤δ)
    (hu : δ<1) (he : 0<ε) (hp : 0<prob) (T : ℕ) (guar : randomFreeSuccess T μ L δ (ε^2) prob) :
    ((L/μ)*(1+δ)/(1-δ))^(exponent δ)*Real.log (1/ε)≤16*T := by
  have hg : μ<L := by linarith
  have v := primal_attained T hm hg hd hu.le
  exact uniform_budget_of_sdp hm hk hd hu he T (ICML.Paper.finite_randomized_success_floor hg hd v.1 (sq_nonneg _) hp guar)

end
end QuadraticRate.Lens
