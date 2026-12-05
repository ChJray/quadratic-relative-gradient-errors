import SegmentGames
import PlateauChebyshev
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace ICML.NoiselessRate
open ICML.SegmentGames ICML.PlateauChebyshev ICML.PolynomialPolicy FiniteHorizon.Dynamic
open Filter
open scoped Topology
/-- A uniform exponential sandwich gives the exact asymptotic root factor. -/
theorem root_sandwich {r k : ℝ} (hr : 0≤r) (hk : 0<k) (f : ℕ→ℝ)
    (lo : ∀n, r^n≤f n) (hi : ∀n, f n≤k*r^n) :
    Tendsto (fun n : ℕ => (f n)^((n:ℝ)⁻¹)) atTop (𝓝 r) := by
  have z : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using tendsto_one_div_atTop_nhds_zero_nat
  have y : Tendsto (fun n : ℕ => k^((n:ℝ)⁻¹)*r) atTop (𝓝 r) := by
    have h := ((Real.continuous_const_rpow hk.ne').tendsto (0:ℝ)).comp z
    simpa using h.mul_const r
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds y
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h := Real.rpow_le_rpow (pow_nonneg hr n) (lo n) (show 0≤(n:ℝ)⁻¹ by positivity)
    simpa only [Real.pow_rpow_inv_natCast hr (by omega : n≠0)] using h
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have h := Real.rpow_le_rpow ((pow_nonneg hr n).trans (lo n)) (hi n) (show 0≤(n:ℝ)⁻¹ by positivity)
    simpa only [Real.mul_rpow hk.le (pow_nonneg hr _),Real.pow_rpow_inv_natCast hr (by omega : n≠0)] using h

theorem noiseless_envelope {μ L : ℝ} (hm : 0<μ) (hg : μ<L) (n : ℕ) :
    let r := (Real.sqrt L-Real.sqrt μ)/(Real.sqrt L+Real.sqrt μ)
    let R := Real.sqrt (sInf (changingGuarantees n μ L 0))
    r^n≤R ∧ R≤2*r^n/(1+r^(2*n)) := by
  intro r R
  let k := 2*r^n/(1+r^(2*n))
  have hr : 0<r := div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hm.le hg)) (by positivity)
  have hk : 0≤k := by dsimp [k]; positivity
  have h := (segment_game_lower n hm hg (δ:=0) le_rfl).2
  have c := (sharp_upper hm hg n).2
  change k^2∈changingGuarantees n μ L 0 at c
  have lb : r^(2*n)≤sInf (changingGuarantees n μ L 0) := le_csInf ⟨_,c⟩ h
  have ub := csInf_le (show BddBelow (changingGuarantees n μ L 0) from ⟨r^(2*n),h⟩) c
  constructor
  · have ll := Real.sqrt_le_sqrt lb
    rwa [Nat.mul_comm,pow_mul,Real.sqrt_sq (pow_nonneg hr.le _)] at ll
  · simpa only [Real.sqrt_sq hk,R,k] using Real.sqrt_le_sqrt ub

theorem noiseless_root_factor {μ L : ℝ} (hm : 0<μ) (hg : μ<L) :
    let r := (Real.sqrt L-Real.sqrt μ)/(Real.sqrt L+Real.sqrt μ)
    Tendsto (fun n : ℕ => (Real.sqrt (sInf (changingGuarantees n μ L 0)))^((n:ℝ)⁻¹)) atTop (𝓝 r) := by
  intro r
  have hr : 0≤r := div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hg.le)) (by positivity)
  apply root_sandwich hr (k:=2) (by norm_num)
  · intro n; exact (noiseless_envelope hm hg n).1
  · intro n; apply (noiseless_envelope hm hg n).2.trans
    exact div_le_self (by positivity) (by linarith [pow_nonneg hr (2*n)])
end ICML.NoiselessRate
