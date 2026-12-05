import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section
namespace ICML.PlateauCircle
open Metric Set Filter
open scoped Topology

/-- Maximum modulus followed by Schwarz on the disk. The harmless factor 3
avoids an endpoint limiting argument in the target open ball. -/
theorem difference_of_circle (f : ℂ → ℂ) (hf : Differentiable ℂ f) (R m M : ℝ)
    (hR : 1 < R) (hm : 0 < m) (hM : 0 < M)
    (circle : ∀ z : ℂ, ‖z‖ = R*m → ‖f z‖ ≤ M) :
    ‖f 0 - f m‖ ≤ 3*M/R := by
  have hp : 0 < R*m := mul_pos (lt_trans zero_lt_one hR) hm
  have bound {z : ℂ} (hz : z ∈ ball (0:ℂ) (R*m)) : ‖f z‖ ≤ M := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0:ℂ)) (r := R*m))
      hf.diffContOnCl _ (subset_closure hz)
    intro x hx
    rw [frontier_ball _ hp.ne'] at hx
    exact circle x (by simpa using hx)
  have maps : MapsTo f (ball (0:ℂ) (R*m)) (ball (f 0) (3*M)) := by
    intro z hz
    apply lt_of_le_of_lt (dist_le_norm_add_norm _ _)
    linarith [bound hz, bound (mem_ball_self hp)]
  have hmR : (m:ℂ) ∈ ball (0:ℂ) (R*m) := by
    simp only [mem_ball, dist_zero_right, Complex.norm_of_nonneg hm.le]
    nlinarith only [mul_pos (sub_pos.mpr hR) hm]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hf.differentiableOn maps hmR
  rw [dist_comm (f (m:ℂ)) (f 0), dist_eq_norm, dist_zero_right, Complex.norm_of_nonneg hm.le] at h
  convert h using 1
  field_simp

/-- The scalar circle growth estimate appearing in Appendix D implies a small
weighted evaluation difference *at the original power-law horizon*. -/
theorem radius_and_budget (A B s p ε : ℝ) (hA : 0 < A) (hB : 0 < B)
    (hs : s < 1) (he : 0 < ε) :
    ∃ R c : ℝ, 2 ≤ R ∧ 0 < c ∧ ∀ (m : ℝ) (T : ℕ), 0 < m →
      (T:ℝ) ≤ c * m^(-p) → ∀ (f : ℂ → ℂ), Differentiable ℂ f →
      (∀ z : ℂ, ‖z‖ = R*m → ‖f z‖ ≤ A * R^s * Real.exp (B*T*(R*m)^p)) →
      ‖f 0 - f m‖ ≤ ε := by
  let K := 3*A*Real.exp 1
  have hK : 0 < K := by dsimp [K]; positivity
  have lim := tendsto_rpow_neg_atTop (sub_pos.mpr hs)
  obtain ⟨R₀, h₀⟩ := eventually_atTop.mp (lim.eventually_lt_const (div_pos he hK))
  let R := max 2 R₀
  have hR : 2 ≤ R := le_max_left _ _
  have hp : 0 < R := by linarith
  have hlarge := h₀ R (le_max_right _ _)
  have e : -(1-s) = s-1 := by ring
  simp only [e, Real.rpow_sub hp, Real.rpow_one] at hlarge
  let c := (B * R^p)⁻¹
  have hBR : 0 < B*R^p := mul_pos hB (Real.rpow_pos_of_pos hp _)
  refine ⟨R,c,hR,inv_pos.mpr hBR,?_⟩
  intro m T hm hT f hf hc
  have hmp : 0 < m^p := Real.rpow_pos_of_pos hm _
  have heq : B * (c * m^(-p)) * (R*m)^p = 1 := by
    dsimp [c]
    rw [Real.mul_rpow hp.le hm.le, Real.rpow_neg hm.le]
    field_simp
  have hpow : B*(T:ℝ)*(R*m)^p ≤ 1 := by
    rw [← heq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hT hB.le)
      (Real.rpow_nonneg (mul_nonneg hp.le hm.le) _)
  have h := difference_of_circle f hf R m (A*R^s*Real.exp 1) (by linarith) hm
    (by positivity) (fun z hz => (hc z hz).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hpow) (by positivity)))
  apply h.trans
  have h' := (lt_div_iff₀ hK).mp hlarge
  calc
    _ = R^s/R*K := by dsimp [K]; ring
    _ ≤ ε := h'.le

end ICML.PlateauCircle
