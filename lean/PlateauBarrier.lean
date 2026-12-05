import PlateauPower
import PlateauDisk
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! A bounded-domain maximum-modulus reduction of the lower bound to
geometric estimates for the boundary of the union of graded disks. -/
noncomputable section
namespace ICML.PlateauBarrier
open Metric Set Polynomial ICML.PlateauPower
open scoped Polynomial

def exterior (δ s m r : ℝ) : Set ℂ := ball (m:ℂ) r \ Set.range (node (m:=m) δ s)

def barrier (m s p C D : ℝ) (z : ℂ) : ℂ :=
  (C:ℂ) * (((m:ℂ)-z)^(p:ℂ) + ((D*m^s:ℝ):ℂ)*(((m:ℂ)-z)^((p-s:ℝ):ℂ)))

/-- The remaining estimates concern only points, circular disks, and the
real part of an explicit complex power. They quantify over no polynomials. -/
def BoundaryGeometry (δ s p : ℝ) : Prop :=
  ∃ K C D r₀ m₀ : ℝ, 0 < K ∧ 0 < C ∧ 0 < D ∧ 0 < r₀ ∧ 0 < m₀ ∧
    ∀ m : ℝ, 0 < m → m < m₀ →
      (∀ z ∈ closure (exterior δ s m r₀), (m:ℂ)-z ∈ Complex.slitPlane) ∧
      (∀ z ∈ frontier (exterior δ s m r₀), ∃ a : Param m,
        curvature a ≤ K*‖(m:ℂ)-z‖ ∧
        max 1 (‖z - (curvature a:ℂ)‖ / (curvature a * beta δ s a))
          ≤ Real.exp (barrier m s p C D z).re)

theorem disk_bound {δ s m : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hs : 0 ≤ s)
    (T : ℕ) (P : ℂ[X]) (hdeg : P.natDegree ≤ T)
    (hn : ∀ a : Param m, weight s a * ‖P.eval (node δ s a)‖ ≤ 1)
    (a : Param m) (z : ℂ) :
    ‖P.eval z‖ ≤ (curvature a / m)^s *
      (max 1 (‖z - (curvature a:ℂ)‖/(curvature a*beta δ s a)))^T := by
  have hl : 0 < curvature a := hm.trans_le a.1.property.1
  have hr : 0 < curvature a * beta δ s a := mul_pos hl (mul_pos hδ (by linarith [weight_le_one hm hs a]))
  apply ICML.PlateauDisk.disk_extrapolate P T hdeg _ _ _ hr (Real.rpow_nonneg (div_nonneg hl.le hm.le) _)
  intro u hu
  let b : Param m := (a.1, ⟨u, by simpa only [mem_closedBall, dist_zero_right] using hu⟩)
  have h := hn b
  change (m/curvature a)^s * ‖P.eval ((curvature a:ℂ) + ((curvature a*beta δ s a:ℝ):ℂ)*u)‖ ≤ 1 at h
  rw [Real.div_rpow hm.le hl.le] at h
  rw [Real.div_rpow hl.le hm.le, le_div_iff₀ (Real.rpow_pos_of_pos hm _)]
  have h' := (div_le_one (Real.rpow_pos_of_pos hl s)).mp
    (show m^s * ‖P.eval ((curvature a:ℂ) + ((curvature a*beta δ s a:ℝ):ℂ)*u)‖ / curvature a^s ≤ 1 by
      convert h using 1
      ring)
  linarith

def damped (P : ℂ[X]) (T : ℕ) (m s p C D : ℝ) (z : ℂ) : ℂ :=
  ((m^s:ℝ):ℂ)*P.eval z / (((m:ℂ)-z)^(s:ℂ) * Complex.exp ((T:ℂ)*barrier m s p C D z))

theorem damped_norm (P : ℂ[X]) (T : ℕ) (m s p C D : ℝ) (hm : 0 ≤ m) (z : ℂ) :
    ‖damped P T m s p C D z‖ =
      m^s * ‖P.eval z‖ / (‖(m:ℂ)-z‖^s * Real.exp (T*(barrier m s p C D z).re)) := by
  simp [damped, abs_of_nonneg (Real.rpow_nonneg hm s),
    Complex.norm_cpow_real, Complex.norm_exp, Complex.mul_re]

theorem damped_diff (P : ℂ[X]) (T : ℕ) (m s p C D : ℝ) {z : ℂ}
    (hz : (m:ℂ)-z ∈ Complex.slitPlane) : DifferentiableAt ℂ (damped P T m s p C D) z := by
  have hcp (t : ℝ) : DifferentiableAt ℂ (fun x : ℂ => ((m:ℂ)-x)^(t:ℂ)) z :=
    (differentiableAt_const (m:ℂ) |>.sub differentiableAt_id).cpow_const hz
  have hH : DifferentiableAt ℂ (barrier m s p C D) z :=
    differentiableAt_const _ |>.mul ((hcp p).add ((differentiableAt_const _).mul (hcp (p-s))))
  apply ((differentiableAt_const _).mul P.differentiableAt).div
    ((hcp s).mul (((differentiableAt_const _).mul hH).cexp))
  exact mul_ne_zero (Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.slitPlane_ne_zero hz)))
    (Complex.exp_ne_zero _)

/-- For the explicit damped polynomial, the disk extrapolation estimate
absorbs the boundary error. The ordinary maximum modulus principle then
transfers the resulting estimate to every exterior point in the local disk. -/
theorem local_maximum {δ s p m C D K r : ℝ} (hm : 0 < m) (hd : 0 < δ)
    (hs : 0 ≤ s) (hK : 0 < K)
    (cut : ∀ z ∈ closure (exterior δ s m r), (m:ℂ)-z ∈ Complex.slitPlane)
    (touch : ∀ z ∈ frontier (exterior δ s m r), ∃ a : Param m,
      curvature a ≤ K*‖(m:ℂ)-z‖ ∧ max 1 (‖z - (curvature a:ℂ)‖ / (curvature a * beta δ s a))
        ≤ Real.exp (barrier m s p C D z).re)
    (T : ℕ) (P : ℂ[X]) (deg : P.natDegree ≤ T)
    (hn : ∀ a : Param m, weight s a * ‖P.eval (node δ s a)‖ ≤ 1)
    {z : ℂ} (hz : z ∈ closure (exterior δ s m r)) :
    ‖P.eval z‖ ≤ (K*‖(m:ℂ)-z‖/m)^s * Real.exp (T*(barrier m s p C D z).re) := by
  let F := damped P T m s p C D
  have hF : DiffContOnCl ℂ F (exterior δ s m r) :=
    DifferentiableOn.diffContOnCl (fun x hx => (damped_diff P T m s p C D (cut x hx)).differentiableWithinAt)
  have positive (x) (hx : x ∈ closure (exterior δ s m r)) :
      0 < ‖(m:ℂ)-x‖^s * Real.exp (T*(barrier m s p C D x).re) :=
    mul_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr (Complex.slitPlane_ne_zero (cut x hx))) _) (Real.exp_pos _)
  have equiv (x) (hx : x ∈ closure (exterior δ s m r)) :
      ‖F x‖ ≤ K^s ↔
      ‖P.eval x‖ ≤ (K*‖(m:ℂ)-x‖/m)^s * Real.exp (T*(barrier m s p C D x).re) := by
    change ‖damped P T m s p C D x‖ ≤ _ ↔ _
    rw [damped_norm P T m s p C D hm.le, div_le_iff₀ (positive x hx),
      Real.div_rpow (mul_nonneg hK.le (norm_nonneg _)) hm.le, Real.mul_rpow hK.le (norm_nonneg _)]
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.rpow_pos_of_pos hm _)]
    ring_nf
  apply (equiv z hz).mp
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_ball (x := (m:ℂ)) (r := r)).subset Set.diff_subset) hF _ hz
  intro x hx
  obtain ⟨a,hscale,hmax⟩ := touch x hx
  apply (equiv x (frontier_subset_closure hx)).mpr
  apply (disk_bound hm hd hs T P deg hn a x).trans
  rw [Real.exp_nat_mul]
  apply mul_le_mul
  · exact Real.rpow_le_rpow (div_nonneg (hm.trans_le a.1.property.1).le hm.le)
      (div_le_div_of_nonneg_right hscale hm.le) hs
  · exact pow_le_pow_left₀ (le_trans zero_le_one (le_max_left _ _)) hmax _
  · positivity
  · exact Real.rpow_nonneg (div_nonneg (mul_nonneg hK.le (norm_nonneg _)) hm.le) _

end ICML.PlateauBarrier
