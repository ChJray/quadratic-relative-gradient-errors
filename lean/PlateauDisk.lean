import PlateauCircle
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.Degree.Lemmas

/-! Extrapolation from a single disk, by maximum modulus of the reversed
polynomial. This replaces the Green function of a disk by explicit algebra. -/
noncomputable section
namespace ICML.PlateauDisk
open scoped Polynomial
open Metric Set Polynomial

theorem reverse_eval (P : ℂ[X]) (z : ℂ) (hz : z ≠ 0) :
    P.reverse.eval z⁻¹ * z^P.natDegree = P.eval z := by
  letI := invertibleOfNonzero hz
  simpa only [invOf_eq_inv, ← eval₂_id] using
    (eval₂_reverse_mul_pow (RingHom.id ℂ) z P)

theorem unit_disk_extrapolate (P : ℂ[X]) (T : ℕ) (hd : P.natDegree ≤ T)
    (M : ℝ) (hm : 0 ≤ M) (hP : ∀ z : ℂ, ‖z‖ ≤ 1 → ‖P.eval z‖ ≤ M) (z : ℂ) :
    ‖P.eval z‖ ≤ M * (max 1 ‖z‖)^T := by
  rcases le_or_gt ‖z‖ 1 with hi | hi
  · simpa [max_eq_left hi] using hP z hi
  have hrev (x : ℂ) (hx : ‖x‖ = 1) : ‖P.reverse.eval x‖ ≤ M := by
    have hxn : x ≠ 0 := by intro h; simp [h] at hx
    have h := congrArg norm (reverse_eval P x⁻¹ (inv_ne_zero hxn))
    simp only [inv_inv, norm_mul, norm_pow, norm_inv, hx, inv_one, one_pow, mul_one] at h
    rw [h]
    exact hP x⁻¹ (by simp [hx])
  have hn : z ≠ 0 := by intro e; norm_num [e] at hi
  have hz : z⁻¹ ∈ closure (ball (0:ℂ) 1) := by
    apply subset_closure
    simp [mem_ball, inv_lt_one_of_one_lt₀ hi]
  have h₀ := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x := (0:ℂ)) (r := 1)) P.reverse.differentiable.diffContOnCl
    (fun x hx => hrev x (by simpa [frontier_ball _ one_ne_zero] using hx)) hz
  rw [← reverse_eval P z hn, norm_mul, norm_pow, max_eq_right hi.le]
  exact mul_le_mul h₀ (pow_le_pow_right₀ hi.le hd) (pow_nonneg (norm_nonneg _) _) hm

theorem disk_extrapolate (P : ℂ[X]) (T : ℕ) (hdeg : P.natDegree ≤ T)
    (a : ℂ) (r M : ℝ) (hr : 0 < r) (hm : 0 ≤ M)
    (hP : ∀ u : ℂ, ‖u‖ ≤ 1 → ‖P.eval (a + r*u)‖ ≤ M) (z : ℂ) :
    ‖P.eval z‖ ≤ M * (max 1 (‖z-a‖/r))^T := by
  let Q := P.comp (C a + C (r:ℂ)*X)
  have hQ (x : ℂ) : Q.eval x = P.eval (a + r*x) := by simp [Q]
  have hd : Q.natDegree ≤ T := by
    apply natDegree_comp_le.trans
    have h : (C a + C (r:ℂ)*X).natDegree ≤ 1 := by
      apply natDegree_add_le_of_degree_le
      · simp
      · exact (natDegree_mul_le ..).trans (by simp)
    exact (Nat.mul_le_mul_left _ h).trans (by simpa using hdeg)
  have h := unit_disk_extrapolate Q T hd M hm (fun z hz => by rw [hQ]; exact hP z hz)
    ((z-a)/(r:ℂ))
  have hrC : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [hQ, show a + (r:ℂ)*((z-a)/(r:ℂ)) = z by field_simp [hrC]; ring,
    norm_div, Complex.norm_of_nonneg hr.le] at h
  exact h

end ICML.PlateauDisk
