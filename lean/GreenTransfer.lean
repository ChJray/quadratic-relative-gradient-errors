import PlateauDisk

/-! The scalar lower bound uses a disk coordinate at infinity. For the
exterior map Ψ, b(w) = w Ψ(1/w) is regular at zero. Keeping b as input
also allows explicit parametric boundary certificates to use the theorem. -/
noncomputable section
namespace ICML.GreenTransfer
open Metric Set Polynomial
open scoped BigOperators

private def numerator (P : Polynomial ℂ) (T : ℕ) (b : ℂ → ℂ) (w : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (T+1), P.coeff i * (b w)^i * w^(T-i)

private theorem numerator_eq (P : Polynomial ℂ) (T : ℕ) (b : ℂ → ℂ)
    (w : ℂ) (hw : w≠0) (hd : P.natDegree≤T) :
    numerator P T b w = w^T * P.eval (b w/w) := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have h : i≤T := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [div_pow,show w^T = w^(T-i)*w^i by rw [← pow_add,Nat.sub_add_cancel h]]
  field_simp [hw]

/-- A boundary bound for an arbitrary polynomial implies a precise interior
evaluation bound. In particular, choosing b(w₀)=0 yields the Bernstein–Walsh
lower bound at zero. No univalence or operator theorem is used here. -/
theorem disk_polynomial_bound {D : Set ℂ} (b : ℂ → ℂ)
    (hb : DiffContOnCl ℂ b (ball 0 1))
    (boundary : ∀ w : ℂ, ‖w‖=1 → b w / w ∈ D)
    (P : Polynomial ℂ) (T : ℕ) (hd : P.natDegree≤T)
    {M : ℝ} (hP : ∀ z∈D, ‖P.eval z‖≤M)
    (w : ℂ) (hn : w≠0) (hi : ‖w‖<1) :
    ‖w‖^T * ‖P.eval (b w/w)‖ ≤ M := by
  let F := numerator P T b
  have hF : DiffContOnCl ℂ F (ball 0 1) := by
    constructor
    · apply DifferentiableOn.fun_sum
      intro i _
      exact (((differentiableOn_const (P.coeff i)).mul (hb.differentiableOn.pow i)).mul
        (differentiableOn_id.pow (T-i)))
    · apply continuousOn_finset_sum
      intro i _
      exact ((continuousOn_const.mul (hb.continuousOn.pow i)).mul (continuousOn_id.pow (T-i)))
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_ball (x:=(0:ℂ)) (r:=1)) hF (C:=M) (by
      intro x hx
      have h1 : ‖x‖=1 := by simpa [frontier_ball _ one_ne_zero] using hx
      have h0 : x≠0 := by intro hh; simp [hh] at h1
      change ‖numerator P T b x‖≤M
      rw [numerator_eq P T b x h0 hd,norm_mul,norm_pow,h1,one_pow,one_mul]
      exact hP _ (boundary _ h1))
    (subset_closure (show w∈ball (0:ℂ) 1 by simpa using hi))
  simpa only [F,numerator_eq P T b w hn hd,norm_mul,norm_pow] using h

theorem evaluation_at_zero {D : Set ℂ} (b : ℂ → ℂ)
    (hb : DiffContOnCl ℂ b (ball 0 1)) (boundary : ∀ w : ℂ, ‖w‖=1 → b w/w∈D)
    (w : ℂ) (hn : w≠0) (hi : ‖w‖<1) (hz : b w=0)
    (T : ℕ) (P : Polynomial ℂ) (hd : P.natDegree≤T)
    {M : ℝ} (hP : ∀ z∈D, ‖P.eval z‖≤M) :
    ‖P.eval 0‖ ≤ (‖w‖^T)⁻¹*M := by
  have h := disk_polynomial_bound b hb boundary P T hd hP w hn hi
  rw [hz,zero_div] at h
  rw [← div_eq_inv_mul]
  exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hn) T)).mpr (by simpa only [mul_comm] using h)
end ICML.GreenTransfer
