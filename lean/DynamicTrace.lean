import DynamicFixed
import DynamicPhysical

open scoped InnerProductSpace Matrix BigOperators

namespace FiniteHorizon.Dynamic

noncomputable section

theorem hessian_norm_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V) (μ L : ℝ) (hμ : 0 ≤ μ) (hL : 0 ≤ L)
    (hs : A.IsSymmetric) (hb : ∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2)
    (x : V) : ‖A x‖ ≤ L * ‖x‖ := by
  let n := Module.finrank ℝ V
  let b := hs.eigenvectorBasis (n := n) rfl
  let lam := hs.eigenvalues (n := n) rfl
  have he : ∀ i, A (b i) = lam i • b i := hs.apply_eigenvectorBasis rfl
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL (norm_nonneg _))).mp
  rw [mul_pow, ← b.sum_sq_inner_right, ← b.sum_sq_inner_right, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hi := hb (b i)
  rw [he, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one] at hi
  have hi' : μ ≤ lam i ∧ lam i ≤ L := by simpa using hi
  rw [← hs, he, real_inner_smul_left, mul_pow]
  exact mul_le_mul_of_nonneg_right
    ((sq_le_sq₀ (hμ.trans hi'.1) hL).mpr hi'.2) (sq_nonneg _)

/-- Uniform trace bound on the entire normalized primal feasible set in the
monomial basis. The right-hand side depends only on the parameters and horizon. -/
theorem feasible_monomial_trace_bound {T : ℕ} (p : PrimalData (Fin (T+1)) (Fin T))
    (μ L δ h : ℝ) (hμ : 0 ≤ μ) (hgap : μ < L) (hδ : 0 ≤ δ) (hp : p.Feasible μ L δ h)
    (hanchor : p.e₀ = Pi.single 0 1)
    (hselect : ∀ j : Fin T, p.S (Pi.single j 1) = Pi.single j.castSucc 1 ∧
      p.M (Pi.single j 1) = Pi.single j.succ 1) :
    p.H₀.trace ≤ ∑ i : Fin (T+1), (((1+δ)*L)^i.val)^2 := by
  obtain ⟨Y,A,E,hs,hb,he,hn,hrec,_,hgram⟩ := fixed_instance_with_gram p μ L δ h hgap hδ hp
  let u := fun i : Fin (T+1) => Y (Pi.single i 1)
  have hd (i : Fin (T+1)) : ‖u i‖^2 = p.H₀ i i := by
    change ‖Y (Pi.single i 1)‖^2 = _
    rw [← real_inner_self_eq_norm_sq, hgram]
    simp
  have hL : 0 ≤ L := hμ.trans hgap.le
  have hK : 0 ≤ (1+δ)*L := mul_nonneg (by linarith) hL
  have hnorm (i : Fin (T+1)) : ‖u i‖ ≤ ((1+δ)*L)^i.val := by
    induction i using Fin.induction with
    | zero =>
      have ho : ‖u 0‖^2 = 1 := by simpa [u, hanchor] using hn
      have nn := norm_nonneg (u 0)
      simp only [Fin.val_zero, pow_zero]
      nlinarith
    | succ j ih =>
      have hr := hrec (Pi.single j 1)
      rw [(hselect j).1, (hselect j).2] at hr
      change A (u j.castSucc) + E (A (u j.castSucc)) = u j.succ at hr
      rw [← hr, Fin.val_succ, pow_succ']
      calc
        _ ≤ ‖A (u j.castSucc)‖ + ‖E (A (u j.castSucc))‖ := norm_add_le _ _
        _ ≤ (1+δ)*‖A (u j.castSucc)‖ := by linarith only [he (A (u j.castSucc))]
        _ ≤ (1+δ)*(L*‖u j.castSucc‖) := mul_le_mul_of_nonneg_left
          (hessian_norm_bound A μ L hμ hL hs hb _) (by linarith)
        _ = ((1+δ)*L)*‖u j.castSucc‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ih hK
  apply Finset.sum_le_sum
  intro i _
  rw [Matrix.diag_apply, ← hd]
  exact (sq_le_sq₀ (norm_nonneg _) (pow_nonneg hK _)).mpr (hnorm i)

end

end FiniteHorizon.Dynamic
