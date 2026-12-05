import DynamicPhysical

open scoped BigOperators InnerProductSpace

namespace FiniteHorizon.Dynamic

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Scalar virtual-tape certificates lift to the full Hilbert-space quadratic
certificate, including its infeasible trajectories. -/
theorem virtual_spectral_lift (A : V →ₗ[ℝ] V) (T : ℕ) (μ L δ η : ℝ)
    (c : ℕ → ℕ → ℝ) (q : ℕ → ℝ) (hs : A.IsSymmetric)
    (hb : ∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2)
    (hscalar : ∀ z, μ ≤ z → z ≤ L →
      Certificate (z • LinearMap.id : Module.End ℝ ℝ) δ η c q T) :
    Certificate A δ η c q T := by
  intro v x
  let n := Module.finrank ℝ V
  let b := hs.eigenvectorBasis (n := n) rfl
  let lam := hs.eigenvalues (n := n) rfl
  let g := fun i : Fin n => innerₗ V (b i)
  have heig : ∀ i, A (b i) = lam i • b i := hs.apply_eigenvectorBasis rfl
  have hlam : ∀ i, μ ≤ lam i ∧ lam i ≤ L := by
    intro i
    have ht := hb (b i)
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one] at ht
    simpa using ht
  have hdiag : ∀ i z, g i (A z) = lam i * g i z := by
    intro i z
    change ⟪b i, A z⟫_ℝ = lam i * ⟪b i, z⟫_ℝ
    rw [← hs, heig, real_inner_smul_left]
  have hparse : ∀ z : V, ∑ i, (g i z)^2 = ‖z‖^2 := b.sum_sq_inner_right
  have hp (i : Fin n) : (g i (v+weightedPrefix q x T))^2 ≤ η*(g i v)^2+
      ∑ j ∈ Finset.range T, ((g i (target c x j - A (source c v x j)))^2 -
        δ^2*(g i (A (source c v x j)))^2) := by
    have hh := hscalar (lam i) (hlam i).1 (hlam i).2 (g i v) (fun k => g i (x k))
    simp only [map_sub, hdiag]
    simpa only [defect, source, target, map_add, map_smul, map_weightedPrefix, Real.norm_eq_abs,
      sq_abs, mul_add, LinearMap.id_apply, LinearMap.smul_apply, smul_eq_mul] using hh
  calc
    _ = ∑ i, (g i (v+weightedPrefix q x T))^2 := (hparse _).symm
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hp i)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hparse, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hparse, hparse]
      rfl

end

end FiniteHorizon.Dynamic
