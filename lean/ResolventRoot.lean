import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace QuadraticRate
open scoped InnerProductSpace BigOperators
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- A symmetric energy change of coordinates J with J²=A, in any finite real
Hilbert space. The inverse exists by the quantitative curvature lower bound. -/
theorem energy_coordinates (A : V →ₗ[ℝ] V) (μ : ℝ) (hm : 0 < μ)
    (hA : A.IsSymmetric) (hlow : ∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ) :
    ∃ J : V ≃ₗ[ℝ] V, J.toLinearMap.IsSymmetric ∧ (∀ x, J (J x) = A x) ∧
      ∀ x, μ*‖x‖^2 ≤ ‖J x‖^2 := by
  classical
  let n := Module.finrank ℝ V
  let b := hA.eigenvectorBasis (n := n) rfl
  let eigenvalue := hA.eigenvalues (n := n) rfl
  have eig (i : Fin n) : A (b i) = eigenvalue i • b i := hA.apply_eigenvectorBasis rfl i
  have ep (i : Fin n) : 0 ≤ eigenvalue i := by
    have h := hlow (b i)
    rw [eig,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one] at h
    norm_num at h
    exact hm.le.trans h
  let J := b.toBasis.constr ℝ (fun i => Real.sqrt (eigenvalue i) • b i)
  have jb (i : Fin n) : J (b i) = Real.sqrt (eigenvalue i) • b i :=
    b.toBasis.constr_basis ℝ _ i
  have repr (x : V) : J x = ∑ i, (Real.sqrt (eigenvalue i)*⟪b i,x⟫_ℝ) • b i := by
    conv_lhs => rw [← b.sum_repr' x]
    simp [map_sum, jb, smul_smul, mul_comm]
  have sym : J.IsSymmetric := by
    intro x y
    rw [repr,repr, sum_inner,inner_sum]
    simp only [real_inner_smul_left,real_inner_smul_right,real_inner_comm x]
    apply Finset.sum_congr rfl; intros; ring
  have square : J.comp J = A := b.toBasis.ext (fun i => by
    change J (J (b i)) = A (b i)
    rw [jb, map_smul, jb, smul_smul, ← sq, Real.sq_sqrt (ep i), eig])
  have energy (x : V) : μ*‖x‖^2 ≤ ‖J x‖^2 := by
    rw [← real_inner_self_eq_norm_sq (J x), sym]
    change μ * ‖x‖^2 ≤ ⟪x, (J.comp J) x⟫_ℝ
    rw [square]
    exact hlow x
  have inj : Function.Injective J := (LinearMap.ker_eq_bot.mp <| by
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    have h := energy x
    rw [hx,norm_zero,zero_pow (by decide)] at h
    exact (not_lt_of_ge h) (mul_pos hm (sq_pos_of_pos (norm_pos_iff.mpr hn))))
  refine ⟨LinearEquiv.ofBijective J ⟨inj, LinearMap.surjective_of_injective inj⟩, sym, ?_, energy⟩
  exact fun x => congrArg (fun f : V →ₗ[ℝ] V => f x) square

end
end QuadraticRate
