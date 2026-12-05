import ResolventRoot
import Mathlib.Tactic.FieldSimp

namespace QuadraticRate
open scoped InnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- The similarity, invertibility and norm estimate for the preconditioned
resolvent used by the uniform Euclidean Faber filter. The polynomial multiplier
is allowed to be any bounded linear map with the displayed gain. -/
theorem scaled_resolvent (A E : V →ₗ[ℝ] V) {μ δ s : ℝ}
    (hm : 0 < μ) (hd : δ < 1) (hs : 0 < s) (hA : A.IsSymmetric)
    (hlow : ∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ) (hE : ∀ x, ‖E x‖ ≤ δ*‖x‖) :
    ∃ (J R : V ≃ₗ[ℝ] V) (C : V →ₗ[ℝ] V),
      J.toLinearMap.IsSymmetric ∧ (∀ x, J (J x) = A x) ∧ (∀ x, C (J x) = J (A x + E (A x))) ∧
      (∀ y, C (R y) + s • R y = y) ∧
      (∀ y, (1-δ)*‖J y‖^2 ≤ ⟪y,C y⟫_ℝ) ∧
      ∀ (G : V →ₗ[ℝ] V) (k : ℝ), (∀ u, ‖G u‖ ≤ k*‖u‖) → 0 ≤ k →
        ∀ x, ‖J.symm (G (s • R (J x)))‖^2 ≤ (s/(4*μ*(1-δ)))*k^2*‖x‖^2 := by
  obtain ⟨J,hJ,jj,lower⟩ := energy_coordinates A μ hm hA hlow
  have jsym (x y : V) : ⟪J x,y⟫_ℝ = ⟪x,J y⟫_ℝ := hJ x y
  let C := J.toLinearMap.comp ((LinearMap.id + E).comp J.toLinearMap)
  have cdef (y : V) : C y = J (J y + E (J y)) := rfl
  have acc (y : V) : (1-δ)*‖J y‖^2 ≤ ⟪y,C y⟫_ℝ := by
    rw [cdef, ← jsym]
    simp only [inner_add_right, real_inner_self_eq_norm_sq]
    have he := mul_le_mul_of_nonneg_left (hE (J y)) (norm_nonneg (J y))
    have hcs := abs_real_inner_le_norm (J y) (E (J y))
    nlinarith only [neg_le_of_abs_le hcs,he]
  let D : V →ₗ[ℝ] V := C + s • LinearMap.id
  have Ddef (x : V) : D x = C x + s • x := rfl
  have dinj : Function.Injective D := LinearMap.ker_eq_bot.mp <| by
    rw [LinearMap.ker_eq_bot']
    intro y hy
    have h := congrArg (fun u => ⟪y,u⟫_ℝ) hy
    change ⟪y,D y⟫_ℝ = ⟪y,0⟫_ℝ at h
    rw [Ddef,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,inner_zero_right] at h
    by_contra hn
    have hp : 0 < s*‖y‖^2 := mul_pos hs (sq_pos_of_pos (norm_pos_iff.mpr hn))
    have hc := (mul_nonneg (sub_nonneg.mpr hd.le) (sq_nonneg ‖J y‖)).trans (acc y)
    linarith
  let R := (LinearEquiv.ofBijective D ⟨dinj,LinearMap.surjective_of_injective dinj⟩).symm
  have shifted (u : V) : C (R u) + s • R u = u :=
    (LinearEquiv.ofBijective D ⟨dinj,LinearMap.surjective_of_injective dinj⟩).apply_symm_apply u
  refine ⟨J,R,C,hJ,jj,fun x => by rw [cdef, jj],shifted,acc,?_⟩
  intro G k hG hk x
  let y := R (J x)
  let w := J.symm (G (s • y))
  have acc' := acc y
  have energy := congrArg (fun u => ⟪y,u⟫_ℝ) (shifted (J x))
  change ⟪y,C y+s • y⟫_ℝ = ⟪y,J x⟫_ℝ at energy
  rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,←jsym] at energy
  have cs := real_inner_le_norm (J y) x
  have h1 : 4*(1-δ)*s*‖y‖^2 ≤ ‖x‖^2 := by
    have ha : (1-δ)*‖J y‖^2 + s*‖y‖^2 ≤ ‖J y‖*‖x‖ := by
      change _ = ⟪J y,x⟫_ℝ at energy
      linarith only [acc',energy,cs]
    nlinarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ 4*(1-δ) by linarith),
      sq_nonneg (2*(1-δ)*‖J y‖-‖x‖)]
  have hw := lower w
  have hjw : J w = G (s • y) := J.apply_symm_apply _
  rw [hjw] at hw
  have hnorm := hG (s • y)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs] at hnorm
  have hb := hw.trans ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hnorm)
  change ‖w‖^2 ≤ _
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ (show 0 < 4*μ*(1-δ) from mul_pos (by positivity) (sub_pos.mpr hd))]
  have hmul := mul_le_mul_of_nonneg_left h1 (show 0 ≤ s*k^2 by positivity)
  nlinarith only [hmul, mul_le_mul_of_nonneg_right hb (show 0 ≤ 4*(1-δ) by linarith)]

end
end QuadraticRate
