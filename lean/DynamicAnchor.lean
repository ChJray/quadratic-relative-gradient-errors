import DynamicReadout

open scoped BigOperators InnerProductSpace Matrix

namespace FiniteHorizon.Dynamic

noncomputable section

def RawDualAt {T : ℕ} (δ η ε : ℝ) (P : Matrix (Fin T) (Fin T) ℝ)
    (Q : Matrix (Fin (T+1)) (Fin (T+1)) ℝ) (z : ℝ) (y : Fin (T+1) → ℝ) : Prop :=
  y ⬝ᵥ (Q *ᵥ y) + ε*(∑ i, (y i)^2) ≤ η*(y 0)^2 +
    pairing P (fun i k =>
      (y i.succ-z*y i.castSucc)*(y k.succ-z*y k.castSucc) -
        δ^2*(z*y i.castSucc)*(z*y k.castSucc))

/-- Extend the regularized dual obtained on the normalized SDP affine slice,
then spend its trace reserve to extract a strictly valid rank-one readout. -/
theorem strict_slack_from_anchor {T : ℕ} (δ η ε μ L : ℝ) (hε : 0 < ε)
    (P : Matrix (Fin T) (Fin T) ℝ) (Q : Matrix (Fin (T+1)) (Fin (T+1)) ℝ)
    (hQ : Q.PosSemidef) (h0 : Q 0 0 = 1)
    (hd : ∀ z ∈ Set.Icc μ L, ∀ y, y 0 = 1 → RawDualAt δ η ε P Q z y) :
    ∀ z ∈ Set.Icc μ L, ∀ y ≠ 0, 0 < dualSlack δ η (fun i => Q i 0) P z y := by
  apply strict_slack_of_regularized_dual δ η ε μ L hε P Q hQ h0
  intro z hz
  let f := fun y : Fin (T+1) → ℝ => dualSlack δ η 0 P z y - y ⬝ᵥ (Q *ᵥ y) - ε*∑ i, (y i)^2
  have hc : Continuous f := by
    unfold f dualSlack pairing Matrix.mulVec dotProduct
    fun_prop
  have hh : ∀ s y, f (s • y) = s^2 * f y := by
    intro s y
    have hsum : (∑ i, ((s • y) i)^2) = s^2 * ∑ i, (y i)^2 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
    dsimp only [f]
    rw [dualSlack_scaling, hsum,
      Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul]
    simp only [smul_eq_mul]
    ring
  have hequiv : ∀ y, 0 ≤ f y ↔ RawDualAt δ η ε P Q z y := by
    intro y
    simp only [f, dualSlack, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_pow (by decide : 2≠0),
      sub_zero, RawDualAt]
    constructor <;> intro h <;> linarith
  intro y
  apply (hequiv y).mp
  exact extend_from_normalized_anchor f hc hh
    (fun x hx => (hequiv x).mpr (hd z hz x hx)) y

/-- The complete deterministic algorithm compiler from the half-space
separation on normalized scalar moment arrays. -/
theorem algorithm_from_regularized_anchor {T : ℕ} (δ η ε μ L : ℝ) (hε : 0 < ε)
    (P : Matrix (Fin T) (Fin T) ℝ) (Q : Matrix (Fin (T+1)) (Fin (T+1)) ℝ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) (h0 : Q 0 0 = 1)
    (hd : ∀ z ∈ Set.Icc μ L, ∀ y, y 0 = 1 → RawDualAt δ η ε P Q z y) :
    ∃ c : ℕ → ℕ → ℝ, (∀ j < T, c j 0 ≠ 0 ∧ c j j ≠ 0) ∧
      ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V), A.IsSymmetric →
        (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) →
        ∀ (s z : V) (o : Reporter V),
          (∀ j < T, let x := run c s o j; let u := query c s j x
            ‖o j x u - A (u-z)‖^2 ≤ δ^2 * ‖A (u-z)‖^2) →
          ‖output (paddedReadout (fun i => Q i 0)) s (run c s o T) T - z‖^2 ≤ η*‖s-z‖^2 :=
  algorithm_from_strict_dual μ L δ η _ P hP h0
    (strict_slack_from_anchor δ η ε μ L hε P Q hQ h0 hd)

end

end FiniteHorizon.Dynamic
