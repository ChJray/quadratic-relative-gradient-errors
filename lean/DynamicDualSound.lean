import DynamicCoordinates
import DynamicPerturbation
import DynamicSpectral

/-! A strict finite SDP dual witness supplies a single set of implementable
query coefficients, simultaneously for all Hessians, dimensions and oracles. -/

open scoped BigOperators InnerProductSpace

namespace FiniteHorizon.Dynamic

noncomputable section

theorem dualSlack_continuous {T : ℕ} (δ η : ℝ) (q : Fin (T+1) → ℝ) :
    Continuous (fun w : Matrix (Fin T) (Fin T) ℝ × (ℝ × (Fin (T+1) → ℝ)) =>
      dualSlack δ η q w.1 w.2.1 w.2.2) := by
  unfold dualSlack pairing
  fun_prop

theorem dualSlack_scaling {T : ℕ} (δ η : ℝ) (q : Fin (T+1) → ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) (z a : ℝ) (y : Fin (T+1) → ℝ) :
    dualSlack δ η q P z (a • y) = a^2 * dualSlack δ η q P z y := by
  let d := fun (x : Fin (T+1) → ℝ) (i k : Fin T) =>
    (x i.succ-z*x i.castSucc)*(x k.succ-z*x k.castSucc) - δ^2*(z*x i.castSucc)*(z*x k.castSucc)
  have hp : pairing P (d (a • y)) = a^2 * pairing P (d y) := by
    unfold pairing
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro k _
    dsimp [d]
    ring
  have ho : (∑ i, q i * (a • y) i) = a * ∑ i, q i * y i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    change q j * (a*y j) = _
    ring
  change η*((a • y) 0)^2 + pairing P (d (a • y)) - (∑ i, q i * (a • y) i)^2 =
    a^2*(η*(y 0)^2 + pairing P (d y) - (∑ i, q i * y i)^2)
  rw [ho,hp]
  change η*(a*y 0)^2 + _ - _ = _
  ring

/-- Coefficients are chosen outside the universal quantifiers over all finite
dimensions, all Hessians and all changing oracle transcripts. -/
theorem algorithm_from_strict_dual {T : ℕ} (μ L δ η : ℝ) (q : Fin (T+1) → ℝ)
    (P : Matrix (Fin T) (Fin T) ℝ) (hP : P.PosSemidef) (hq : q 0 = 1)
    (hstrict : ∀ z ∈ Set.Icc μ L, ∀ y ≠ 0, 0 < dualSlack δ η q P z y) :
    ∃ c : ℕ → ℕ → ℝ, (∀ j < T, c j 0 ≠ 0 ∧ c j j ≠ 0) ∧
      ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V), A.IsSymmetric →
        (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) →
        ∀ (s z : V) (o : Reporter V),
          (∀ j < T, let x := run c s o j; let u := query c s j x
            ‖o j x u - A (u-z)‖^2 ≤ δ^2 * ‖A (u-z)‖^2) →
          ‖output (paddedReadout q) s (run c s o T) T - z‖^2 ≤ η*‖s-z‖^2 := by
  obtain ⟨C,ht,hn,hweak⟩ := factor_for_strict_quadratic P hP μ L (dualSlack δ η q)
    (dualSlack_continuous δ η q) (dualSlack_scaling δ η q) hstrict
  have hnz : ∀ j < T, paddedFactor C j 0 ≠ 0 ∧ paddedFactor C j j ≠ 0 := by
    intro j hj
    have hT : 0 < T := by omega
    exact ⟨by simpa [paddedFactor, hT, hj] using hn ⟨0,hT⟩ ⟨j,hj⟩ (Or.inl rfl),
      by simpa [paddedFactor, hj] using hn ⟨j,hj⟩ ⟨j,hj⟩ (Or.inr rfl)⟩
  refine ⟨paddedFactor C, hnz, ?_⟩
  intro V _ _ _ A hs hb s z o ho
  apply dynamic_sound A δ η _ _ T s z o hnz _ ho
  apply virtual_spectral_lift A T μ L δ η _ _ hs hb
  intro t ht₁ ht₂
  exact scalar_certificate_from_factor t δ η q C ht hq (hweak t ⟨ht₁,ht₂⟩)

end

end FiniteHorizon.Dynamic
