import SDPBridgeDual

namespace SDPBridge
open FiniteHorizon.Dynamic
open scoped InnerProductSpace
noncomputable section

/-- Predetermined method available simultaneously in all finite dimensions. -/
def UniformMethod (T : ℕ) (μ L δ η : ℝ) : Prop :=
  ∃ (c : ℕ → ℕ → ℝ) (q : ℕ → ℝ), (∀ j < T, c j 0 ≠ 0 ∧ c j j ≠ 0) ∧
    ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
      [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V), A.IsSymmetric →
      (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) →
      ∀ (s z : V) (o : Reporter V),
        (∀ j < T, let v := run c s o j; let x := query c s j v
          ‖o j v x - A (x-z)‖^2 ≤ δ^2*‖A (x-z)‖^2) →
        ‖output q s (run c s o T) T - z‖^2 ≤ η*‖s-z‖^2

theorem method_from_mixture_upper {T : ℕ} (μ L δ ε η : ℝ) (hgap : μ ≤ L) (he : 0 < ε)
    (hfeas : ∃ w ∈ mixtures T μ L δ ε, w.1.1.val.PosDef ∧ w.1.2.val.PosDef)
    (hub : ∀ w ∈ mixtures T μ L δ ε, w.1.1.val.PosSemidef → w.1.2.val.PosSemidef → w.2 ≤ η) :
    UniformMethod T μ L δ η := by
  obtain ⟨P,Q,hP,hQ,h0,hd⟩ := matrix_dual_of_mixtures μ L δ ε η hgap hfeas hub
  obtain ⟨c,hn,hc⟩ := algorithm_from_regularized_anchor δ η ε μ L he P Q hP hQ h0 hd
  exact ⟨c,paddedReadout (fun i => Q i 0),hn,hc⟩

end
end SDPBridge
