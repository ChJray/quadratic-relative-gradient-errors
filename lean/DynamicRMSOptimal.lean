import DynamicRandom

open scoped BigOperators InnerProductSpace
open MeasureTheory SDPBridge

namespace FiniteHorizon.Dynamic
noncomputable section

/-- At every squared rate strictly above the unregularized SDP, a single
factor and readout supplies a global quadratic certificate in every dimension. -/
theorem uniform_certificates_above_primal {T : ℕ} {μ L δ η : ℝ}
    (hm : 0<μ) (hL : μ<L) (hd : 0<δ) (hη : sSup (primalValues T μ L δ)<η) :
    ∃ (c : ℕ → ℕ → ℝ) (q : ℕ → ℝ), (∀ j < T, c j 0 ≠ 0 ∧ c j j ≠ 0) ∧
      ∀ (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        (A : V →ₗ[ℝ] V), A.IsSymmetric →
        (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) → Certificate A δ η c q T := by
  let H := sSup (primalValues T μ L δ)
  let K := ∑ i : Fin (T+1), (((1+δ)*L)^i.val)^2
  let ε := (η-H)/(K+1)
  have hk : 0 ≤ K := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hden : 0<K+1 := by linarith
  have he : 0<ε := div_pos (sub_pos.mpr hη) hden
  have heq : ε*(K+1)=η-H := div_mul_cancel₀ _ hden.ne'
  obtain ⟨P,Q,hP,hQ,h0,hraw⟩ := matrix_dual_of_mixtures μ L δ ε η hL.le
    (strictPoint T hm hL hd) (by
      intro w hw hp hq
      have h := mixture_objective_upper μ L δ ε hm.le hL hd.le he.le w hw hp hq
      change w.2 ≤ H+ε*K at h
      linarith only [h,heq,he])
  let q := fun i => Q i 0
  have hstrict := strict_slack_from_anchor δ η ε μ L he P Q hQ h0 hraw
  obtain ⟨C,ht,hn,hweak⟩ := factor_for_strict_quadratic P hP μ L (dualSlack δ η q)
    (dualSlack_continuous δ η q) (dualSlack_scaling δ η q) hstrict
  refine ⟨paddedFactor C,paddedReadout q,?_,?_⟩
  · intro j hj
    have hT : 0 < T := by omega
    exact ⟨by simpa [paddedFactor, hT, hj] using hn ⟨0,hT⟩ ⟨j,hj⟩ (Or.inl rfl),
      by simpa [paddedFactor, hj] using hn ⟨j,hj⟩ ⟨j,hj⟩ (Or.inr rfl)⟩
  · intro V _ _ _ A hs hb
    apply virtual_spectral_lift A T μ L δ η _ _ hs hb
    intro z h₁ h₂
    exact scalar_certificate_from_factor z δ η q C ht h0 (hweak z ⟨h₁,h₂⟩)

/-- The deterministic physical algorithm has a uniform worst-case squared RMS
guarantee on arbitrary probability spaces. Measurable observed reports and the
conditional nonnegative relative-error budget imply all second moments. -/
theorem uniform_conditional_rms_above_primal {T : ℕ} {μ L δ η : ℝ}
    (hm : 0<μ) (hL : μ<L) (hd : 0<δ) (hη : sSup (primalValues T μ L δ)<η) :
    ∃ (c : ℕ → ℕ → ℝ) (q : ℕ → ℝ), (∀ j < T, c j 0 ≠ 0 ∧ c j j ≠ 0) ∧
      ∀ (Ω V : Type*) [mΩ : MeasurableSpace Ω] [NormedAddCommGroup V]
        [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
        (ρ : Measure Ω) [IsProbabilityMeasure ρ] (hist : ℕ → {m : MeasurableSpace Ω // m≤mΩ})
        (A : V →ₗ[ℝ] V), A.IsSymmetric →
        (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) →
        ∀ (s z : V) (o : Ω → Reporter V), (∀ j < T, AEStronglyMeasurable (observed c s o j) ρ) →
        ConditionalReportBudget ρ hist c A s z o T δ →
        (∀ j < T, MemLp (observed c s o j) 2 ρ) ∧
        Integrable (fun ω => ‖output q s (run c s (o ω) T) T-z‖^2) ρ ∧
        ∫ ω, ‖output q s (run c s (o ω) T) T-z‖^2 ∂ρ ≤ η*‖s-z‖^2 := by
  obtain ⟨c,q,hn,hall⟩ := uniform_certificates_above_primal hm hL hd hη
  refine ⟨c,q,hn,?_⟩
  intro Ω V _ _ _ _ ρ _ hist A hs hb s z o ho he
  exact rms_from_nonnegative_budget ρ hist A T δ η c q hn (hall V A hs hb) s z o ho he

end
end FiniteHorizon.Dynamic
