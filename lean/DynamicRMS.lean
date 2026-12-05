import DynamicPhysical
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! Conditional relative second-moment soundness on arbitrary probability spaces.
Integrability of the signed call defects and measurability of terminal squared
loss are stated explicitly. Integrability of terminal loss is proved. -/

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace

namespace FiniteHorizon.Dynamic

noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem integral_of_conditional_certificate (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (T : ℕ) (m : ℕ → MeasurableSpace Ω) (hm : ∀ j < T, m j ≤ mΩ)
    (weight : ℕ → ℝ) (hw : ∀ j < T, 0 ≤ weight j)
    (r : ℝ) (loss : Ω → ℝ) (err : ℕ → Ω → ℝ)
    (h0 : ∀ ω, 0 ≤ loss ω) (hmeas : AEStronglyMeasurable loss ρ)
    (hint : ∀ j < T, Integrable (err j) ρ)
    (hcond : ∀ j < T, ρ[err j|m j] ≤ᵐ[ρ] 0)
    (hdual : ∀ ω, loss ω ≤ r + ∑ j ∈ Finset.range T, weight j * err j ω) :
    Integrable loss ρ ∧ ∫ ω, loss ω ∂ρ ≤ r := by
  have hterm : ∀ j ∈ Finset.range T, Integrable (fun ω => weight j * err j ω) ρ :=
    fun j hj => (hint j (Finset.mem_range.mp hj)).const_mul _
  have hsum := integrable_finset_sum (Finset.range T) hterm
  have hrhs : Integrable (fun ω => r + ∑ j ∈ Finset.range T, weight j * err j ω) ρ :=
    (integrable_const r).add hsum
  have hli := hrhs.mono' hmeas (ae_of_all ρ (fun ω => by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (h0 ω)] using hdual ω))
  refine ⟨hli,(integral_mono hli hrhs hdual).trans ?_⟩
  rw [integral_add (integrable_const r) hsum, integral_finset_sum _ hterm]
  simp only [integral_const, measureReal_univ_eq_one, one_smul, add_le_iff_nonpos_right]
  apply Finset.sum_nonpos
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [integral_const_mul]
  apply mul_nonpos_of_nonneg_of_nonpos (hw j hj')
  rw [← integral_condExp (hm j hj')]
  exact integral_nonpos_of_ae (hcond j hj')

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def callDefect (c : ℕ → ℕ → ℝ) (A : V →ₗ[ℝ] V) (δ : ℝ) (s z : V)
    (o : Ω → Reporter V) (j : ℕ) (ω : Ω) : ℝ :=
  let x := run c s (o ω) j
  let pt := query c s j x
  defect A δ (pt-z) (o ω j x pt)

/-- The oracle condition need only hold in conditional expectation. -/
theorem changing_rms_bound (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (A : V →ₗ[ℝ] V) (T : ℕ) (δ η : ℝ) (c : ℕ → ℕ → ℝ) (q : ℕ → ℝ)
    (hnz : ∀ j < T, c j 0 ≠ 0 ∧ c j j ≠ 0) (hcert : Certificate A δ η c q T)
    (s z : V) (o : Ω → Reporter V) (m : ℕ → MeasurableSpace Ω)
    (hm : ∀ j < T, m j ≤ mΩ)
    (hint : ∀ j < T, Integrable (callDefect c A δ s z o j) ρ)
    (hcond : ∀ j < T, ρ[callDefect c A δ s z o j|m j] ≤ᵐ[ρ] 0)
    (hmeas : AEStronglyMeasurable (fun ω => ‖output q s (run c s (o ω) T) T-z‖^2) ρ) :
    (Integrable (fun ω => ‖output q s (run c s (o ω) T) T-z‖^2) ρ) ∧
      ∫ ω, ‖output q s (run c s (o ω) T) T-z‖^2 ∂ρ ≤ η*‖s-z‖^2 := by
  apply integral_of_conditional_certificate ρ T m hm (fun j => (c j 0)^2)
    (fun _ _ => sq_nonneg _) _ _ _ (fun _ => sq_nonneg _) hmeas hint hcond
  intro ω
  rw [output, add_sub_right_comm]
  apply (hcert (s-z) (run c s (o ω) T)).trans
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  obtain ⟨ha,hc⟩ := hnz j h
  rw [source_eq c s z (o ω) h ha, target_eq c s (o ω) h hc, defect_smul]
  rfl

end

end FiniteHorizon.Dynamic
