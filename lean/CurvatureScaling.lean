import FaberVerifiedComplexity

open scoped InnerProductSpace
noncomputable section
namespace FiniteHorizon.Dynamic
open ICML.Plateau ICML.FirstImprovement
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem rescaled_replies_le (t : ℝ) (d : ℕ → V) (n : ℕ) :
    replies (fun i => t • d i) n ≤ replies d n := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i,hi,rfl⟩
  exact (replies d n).smul_mem _ (Submodule.subset_span ⟨i,hi,rfl⟩)

/-- Run the original decision functions on reports measured in scaled units. -/
private def rescaleRule {T : ℕ} (a : Rule V T) (t : ℝ) : Rule V T where
  ask j h := a.ask j (fun i => t • h i)
  finish h := a.finish (fun i => t • h i)
  ask_mem j d := rescaled_replies_le t d j (a.ask_mem j (fun i => t • d i))
  finish_mem d := rescaled_replies_le t d T (a.finish_mem (fun i => t • d i))

private theorem rescale_changing_subset (T : ℕ) (μ L δ : ℝ) {t : ℝ} (ht : 0<t) :
    changingGuarantees T (t*μ) (t*L) δ ⊆ changingGuarantees T μ L δ := by
  intro r hr U _ _ _
  obtain ⟨a,ha⟩ := hr U
  refine ⟨rescaleRule a t,?_⟩
  intro A v d hs hb he
  apply ha (t • A) v (fun i => t • d i) (hs.smul (c:=t) rfl)
  · intro x
    rw [LinearMap.smul_apply,real_inner_smul_right,mul_assoc,mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left (hb x).1 ht.le,mul_le_mul_of_nonneg_left (hb x).2 ht.le⟩
  · intro j hj
    let x := v+(rescaleRule a t).ask j (fun i => d i.val)
    change ‖t • d j-t • A x‖^2≤δ^2*‖t • A x‖^2
    rw [←smul_sub,norm_smul,norm_smul,mul_pow,mul_pow]
    have h : ‖d j - A x‖^2≤δ^2*‖A x‖^2 := he j hj
    calc
      _ ≤ ‖t‖^2*(δ^2*‖A x‖^2) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
      _ = _ := by ring

/-- The full set of worst-case guarantees for changing reports depends on
the ratio of the spectral endpoints, including at zero tolerance. -/
theorem changingGuarantees_scale (T : ℕ) (μ L δ : ℝ) {t : ℝ} (ht : 0<t) :
    changingGuarantees T (t*μ) (t*L) δ = changingGuarantees T μ L δ := by
  apply Set.Subset.antisymm (rescale_changing_subset T μ L δ ht)
  simpa only [←mul_assoc,inv_mul_cancel₀ ht.ne',one_mul] using
    rescale_changing_subset T (t*μ) (t*L) δ (inv_pos.mpr ht)

end FiniteHorizon.Dynamic

namespace QuadraticRate.ExteriorChart
open FiniteHorizon.Dynamic ICML.PlateauSharp

theorem escapeTime_scale (μ L δ : ℝ) {t : ℝ} (ht : 0<t) :
    escapeTime (t*μ) (t*L) δ = escapeTime μ L δ := by
  simp only [escapeTime,changingGuarantees_scale _ _ _ _ ht]

theorem halvingTime_scale (μ L δ : ℝ) {t : ℝ} (ht : 0<t) :
    halvingTime (t*μ) (t*L) δ = halvingTime μ L δ := by
  simp only [halvingTime,changingGuarantees_scale _ _ _ _ ht]

/-- Condition-number bounds for the first strict improvement and first
halving hold uniformly over all positive absolute curvature scales. -/
theorem physical_escape_halving_theta_all_scales {δ : ℝ} (hd : 0<δ) (hd1 : δ<1) :
    ∃ c C κ₀ : ℝ, 0<c ∧ 0<C ∧ 0<κ₀ ∧ ∀ μ L : ℝ, 0<μ → 0<L → κ₀<L/μ →
      c*(L/μ)^(exponent δ)<(escapeTime μ L δ:ℝ) ∧
      escapeTime μ L δ ≤ halvingTime μ L δ ∧
      (halvingTime μ L δ:ℝ)≤C*(L/μ)^(exponent δ) := by
  obtain ⟨c,C,k,hc,hC,hk,h⟩ := physical_escape_halving_theta hd hd1
  refine ⟨c,C,k,hc,hC,hk,?_⟩
  intro μ L hm hL hκ
  have adjust : L*(1/(L/μ))=μ := by field_simp
  have hs := escapeTime_scale (1/(L/μ)) 1 δ hL
  have hh := halvingTime_scale (1/(L/μ)) 1 δ hL
  rw [adjust,mul_one] at hs hh
  rw [hs,hh]
  exact h (L/μ) hκ

#print axioms FiniteHorizon.Dynamic.changingGuarantees_scale
#print axioms physical_escape_halving_theta_all_scales
end QuadraticRate.ExteriorChart
