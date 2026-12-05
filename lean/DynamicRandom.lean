import DynamicRMS
import DynamicMixtures
import SDPBridgeAlgorithm
import SlaterPoint

/-! Mean-square upper bound from the conditional model for nonnegative squared
errors, including the induction that *proves* their integrability. The oracle
model is stated via the defining inequalities on all history events, using
nonnegative integrals so it has meaning before integrability is known. -/

open MeasureTheory Filter
open scoped BigOperators InnerProductSpace ENNReal

namespace FiniteHorizon.Dynamic
open SDPBridge
noncomputable section

variable {Ω V : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def observed (c : ℕ → ℕ → ℝ) (s : V) (o : Ω → Reporter V) (j : ℕ) (ω : Ω) : V :=
  let x := run c s (o ω) j
  o ω j x (query c s j x)

def gradientAt (c : ℕ → ℕ → ℝ) (A : V →ₗ[ℝ] V) (s z : V) (o : Ω → Reporter V)
    (j : ℕ) (ω : Ω) : V := A (query c s j (run c s (o ω) j) - z)

def ConditionalReportBudget (ρ : Measure Ω) (hist : ℕ → {m : MeasurableSpace Ω // m ≤ mΩ})
    (c : ℕ → ℕ → ℝ) (A : V →ₗ[ℝ] V) (s z : V) (o : Ω → Reporter V) (T : ℕ) (δ : ℝ) : Prop :=
  ∀ j < T, ∀ E : Set Ω, MeasurableSet[(hist j).val] E →
    (∫⁻ ω in E, ENNReal.ofReal (‖observed c s o j ω - gradientAt c A s z o j ω‖^2) ∂ρ) ≤
      ∫⁻ ω in E, ENNReal.ofReal (δ^2 * ‖gradientAt c A s z o j ω‖^2) ∂ρ

omit [InnerProductSpace ℝ V] in
private theorem moments_of_budget (ρ : Measure Ω) (δ : ℝ) (d g : Ω → V)
    (hd : AEStronglyMeasurable d ρ) (hg : MemLp g 2 ρ)
    (hb : (∫⁻ ω, ENNReal.ofReal (‖d ω-g ω‖^2) ∂ρ) ≤
      ∫⁻ ω, ENNReal.ofReal (δ^2 * ‖g ω‖^2) ∂ρ) :
    MemLp d 2 ρ ∧ Integrable (fun ω => ‖d ω-g ω‖^2-δ^2*‖g ω‖^2) ρ ∧
      ∫ ω, ‖d ω-g ω‖^2-δ^2*‖g ω‖^2 ∂ρ ≤ 0 := by
  let e := fun ω => d ω-g ω
  have he : AEStronglyMeasurable e ρ := hd.sub hg.1
  have h₁ : ∀ᵐ ω ∂ρ, 0 ≤ ‖e ω‖^2 := ae_of_all _ (fun _ => sq_nonneg _)
  have h₂ : ∀ᵐ ω ∂ρ, 0 ≤ δ^2*‖g ω‖^2 := ae_of_all _ (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have gi : Integrable (fun ω => δ^2 * ‖g ω‖^2) ρ :=
    ((memLp_two_iff_integrable_sq_norm hg.1).mp hg).const_mul _
  have ei : Integrable (fun ω => ‖e ω‖^2) ρ :=
    ⟨he.norm.pow 2, (hasFiniteIntegral_iff_ofReal h₁).2
      (hb.trans_lt ((hasFiniteIntegral_iff_ofReal h₂).mp gi.2))⟩
  have he2 := (memLp_two_iff_integrable_sq_norm he).mpr ei
  have heq : d = e+g := by ext ω; simp [e]
  refine ⟨heq ▸ he2.add hg,ei.sub gi,?_⟩
  change (∫ ω, ‖e ω‖^2-δ^2*‖g ω‖^2 ∂ρ) ≤ 0
  rw [integral_sub ei gi,sub_nonpos]
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg_of_ae h₂)).mp
  rw [ofReal_integral_eq_lintegral_ofReal ei h₁, ofReal_integral_eq_lintegral_ofReal gi h₂]
  exact hb

private theorem prefix_L2 (ρ : Measure Ω) (u : Ω → ℕ → V) (q : ℕ → ℝ) (n : ℕ)
    (hu : ∀ i, MemLp (fun ω => u ω i) 2 ρ) :
    MemLp (fun ω => weightedPrefix q (u ω) n) 2 ρ :=
  memLp_finset_sum (Finset.range n) (fun i _ => (hu i).const_smul (q i))

private theorem mean_from_certificate (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (r : ℝ) (f : Ω → ℝ) (T : ℕ) (e : ℕ → Ω → ℝ) (w : ℕ → ℝ)
    (hf : Integrable f ρ) (hei : ∀ j < T, Integrable (e j) ρ)
    (he : ∀ j < T, ∫ ω, e j ω ∂ρ ≤ 0) (hw : ∀ j < T, 0≤w j)
    (h : ∀ ω, f ω ≤ r+∑ j ∈ Finset.range T, w j*e j ω) : ∫ ω, f ω ∂ρ ≤ r := by
  have hterm : ∀ j ∈ Finset.range T, Integrable (fun ω => w j * e j ω) ρ :=
    fun j hj => (hei j (Finset.mem_range.mp hj)).const_mul _
  have hi := integrable_finset_sum _ hterm
  apply (integral_mono hf ((integrable_const r).add hi) h).trans
  change (∫ ω, r+∑ j ∈ Finset.range T, w j*e j ω ∂ρ) ≤ r
  rw [integral_add (integrable_const r) hi, integral_finset_sum _ hterm]
  simp only [integral_const,measureReal_univ_eq_one,one_smul,add_le_iff_nonpos_right]
  apply Finset.sum_nonpos
  intro j hj
  rw [integral_const_mul]
  exact mul_nonpos_of_nonneg_of_nonpos (hw j (Finset.mem_range.mp hj)) (he j (Finset.mem_range.mp hj))

/-- On an arbitrary probability space the genuine conditional squared-error
budget implies L² reports and a terminal RMS guarantee, without postulating
finite squared report moments or excluding biased errors. -/
theorem rms_from_nonnegative_budget [FiniteDimensional ℝ V]
    (ρ : Measure Ω) [IsProbabilityMeasure ρ] (hist : ℕ → {m : MeasurableSpace Ω // m≤mΩ})
    (A : V →ₗ[ℝ] V) (T : ℕ) (δ η : ℝ) (c : ℕ → ℕ → ℝ) (q : ℕ → ℝ)
    (hnz : ∀ j < T, c j 0 ≠ 0 ∧ c j j ≠ 0) (hcert : Certificate A δ η c q T)
    (s z : V) (o : Ω → Reporter V) (hm : ∀ j < T, AEStronglyMeasurable (observed c s o j) ρ)
    (hbudget : ConditionalReportBudget ρ hist c A s z o T δ) :
    (∀ j < T, MemLp (observed c s o j) 2 ρ) ∧
      Integrable (fun ω => ‖output q s (run c s (o ω) T) T-z‖^2) ρ ∧
      ∫ ω, ‖output q s (run c s (o ω) T) T-z‖^2 ∂ρ ≤ η*‖s-z‖^2 := by
  let state := fun n ω => run c s (o ω) n
  let l := fun j => callDefect c A δ s z o j
  have hstep (j : ℕ) (hj : j < T) (hh : ∀ i, MemLp (fun ω => state j ω i) 2 ρ) :
      MemLp (observed c s o j) 2 ρ ∧ Integrable (l j) ρ ∧ ∫ ω, l j ω ∂ρ ≤ 0 := by
    have hu := prefix_L2 ρ (state j) (fun i => c j (i+1)) j hh
    have hquery : MemLp (fun ω => query c s j (state j ω)-z) 2 ρ :=
      ((memLp_const s).add (hu.const_smul _)).sub (memLp_const z)
    have hgrad : MemLp (gradientAt c A s z o j) 2 ρ := A.toContinuousLinearMap.comp_memLp' hquery
    apply moments_of_budget ρ δ _ _ (hm j hj) hgrad
    simpa only [Measure.restrict_univ] using hbudget j hj Set.univ MeasurableSet.univ
  have hstates (n : ℕ) (hn : n≤T) : ∀ i, MemLp (fun ω => state n ω i) 2 ρ := by
    induction n with
    | zero => intro i; exact memLp_const 0
    | succ n ih =>
      have prev := ih (by omega)
      have hrep := (hstep n hn prev).1
      intro i
      by_cases h : i=n
      · subst i
        change MemLp (fun ω => Function.update (state n ω) n
          ((c n n)⁻¹ • (c n 0 • observed c s o n ω - weightedPrefix (c n) (state n ω) n)) n) 2 ρ
        simp only [Function.update_self]
        exact ((hrep.const_smul _).sub (prefix_L2 ρ (state n) (c n) n prev)).const_smul _
      · change MemLp (fun ω => Function.update (state n ω) n _ i) 2 ρ
        simpa only [Function.update_of_ne h] using prev i
  have hc j (hj : j<T) := hstep j hj (hstates j hj.le)
  have hp := prefix_L2 ρ (state T) q T (hstates T le_rfl)
  have ho : MemLp (fun ω => output q s (state T ω) T - z) 2 ρ :=
    ((memLp_const s).add hp).sub (memLp_const z)
  have hoi := (memLp_two_iff_integrable_sq_norm ho.1).mp ho
  refine ⟨fun j hj => (hc j hj).1,hoi,?_⟩
  apply mean_from_certificate ρ _ _ T l (fun j => (c j 0)^2) hoi
    (fun j hj => (hc j hj).2.1) (fun j hj => (hc j hj).2.2) (fun _ _ => sq_nonneg _)
  intro ω
  rw [output, add_sub_right_comm]
  apply (hcert (s-z) (run c s (o ω) T)).trans
  apply le_of_eq
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  obtain ⟨ha,hc'⟩ := hnz j h
  rw [source_eq c s z (o ω) h ha, target_eq c s (o ω) h hc', defect_smul]
  rfl

end
end FiniteHorizon.Dynamic
