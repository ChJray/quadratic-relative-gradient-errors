import DynamicResistGame
import Mathlib.MeasureTheory.Integral.Prod

/-! Full-history randomized query policies, their actual transcripts on fixed
oracles, and their joint measurability in the hidden instance and private seed. -/
open scoped InnerProductSpace ENNReal
open MeasureTheory Set
namespace FiniteHorizon.Dynamic
noncomputable section
variable {V S Θ : Type} {T : ℕ} [MeasurableSpace S] [MeasurableSpace Θ]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

structure MeasurableFreePolicy (S V : Type) [MeasurableSpace S] [MeasurableSpace V] (T : ℕ) where
  rule : S → FreeRule V T
  ask_meas : ∀ j, Measurable (fun sh : S × (Fin j → V) => (rule sh.1).ask j sh.2)
  finish_meas : Measurable (fun sh : S × (Fin T → V) => (rule sh.1).finish sh.2)

/-- The actual history, with the first query also chosen freely. -/
def freeAnswers (a : FreeRule V T) (f : V→V) (j : ℕ) : V :=
  f (a.ask j (fun k => freeAnswers a f k.val))
termination_by j
decreasing_by exact k.isLt

def freeOutput (a : FreeRule V T) (f : V→V) : V :=
  a.finish (fun k => freeAnswers a f k.val)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem freeAnswers_joint (p : MeasurableFreePolicy S V T) (f : Θ → V → V)
    (hf : Measurable (fun z : Θ × V => f z.1 z.2)) (j : ℕ) :
    Measurable (fun z : Θ × S => freeAnswers (p.rule z.2) (f z.1) j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let old (z : Θ×S) (k : Fin j) := freeAnswers (p.rule z.2) (f z.1) k.val
    have h_old : Measurable old := measurable_pi_lambda _ (fun k => ih k.val k.isLt)
    let query (z : Θ×S) := (p.rule z.2).ask j (old z)
    have h_query : Measurable query := (p.ask_meas j).comp (measurable_snd.prodMk h_old)
    have eqn (z : Θ×S) : freeAnswers (p.rule z.2) (f z.1) j = f z.1 (query z) := by
      rw [freeAnswers]
    rw [show (fun z : Θ×S => freeAnswers (p.rule z.2) (f z.1) j) = _ from funext eqn]
    exact hf.comp (measurable_fst.prodMk h_query)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem freeOutput_joint (p : MeasurableFreePolicy S V T) (f : Θ → V → V)
    (hf : Measurable (fun z : Θ × V => f z.1 z.2)) :
    Measurable (fun z : Θ × S => freeOutput (p.rule z.2) (f z.1)) := by
  let old (z : Θ×S) (k : Fin T) := freeAnswers (p.rule z.2) (f z.1) k.val
  have h_old : Measurable old := measurable_pi_lambda _ (fun k => freeAnswers_joint p f hf k.val)
  exact p.finish_meas.comp (measurable_snd.prodMk h_old)

/-- Genuine fixed instances selected before private coins. -/
structure FixedOracle (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (μ L δ : ℝ) where
  A : Module.End ℝ V
  E : Module.End ℝ V
  v : V
  symmetric : A.IsSymmetric
  curvature : ∀ x, μ*‖x‖^2≤⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ≤L*‖x‖^2
  budget : ∀ x, ‖E x‖≤δ*‖x‖

def FixedOracle.report {μ L δ : ℝ} (I : FixedOracle V μ L δ) (x : V) : V :=
  (I.A+I.E.comp I.A) (I.v+x)

def FixedOracle.loss {μ L δ : ℝ} (I : FixedOracle V μ L δ) (a : FreeRule V T) : ℝ :=
  ‖I.v + freeOutput a I.report‖^2

def randomFreeFixed (T : ℕ) (μ L δ : ℝ) : Set ℝ :=
  {r | ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V], ∃ (S : Type) (_ : MeasurableSpace S) (ν : Measure S)
      (_ : IsProbabilityMeasure ν) (p : MeasurableFreePolicy S V T),
      ∀ I : FixedOracle V μ L δ, Integrable (fun s => I.loss (p.rule s)) ν ∧
          ∫ s,I.loss (p.rule s) ∂ν ≤ r*‖I.v‖^2}

def randomFreeSuccess (T : ℕ) (μ L δ target prob : ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V], ∃ (S : Type) (_ : MeasurableSpace S) (ν : Measure S)
      (_ : IsProbabilityMeasure ν) (p : MeasurableFreePolicy S V T),
      ∀ I : FixedOracle V μ L δ, prob ≤ ν.real {s | I.loss (p.rule s) ≤ target*‖I.v‖^2}

theorem fixedLoss_joint {μ L δ : ℝ} (p : MeasurableFreePolicy S V T) (I : Θ→FixedOracle V μ L δ)
    (hv : Measurable (fun t => (I t).v)) (hf : Measurable (fun z : Θ×V => (I z.1).report z.2)) :
    Measurable (fun z : Θ×S => (I z.1).loss (p.rule z.2)) := by
  let f : Θ → V → V := fun t => (I t).report
  have h := freeOutput_joint p f hf
  change Measurable (fun z : Θ×S => ‖(I z.1).v+freeOutput (p.rule z.2) (f z.1)‖^2)
  exact ((hv.comp measurable_fst).add h).norm.pow_const 2

/-- Fubini with bounded loss prevents integrability artifacts for methods
with heavy-tailed or unbounded free probes. -/
theorem distributional_fixed_lower {μ L δ r h : ℝ} (ρ : Measure Θ) [IsProbabilityMeasure ρ]
    (ν : Measure S) [IsProbabilityMeasure ν] (p : MeasurableFreePolicy S V T)
    (I : Θ→FixedOracle V μ L δ) (norm1 : ∀ θ, ‖(I θ).v‖^2=1)
    (hv : Measurable (fun t => (I t).v)) (hf : Measurable (fun z : Θ×V => (I z.1).report z.2))
    (lo : ∀ s, h ≤ ∫ θ, min 1 ((I θ).loss (p.rule s)) ∂ρ)
    (up : ∀ I : FixedOracle V μ L δ, Integrable (fun s => I.loss (p.rule s)) ν ∧
          ∫ s,I.loss (p.rule s) ∂ν ≤ r*‖I.v‖^2) : h≤r := by
  let g : Θ×S→ℝ := fun z => min 1 ((I z.1).loss (p.rule z.2))
  have hg : Measurable g := measurable_const.min (fixedLoss_joint p I hv hf)
  have bd (z : Θ×S) : ‖g z‖≤1 := by
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_left .. 
  have hG : Integrable g (ρ.prod ν) :=
    (integrable_const (1:ℝ)).mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall bd)
  have upper (θ : Θ) : ∫ s,g (θ,s) ∂ν ≤ r := by
    have hh : Integrable (fun s => g (θ,s)) ν := (integrable_const (1:ℝ)).mono'
      (hg.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall (fun s => bd (θ,s)))
    exact (integral_mono hh (up (I θ)).1 (fun s => min_le_right ..)).trans
      (by simpa [norm1 θ] using (up (I θ)).2)
  have L := integral_mono (integrable_const h) hG.swap.integral_prod_left lo
  have H := integral_mono hG.integral_prod_left (integrable_const r) upper
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    L.trans (((integral_prod_symm g hG).symm.trans (integral_prod g hG)).le.trans H)

/-- A uniformly positive success probability on every fixed instance is bounded
by the success probability on a randomized hard instance, with the same prior
for every realization of the algorithm's private coins. -/
theorem distributional_success_bound {μ L δ target prob b : ℝ}
    (ρ : Measure Θ) [IsProbabilityMeasure ρ] (ν : Measure S) [IsProbabilityMeasure ν]
    (p : MeasurableFreePolicy S V T) (I : Θ→FixedOracle V μ L δ)
    (norm1 : ∀ θ, ‖(I θ).v‖^2=1)
    (hv : Measurable (fun t => (I t).v)) (hf : Measurable (fun z : Θ×V => (I z.1).report z.2))
    (lo : ∀ I : FixedOracle V μ L δ, prob ≤ ν.real {s | I.loss (p.rule s) ≤ target*‖I.v‖^2})
    (up : ∀ s, ρ.real {θ | (I θ).loss (p.rule s) ≤ target} ≤ b) : prob ≤ b := by
  let E := {z : Θ×S | (I z.1).loss (p.rule z.2) ≤ target}
  have hE : MeasurableSet E := measurableSet_le (fixedLoss_joint p I hv hf) measurable_const
  let g : Θ×S→ℝ := E.indicator (fun _ => 1)
  have hg : Integrable g (ρ.prod ν) := (integrable_const (1:ℝ)).indicator hE
  have left (θ : Θ) : prob ≤ ∫ s, g (θ,s) ∂ν := by
    change prob ≤ ∫ s, ((Prod.mk θ ⁻¹' E).indicator (fun _ => (1:ℝ))) s ∂ν
    rw [integral_indicator_const (μ:=ν) (1:ℝ) (s:=Prod.mk θ ⁻¹' E) (hE.preimage (measurable_const.prodMk measurable_id)), smul_eq_mul,mul_one]
    simpa [E,Set.preimage,norm1 θ] using lo (I θ)
  have right (s : S) : ∫ θ, g (θ,s) ∂ρ ≤ b := by
    change (∫ θ, ((fun θ => (θ,s)) ⁻¹' E).indicator (fun _ => (1:ℝ)) θ ∂ρ) ≤ b
    rw [integral_indicator_const (μ:=ρ) (1:ℝ) (s:=(fun θ => (θ,s)) ⁻¹' E) (hE.preimage (measurable_id.prodMk measurable_const)), smul_eq_mul,mul_one]
    exact up s
  have A := integral_mono (integrable_const prob) hg.integral_prod_left left
  have B := integral_mono hg.swap.integral_prod_left (integrable_const b) right
  simpa only [integral_const,measureReal_univ_eq_one,one_smul] using
    A.trans (((integral_prod g hg).symm.trans (integral_prod_symm g hg)).le.trans B)

/-- The dimension-uniform expected-risk inequality after sending the replica
multiplicity through all positive integers. -/
theorem all_replicas_mean_limit {h r : ℝ} (J : ℕ)
    (H : ∀ M : ℕ, 0 < M → (1-(J:ℝ)/M)*h ≤ r) : h ≤ r := by
  by_contra! bad
  obtain ⟨M,hM⟩ := exists_nat_gt (max 0 ((J:ℝ)*h/(h-r)))
  have pos : (0:ℝ) < M := (le_max_left ..).trans_lt hM
  have hb := H M (by exact_mod_cast pos)
  have de : (J:ℝ)*h < M*(h-r) := (div_lt_iff₀ (sub_pos.mpr bad)).mp ((le_max_right ..).trans_lt hM)
  have eqn : (1-(J:ℝ)/M)*h = h - (J:ℝ)*h/M := by ring
  rw [eqn] at hb
  have lt : (J:ℝ)*h/M < h-r := (div_lt_iff₀ pos).mpr (by linarith)
  linarith

/-- The analogous dimension limit for success probability. -/
theorem all_replicas_success_limit {p c : ℝ} (J : ℕ) (hc : 0 < c)
    (H : ∀ M : ℕ, 0 < M → p ≤ ((J:ℝ)/M)/c) : p ≤ 0 := by
  by_contra! hp
  obtain ⟨M,hM⟩ := exists_nat_gt (max 0 ((J:ℝ)/(p*c)))
  have pos : (0:ℝ) < M := (le_max_left ..).trans_lt hM
  have hJ := (div_lt_iff₀ (mul_pos hp hc)).mp ((le_max_right ..).trans_lt hM)
  have hb := (le_div_iff₀ pos).mp ((le_div_iff₀ hc).mp (H M (by exact_mod_cast pos)))
  nlinarith

end
end FiniteHorizon.Dynamic
