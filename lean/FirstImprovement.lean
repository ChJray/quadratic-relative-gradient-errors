import CertNine
import CertTen

/-! First strictly improving budget at κ=256, δ=1/2 for arbitrary adaptive
deterministic span methods, over the class of real finite-dimensional spaces. -/
namespace ICML.FirstImprovement
open ICML.Plateau FiniteHorizon.Dynamic
open scoped BigOperators InnerProductSpace

structure Rule (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] (T : ℕ) where
  ask : (j : ℕ) → (Fin j → V) → V
  finish : (Fin T → V) → V
  ask_mem : ∀ (j : ℕ) (d : ℕ → V), ask j (fun i => d i.val) ∈ replies d j
  finish_mem : ∀ d : ℕ → V, finish (fun i => d i.val) ∈ replies d T

/-- The method observes only previous reports, never the unknown displacement
v or the oracle's Hessian. It must work on every legal transcript. -/
def Improves (T : ℕ) : Prop :=
  ∃ η : ℝ, η<1 ∧ ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V], ∃ rule : Rule V T,
    ∀ (A : V →ₗ[ℝ] V) (v : V) (d : ℕ → V), A.IsSymmetric →
    (∀ x, (1/256:ℝ)*‖x‖^2 ≤ inner ℝ x (A x) ∧ inner ℝ x (A x) ≤ ‖x‖^2) →
    (∀ j<T, let g := A (v + rule.ask j (fun i => d i.val))
      ‖d j - g‖^2 ≤ (1/2:ℝ)^2*‖g‖^2) →
    ‖v + rule.finish (fun i => d i.val)‖^2 ≤ η*‖v‖^2

private def fill {V : Type} [Zero V] {n : ℕ} (d : Fin n → V) (i : ℕ) : V :=
  if h : i<n then d ⟨i,h⟩ else 0

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
private theorem filled (w : ℕ → ℝ) (d : ℕ → V) (n : ℕ) :
    weightedPrefix w (fill (n:=n) (fun i => d i.val)) n=weightedPrefix w d n :=
  prefix_congr w (fun i hi => by simp [fill,hi])

private theorem prefix_mem (w : ℕ → ℝ) (d : ℕ → V) (n : ℕ) :
    weightedPrefix w d n ∈ replies d n := by
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, Finset.mem_range.mp hi, rfl⟩)

open ICML.Cert.Physical.K256 in
theorem ten_improves : Improves 10 := by
  refine ⟨factor,factor_strict.2,?_⟩
  intro U _ _ _
  let rule : Rule U 10 :=
    { ask := fun j x => weightedPrefix (W j) (fill x) j
      finish := fun x => weightedPrefix outputWeight (fill x) 10
      ask_mem := fun j d => (filled (W j) d j) ▸ prefix_mem (W j) d j
      finish_mem := fun d => (filled outputWeight d 10) ▸ prefix_mem outputWeight d 10 }
  refine ⟨rule,?_⟩
  intro A v d hs hb he
  have upper := physical_spectral_lift A 10 (1/256) 1 (1/2) factor W outputWeight
    supplyWeight hs (by simpa using hb) scalar_guarantee v d
  have sumle : (∑ j ∈ Finset.range 10, supplyWeight j *
      (‖d j-A (v+weightedPrefix (W j) d j)‖^2 -
       (1/2:ℝ)^2*‖A (v+weightedPrefix (W j) d j)‖^2)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    apply mul_nonpos_of_nonneg_of_nonpos (supply_nonneg j (Finset.mem_range.mp hj))
    apply sub_nonpos.mpr
    simpa only [rule,filled] using he j (Finset.mem_range.mp hj)
  simpa only [rule,filled] using (le_trans upper (add_le_of_nonpos_right sumle))

private def fixedTranscript {T : ℕ} (rule : Rule V T) (B : V →ₗ[ℝ] V) (v : V) (n : ℕ) : V :=
  B (v+rule.ask n (fun i => fixedTranscript rule B v i.val))
termination_by n
decreasing_by exact i.isLt

theorem no_improvement_through_nine (T : ℕ) (hT : T≤9) : ¬ Improves T := by
  rintro ⟨η,hη,hmethod⟩
  obtain ⟨A,E,v,ha,hb,he,hv,hard⟩ := ICML.Cert.K256.nine_calls_stagnate
  obtain ⟨rule,guar⟩ := hmethod (EuclideanSpace ℝ (Fin 10 ⊕ Fin 10))
  let B := A+E.comp A
  let d := fixedTranscript rule B v
  let q := fun i => rule.ask i (fun j => d j.val)
  have ans (i : ℕ) : d i = B (v+q i) := by
    change fixedTranscript rule B v i = _
    rw [fixedTranscript]
  have loss := (hard T hT q d (fun i _ => rule.ask_mem i d) (fun i _ => ans i)).2
    (show ‖v+rule.finish (fun i => d i.val)‖ ∈
        {b : ℝ | ∃ x ∈ replies d T, b=‖v+x‖} from ⟨_,rule.finish_mem d,rfl⟩)
  have bound := guar A v d ha hb (by
    intro j _
    have e := he (A (v+q j))
    have sqe := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))).2 e
    dsimp only
    change ‖d j - A (v+q j)‖^2 ≤ _
    rw [ans,show B (v+q j) = A (v+q j)+E (A (v+q j)) by rfl,add_sub_cancel_left]
    simpa only [mul_pow] using sqe)
  rw [hv,one_pow,mul_one] at bound
  nlinarith [sq_nonneg (‖v+rule.finish (fun i => d i.val)‖-1)]

theorem first_improving_budget : IsLeast {T | Improves T} 10 := by
  refine ⟨ten_improves,?_⟩
  intro T h
  by_contra! lt
  exact no_improvement_through_nine T (by omega) h
end ICML.FirstImprovement
