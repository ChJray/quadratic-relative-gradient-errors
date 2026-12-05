import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Physical implementation of the finite-horizon dual in the monomial basis.
`c j i` is entry `i` of factor column `j`. Offset slot `i` represents the
coefficient state of degree `i+1`. The physical iteration does not use the
minimizer. All real-valued performance claims concern squared norms. -/

open scoped BigOperators

namespace FiniteHorizon.Dynamic

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Weighted weightedPrefix. Values after the weightedPrefix play no role. -/
def weightedPrefix (w : ℕ → ℝ) (x : ℕ → V) (n : ℕ) : V :=
  ∑ i ∈ Finset.range n, w i • x i

theorem prefix_congr (w : ℕ → ℝ) {x y : ℕ → V} {n : ℕ}
    (h : ∀ i < n, x i = y i) : weightedPrefix w x n = weightedPrefix w y n := by
  apply Finset.sum_congr rfl
  intro i hi
  rw [h i (Finset.mem_range.mp hi)]

/-- Oracle receives previous offsets, the call index, and the physical query. -/
abbrev Reporter (V : Type*) := ℕ → (ℕ → V) → V → V

def query (c : ℕ → ℕ → ℝ) (start : V) (j : ℕ) (x : ℕ → V) : V :=
  start + (c j 0)⁻¹ • weightedPrefix (fun i => c j (i+1)) x j

/-- One new oracle call per recursive step. Previously computed slots are preserved. -/
def run (c : ℕ → ℕ → ℝ) (start : V) (oracle : Reporter V) : ℕ → (ℕ → V)
  | 0 => fun _ => 0
  | j+1 =>
    let x := run c start oracle j
    let d := oracle j x (query c start j x)
    Function.update x j ((c j j)⁻¹ • (c j 0 • d - weightedPrefix (c j) x j))

theorem run_stable (c : ℕ → ℕ → ℝ) (s : V) (o : Reporter V)
    {n m i : ℕ} (hnm : n ≤ m) (hi : i < n) : run c s o m i = run c s o n i := by
  induction m with
  | zero =>
    have h : n = 0 := by omega
    subst n
    rfl
  | succ m ih =>
    by_cases h : n = m+1
    · subst n
      rfl
    · have hn : n ≤ m := by omega
      have hne : i ≠ m := by omega
      simpa only [run, Function.update_of_ne hne] using ih hn

/-- Unnormalized input and output of a factor column in displacement coordinates. -/
def source (c : ℕ → ℕ → ℝ) (v : V) (x : ℕ → V) (j : ℕ) : V :=
  c j 0 • v + weightedPrefix (fun i => c j (i+1)) x j

def target (c : ℕ → ℕ → ℝ) (x : ℕ → V) (j : ℕ) : V :=
  weightedPrefix (c j) x j + c j j • x j

theorem source_eq (c : ℕ → ℕ → ℝ) (s z : V) (o : Reporter V)
    {j T : ℕ} (hj : j < T) (ha : c j 0 ≠ 0) :
    source c (s-z) (run c s o T) j =
      c j 0 • (query c s j (run c s o j) - z) := by
  rw [source, prefix_congr _ (fun i hi => run_stable c s o (Nat.le_of_lt hj) hi)]
  rw [query, add_sub_right_comm, smul_add, smul_inv_smul₀ ha]

theorem target_eq (c : ℕ → ℕ → ℝ) (s : V) (o : Reporter V)
    {j T : ℕ} (hj : j < T) (hc : c j j ≠ 0) :
    target c (run c s o T) j =
      c j 0 • o j (run c s o j) (query c s j (run c s o j)) := by
  rw [target, prefix_congr _ (fun i hi => run_stable c s o (Nat.le_of_lt hj) hi),
    run_stable c s o (n := j+1) hj (Nat.lt_succ_self j)]
  simp only [run, Function.update_self, smul_inv_smul₀ hc, add_sub_cancel]

/-- Gram form evaluated on one factor column of the relative-error constraint. -/
def defect (A : V →ₗ[ℝ] V) (δ : ℝ) (u w : V) : ℝ :=
  ‖w - A u‖ ^ 2 - δ^2 * ‖A u‖ ^ 2

theorem defect_smul (A : V →ₗ[ℝ] V) (δ a : ℝ) (u w : V) :
    defect A δ (a • u) (a • w) = a^2 * defect A δ u w := by
  simp only [defect, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- A normalized terminal polynomial has constant coefficient one. -/
def output (q : ℕ → ℝ) (s : V) (x : ℕ → V) (T : ℕ) : V :=
  s + weightedPrefix q x T

/-- This global quadratic inequality is imposed on *all* formal states, including
infeasible ones. Its existence at the SDP value is a separate conic duality theorem. -/
def Certificate (A : V →ₗ[ℝ] V) (δ η : ℝ) (c : ℕ → ℕ → ℝ) (q : ℕ → ℝ) (T : ℕ) : Prop :=
  ∀ (v : V) (x : ℕ → V), ‖v + weightedPrefix q x T‖^2 ≤
    η * ‖v‖^2 + ∑ j ∈ Finset.range T, defect A δ (source c v x j) (target c x j)

/-- Exact physical soundness at any horizon against pathwise adaptive reports.
Only reports on the actually queried points must obey the error inequality. -/
theorem dynamic_sound (A : V →ₗ[ℝ] V) (δ η : ℝ) (c : ℕ → ℕ → ℝ)
    (q : ℕ → ℝ) (T : ℕ) (s z : V) (o : Reporter V)
    (hnz : ∀ j < T, c j 0 ≠ 0 ∧ c j j ≠ 0)
    (hdual : Certificate A δ η c q T)
    (horacle : ∀ j < T, let x := run c s o j; let u := query c s j x
      ‖o j x u - A (u-z)‖^2 ≤ δ^2 * ‖A (u-z)‖^2) :
    ‖output q s (run c s o T) T - z‖^2 ≤ η * ‖s-z‖^2 := by
  have hsum : (∑ j ∈ Finset.range T,
      defect A δ (source c (s-z) (run c s o T) j) (target c (run c s o T) j)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    have h := Finset.mem_range.mp hj
    obtain ⟨ha, hc⟩ := hnz j h
    rw [source_eq c s z o h ha, target_eq c s o h hc, defect_smul]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (sub_nonpos.mpr (horacle j h))
  rw [output, add_sub_right_comm]
  exact (hdual (s-z) (run c s o T)).trans (add_le_of_nonpos_right hsum)

/-- Powers of a fixed report map applied to the initial displacement. -/
def powers (B : V →ₗ[ℝ] V) (v : V) : ℕ → V
  | 0 => v
  | k+1 => B (powers B v k)

def fixed (B : V →ₗ[ℝ] V) (z : V) : Reporter V := fun _ _ u => B (u-z)

private theorem shift_identity (w : ℕ → ℝ) (y : ℕ → V) (j : ℕ) :
    weightedPrefix w y j + w j • y j = w 0 • y 0 + weightedPrefix (fun i => w (i+1)) (fun i => y (i+1)) j := by
  simp only [weightedPrefix, ← Finset.sum_range_succ]
  rw [Finset.sum_range_succ']
  exact add_comm _ _

/-- Under a fixed report every virtual state is the advertised monomial. -/
theorem fixed_states (B : V →ₗ[ℝ] V) (c : ℕ → ℕ → ℝ) (s z : V) (T : ℕ)
    (hnz : ∀ j < T, c j 0 ≠ 0 ∧ c j j ≠ 0) :
    ∀ i < T, run c s (fixed B z) T i = powers B (s-z) (i+1) := by
  induction T with
  | zero => omega
  | succ j ih =>
    have hprev := ih (fun k hk => hnz k (by omega))
    obtain ⟨ha, hc⟩ := hnz j (by omega)
    intro i hi
    by_cases hij : i = j
    · subst i
      let x := run c s (fixed B z) (j+1)
      let p := powers B (s-z)
      have hex : ∀ k < j, x k = p (k+1) := fun k hk =>
        (run_stable c s (fixed B z) (Nat.le_succ j) hk).trans (hprev k hk)
      have hmap : target c x j = B (source c (s-z) x j) := by
        rw [show x = run c s (fixed B z) (j+1) from rfl,
            source_eq c s z _ (Nat.lt_succ_self j) ha,
            target_eq c s _ (Nat.lt_succ_self j) hc, map_smul]
        rfl
      have hpow : weightedPrefix (c j) (fun k => p (k+1)) j + c j j • p (j+1) =
          c j 0 • p 1 + weightedPrefix (fun k => c j (k+1)) (fun k => p (k+2)) j :=
        shift_identity (c j) (fun k => p (k+1)) j
      change weightedPrefix (c j) x j + c j j • x j =
        B (c j 0 • (s-z) + weightedPrefix (fun k => c j (k+1)) x j) at hmap
      rw [prefix_congr (c j) hex, prefix_congr (fun k => c j (k+1)) hex,
        map_add, map_smul] at hmap
      simp only [weightedPrefix, map_sum, map_smul] at hmap hpow
      change _ = c j 0 • p 1 + ∑ k ∈ Finset.range j, c j (k+1) • p (k+2) at hmap
      have heq := add_left_cancel (hmap.trans hpow.symm)
      simpa only [inv_smul_smul₀ hc] using congrArg (fun u : V => (c j j)⁻¹ • u) heq
    · have hij' : i < j := by omega
      exact (run_stable c s (fixed B z) (Nat.le_succ j) hij').trans (hprev i hij')

theorem fixed_output (B : V →ₗ[ℝ] V) (c : ℕ → ℕ → ℝ) (q : ℕ → ℝ)
    (s z : V) (T : ℕ) (hnz : ∀ j < T, c j 0 ≠ 0 ∧ c j j ≠ 0) :
    output q s (run c s (fixed B z) T) T - z =
      (s-z) + ∑ i ∈ Finset.range T, q i • powers B (s-z) (i+1) := by
  rw [output, add_sub_right_comm, prefix_congr q (fixed_states B c s z T hnz)]
  rfl

/-- The rank-one PSD lower bound is equivalent to a loss bound on all normalized
coefficient vectors, even when the Gram form is singular. -/
theorem normalized_lower_iff {W : Type*} [AddCommGroup W] [Module ℝ W]
    (b : W →ₗ[ℝ] ℝ) (Y : W →ₗ[ℝ] V) (h : ℝ) :
    (∀ q, b q = 1 → h ≤ ‖Y q‖^2) ↔ ∀ q, h * (b q)^2 ≤ ‖Y q‖^2 := by
  constructor
  · intro hn q
    by_cases hb : b q = 0
    · simp [hb]
    · let r := (b q)⁻¹ • q
      have hr : b r = 1 := by simp [r, hb]
      have hqr : q = b q • r := (smul_inv_smul₀ hb q).symm
      have hnorm : ‖Y q‖^2 = (b q)^2 * ‖Y r‖^2 := by
        calc
          ‖Y q‖^2 = ‖Y (b q • r)‖^2 := congrArg (fun w => ‖Y w‖^2) hqr
          _ = _ := by simp [norm_smul, mul_pow]
      rw [hnorm, mul_comm h]
      exact mul_le_mul_of_nonneg_left (hn r hr) (sq_nonneg _)
  · intro hu q hq
    simpa [hq] using hu q

end

end FiniteHorizon.Dynamic
