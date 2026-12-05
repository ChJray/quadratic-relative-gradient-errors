import Dynamic
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! A finite-dimensional spectral certificate in the *actual report coordinates*
implies a dimension-uniform physical algorithm bound for changing errors. -/

open scoped BigOperators InnerProductSpace

namespace FiniteHorizon.Dynamic

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def PhysicalScalar (T : ℕ) (μ L δ η : ℝ) (W : ℕ → ℕ → ℝ)
    (q weight : ℕ → ℝ) : Prop :=
  ∀ z : ℝ, μ ≤ z → z ≤ L → ∀ (v : ℝ) (d : ℕ → ℝ),
    (v + weightedPrefix q d T)^2 ≤ η*v^2 +
      ∑ j ∈ Finset.range T, weight j *
        ((d j - z*(v + weightedPrefix (W j) d j))^2 -
          δ^2*(z*(v + weightedPrefix (W j) d j))^2)

theorem map_weightedPrefix {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] (f : X →ₗ[ℝ] Y) (q : ℕ → ℝ) (d : ℕ → X)
    (n : ℕ) : f (weightedPrefix q d n) = weightedPrefix q (fun i => f (d i)) n := by
  simp [weightedPrefix]

/-- Summing the scalar certificate in an orthonormal eigenbasis works for
arbitrary report vectors, before any oracle constraints are imposed. -/
theorem physical_spectral_lift [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V)
    (T : ℕ) (μ L δ η : ℝ) (W : ℕ → ℕ → ℝ) (q weight : ℕ → ℝ)
    (hs : A.IsSymmetric)
    (hb : ∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2)
    (hscalar : PhysicalScalar T μ L δ η W q weight) (v : V) (d : ℕ → V) :
    ‖v + weightedPrefix q d T‖^2 ≤ η*‖v‖^2 +
      ∑ j ∈ Finset.range T, weight j * defect A δ (v + weightedPrefix (W j) d j) (d j) := by
  let n := Module.finrank ℝ V
  let b := hs.eigenvectorBasis (n := n) rfl
  let lam := hs.eigenvalues (n := n) rfl
  let coord := fun i : Fin n => innerₗ V (b i)
  have heig : ∀ i, A (b i) = lam i • b i := hs.apply_eigenvectorBasis rfl
  have hlam : ∀ i, μ ≤ lam i ∧ lam i ≤ L := by
    intro i
    have ht := hb (b i)
    rw [heig, real_inner_smul_right, real_inner_self_eq_norm_sq, b.orthonormal.norm_eq_one] at ht
    simpa using ht
  have hdiag : ∀ i x, coord i (A x) = lam i * coord i x := by
    intro i x
    change ⟪b i, A x⟫_ℝ = lam i * ⟪b i, x⟫_ℝ
    rw [← hs, heig, real_inner_smul_left]
  have hparse : ∀ x : V, ∑ i, (coord i x)^2 = ‖x‖^2 := b.sum_sq_inner_right
  let u := fun j => v + weightedPrefix (W j) d j
  have hp : ∀ i : Fin n, (coord i (v + weightedPrefix q d T))^2 ≤ η*(coord i v)^2 +
      ∑ j ∈ Finset.range T, weight j * ((coord i (d j - A (u j)))^2 - δ^2*(coord i (A (u j)))^2) := by
    intro i
    simp only [map_sub, hdiag]
    simpa only [u, map_add, map_weightedPrefix] using
      hscalar (lam i) (hlam i).1 (hlam i).2 (coord i v) (fun j => coord i (d j))
  calc
    _ = ∑ i, (coord i (v + weightedPrefix q d T))^2 := (hparse _).symm
    _ ≤ _ := Finset.sum_le_sum (fun i _ => hp i)
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hparse, Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, hparse, hparse]
      rfl

/-- The state updated here stores the actual answers, one new answer per call. -/
def physicalRun (W : ℕ → ℕ → ℝ) (s : V) (o : Reporter V) : ℕ → ℕ → V
  | 0 => fun _ => 0
  | j+1 =>
    let d := physicalRun W s o j
    Function.update d j (o j d (s + weightedPrefix (W j) d j))

theorem physical_stable (W : ℕ → ℕ → ℝ) (s : V) (o : Reporter V)
    {i k n : ℕ} (hk : k ≤ n) (hi : i < k) :
    physicalRun W s o n i = physicalRun W s o k i := by
  induction n with
  | zero =>
    have h : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    by_cases h : k = n+1
    · subst k
      rfl
    · have hle : k ≤ n := by omega
      have hne : i ≠ n := by omega
      simpa only [physicalRun, Function.update_of_ne hne] using ih hle

/-- The exact scalar sign certificate gives a squared Euclidean guarantee for
this T-report method in every finite dimension, for any changing admissible reports. -/
theorem physical_dynamic_bound [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] V)
    (T : ℕ) (μ L δ η : ℝ) (W : ℕ → ℕ → ℝ) (q weight : ℕ → ℝ)
    (hs : A.IsSymmetric) (hb : ∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2)
    (hweight : ∀ j < T, 0 ≤ weight j) (hscalar : PhysicalScalar T μ L δ η W q weight)
    (s z : V) (o : Reporter V)
    (horacle : ∀ j < T, let d := physicalRun W s o j; let x := s + weightedPrefix (W j) d j
      ‖o j d x - A (x-z)‖^2 ≤ δ^2 * ‖A (x-z)‖^2) :
    ‖s + weightedPrefix q (physicalRun W s o T) T - z‖^2 ≤ η*‖s-z‖^2 := by
  have hh := physical_spectral_lift A T μ L δ η W q weight hs hb hscalar (s-z) (physicalRun W s o T)
  rw [add_sub_right_comm]
  apply hh.trans (add_le_of_nonpos_right ?_)
  apply Finset.sum_nonpos
  intro j hj
  have h := Finset.mem_range.mp hj
  apply mul_nonpos_of_nonneg_of_nonpos (hweight j h)
  rw [prefix_congr _ (fun i hi => physical_stable W s o h.le hi),
    physical_stable W s o (k := j+1) h (Nat.lt_succ_self j)]
  simp only [physicalRun, Function.update_self, defect, sub_nonpos]
  simpa only [add_sub_right_comm] using horacle j h

end

end FiniteHorizon.Dynamic
