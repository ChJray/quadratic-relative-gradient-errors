import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic.Linarith

/-! The algebraic implication in Theorem 3. All queries and the return may
choose their real span coefficients after seeing the available replies. -/

namespace ICML.Plateau

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The positive powers through the indicated query budget. -/
def krylov (B : V →ₗ[ℝ] V) (v : V) (T : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ {x | ∃ j : ℕ, 0 < j ∧ j ≤ T ∧ x = (B ^ j) v}

/-- Span of the first t answers, numbered 0 through t-1. -/
def replies (d : ℕ → V) (t : ℕ) : Submodule ℝ V :=
  Submodule.span ℝ {x | ∃ i < t, x = d i}

theorem krylov_mono (B : V →ₗ[ℝ] V) (v : V) {s t : ℕ} (hst : s ≤ t) :
    krylov B v s ≤ krylov B v t := by
  apply Submodule.span_mono
  rintro x ⟨j, hj, hjs, hx⟩
  exact ⟨j, hj, hjs.trans hst, hx⟩

theorem apply_mem_next (B : V →ₗ[ℝ] V) (v : V) (t : ℕ) {x : V}
    (hx : x ∈ krylov B v t) : B x ∈ krylov B v (t+1) := by
  have h : krylov B v t ≤ (krylov B v (t+1)).comap B := by
    apply Submodule.span_le.mpr
    rintro y ⟨j, hj, hjt, rfl⟩
    apply Submodule.subset_span
    refine ⟨j+1, Nat.zero_lt_succ _, Nat.succ_le_succ hjt, ?_⟩
    rw [pow_succ']
    rfl
  exact h hx

/-- Every actual fixed-oracle transcript satisfying the historical span rule is
contained in the corresponding Krylov spaces. The initial displacement is v;
query displacements are v+q i, where q i is an affine offset from the start. -/
theorem adaptive_replies_le_krylov (B : V →ₗ[ℝ] V) (v : V)
    (q d : ℕ → V) (T : ℕ)
    (query : ∀ i < T, q i ∈ replies d i)
    (answer : ∀ i < T, d i = B (v + q i)) : replies d T ≤ krylov B v T := by
  have ind : ∀ t ≤ T, replies d t ≤ krylov B v t := by
    intro t
    induction t with
    | zero =>
      intro _
      apply Submodule.span_le.mpr
      rintro x ⟨i, hi, _⟩
      exact (Nat.not_lt_zero _ hi).elim
    | succ t ih =>
      intro hT
      have ht : t < T := hT
      have old := ih (Nat.le_of_lt ht)
      apply Submodule.span_le.mpr
      rintro x ⟨i, hi, rfl⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | heq
      · exact krylov_mono B v (Nat.le_succ _) (old (Submodule.subset_span ⟨i, hi, rfl⟩))
      · subst i
        rw [answer t ht, map_add]
        apply Submodule.add_mem
        · apply Submodule.subset_span
          exact ⟨1, by decide, Nat.succ_le_succ (Nat.zero_le _), by simp⟩
        · exact apply_mem_next B v t (old (query t ht))
  exact ind T le_rfl

theorem orthogonal_krylov (B : V →ₗ[ℝ] V) (v : V) (T : ℕ)
    (moments : ∀ j, 0 < j → j ≤ T → inner ℝ v ((B ^ j) v) = 0)
    {x : V} (hx : x ∈ krylov B v T) : inner ℝ v x = 0 := by
  apply Submodule.span_induction (p := fun y _ => inner ℝ v y = 0) _ _ _ _ hx
  · rintro y ⟨j, hj, hjT, rfl⟩
    exact moments j hj hjT
  · simp
  · intro x y _ _ h₁ h₂
    simp [inner_add_right, h₁, h₂]
  · intro a x _ h
    simp [inner_smul_right, h]

/-- The optimum over all Krylov offsets is attained, exactly at the initial
distance. This includes zero moments at all degrees covered by the budget. -/
theorem exact_krylov_distance (B : V →ₗ[ℝ] V) (v : V) (T : ℕ)
    (moments : ∀ j, 0 < j → j ≤ T → inner ℝ v ((B ^ j) v) = 0) :
    IsLeast {r : ℝ | ∃ x ∈ krylov B v T, r = ‖v + x‖} ‖v‖ := by
  refine ⟨⟨0, (krylov B v T).zero_mem, by simp⟩, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real (orthogonal_krylov B v T moments hx)
  nlinarith [norm_nonneg v, norm_nonneg (v + x), sq_nonneg ‖x‖]

theorem adaptive_span_distance (B : V →ₗ[ℝ] V) (v : V) (q d : ℕ → V)
    (T : ℕ) (query : ∀ i < T, q i ∈ replies d i)
    (answer : ∀ i < T, d i = B (v + q i))
    (moments : ∀ j, 0 < j → j ≤ T → inner ℝ v ((B ^ j) v) = 0)
    {out : V} (return_rule : out ∈ replies d T) : ‖v‖ ≤ ‖v + out‖ :=
  (exact_krylov_distance B v T moments).2
    ⟨out, adaptive_replies_le_krylov B v q d T query answer return_rule, rfl⟩

end ICML.Plateau
