import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SlaterGrid
open scoped BigOperators Matrix
open Matrix
/-- Two distinct curvatures and n distinct reporting eigenvalues shared by them.
All entries lie in the relative-error balls with strict slack. -/
theorem grid {μ L δ : ℝ} (hμ : 0<μ) (hL : μ<L) (hd : 0<δ) (n : ℕ) :
    ∃ l u : ℝ, ∃ z : Fin n → ℝ, μ<l ∧ l<u ∧ u<L ∧ Function.Injective z ∧
      (∀ i, (z i-l)^2<(δ*l)^2 ∧ (z i-u)^2<(δ*u)^2) := by
  let l := (μ+L)/2
  let h := min ((L-μ)/4) (δ*l/2)
  have ml : μ<l := by dsimp [l]; linarith
  have lp : 0<l := lt_trans hμ ml
  have hp : 0<h := lt_min (by linarith) (by positivity)
  have hL' : h ≤ (L-μ)/4 := min_le_left _ _
  have hd' : h ≤ δ*l/2 := min_le_right _ _
  let t := fun i : Fin n => (i.val:ℝ)/((n:ℝ)+1)
  have den : 0<(n:ℝ)+1 := by positivity
  have ht (i : Fin n) : 0 ≤ t i ∧ t i ≤ 1 := by
    constructor
    · exact div_nonneg (Nat.cast_nonneg _) den.le
    · apply (div_le_iff₀ den).2
      have e : (i.val:ℝ) < (n:ℝ) := by exact_mod_cast i.isLt
      linarith
  refine ⟨l,l+h, fun i => l+h*t i,ml,by linarith,?_,?_,?_⟩
  · dsimp [l] at *; linarith
  · intro i j eq
    have eq' : t i=t j := by
      exact mul_left_cancel₀ hp.ne' (add_left_cancel eq)
    have e : (i.val : ℝ)=(j.val : ℝ) := (div_left_inj' den.ne').1 eq'
    exact Fin.ext (by exact_mod_cast e)
  · intro i
    have he := mul_le_mul_of_nonneg_left (ht i).2 hp.le
    have he' := mul_nonneg hp.le (ht i).1
    have hprod := mul_pos hd hp
    constructor
    · have h₁ : -(δ*l) < (l+h*t i)-l := by nlinarith [mul_pos hd lp]
      have h₂ : (l+h*t i)-l < δ*l := by nlinarith [mul_pos hd lp]
      nlinarith only [mul_pos (sub_pos.mpr h₂) (show 0 < ((l+h*t i)-l)+δ*l by linarith)]
    · have h₁ : -(δ*(l+h)) < (l+h*t i)-(l+h) := by nlinarith [mul_pos hd lp]
      have h₂ : (l+h*t i)-(l+h) < δ*(l+h) := by nlinarith [mul_pos hd lp]
      nlinarith only [mul_pos (sub_pos.mpr h₂) (show 0 < ((l+h*t i)-(l+h))+δ*(l+h) by linarith)]

noncomputable def values {n} (z p : Fin n → ℝ) := (vandermonde z) *ᵥ p

theorem values_injective {n} {z : Fin n → ℝ} (hz : Function.Injective z) :
    Function.Injective (values z) := by
  apply Matrix.mulVec_injective_iff_isUnit.2
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hz))

private theorem sum_sq_weight {n} {w v : Fin n → ℝ}
    (hw : ∀ i, 0<w i) (hv : v≠0) : 0<∑ i, w i*(v i)^2 := by
  obtain ⟨i,hi⟩ : ∃ i, v i≠0 := by
    by_contra! hn
    exact hv (funext hn)
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i).le (sq_nonneg _))
    ⟨i,Finset.mem_univ _,mul_pos (hw i) (sq_pos_of_ne_zero hi)⟩

private theorem values_ne {n} {z p : Fin n → ℝ} (hz : Function.Injective z) (hp : p≠0) :
    values z p ≠ 0 := by
  intro eq
  exact hp (values_injective hz (eq.trans (by simp [values])))

/-- The four strict quadratic forms of the primal Slater point in polynomial
coordinates. Common positive scaling normalizes the initial zero-th moment.
The fourth inequality is actually proved for every nonzero vector of sampled
call-polynomial values, hence also for polynomials of degree < T. -/
theorem strict_forms {n} {μ L δ l u : ℝ} {z : Fin n → ℝ} (hμ : μ<l) (hlu : l<u)
    (hL : u<L) (hz : Function.Injective z)
    (herr : ∀ i, (z i-l)^2<(δ*l)^2 ∧ (z i-u)^2<(δ*u)^2) :
    (∀ p : Fin n → ℝ, p≠0 → 0<∑ i, (values z p i)^2) ∧
    (∀ p q : Fin n → ℝ, (p≠0 ∨ q≠0) → 0<∑ i,
      ((values z p i+l*values z q i)^2 + (values z p i+u*values z q i)^2)) ∧
    (∀ p : Fin n → ℝ, p≠0 → 0<∑ i,
      ((L-l)*(l-μ)+(L-u)*(u-μ))*(values z p i)^2) ∧
    (∀ a : Fin n → ℝ, a≠0 → 0<∑ i,
      (((δ*l)^2-(z i-l)^2)+((δ*u)^2-(z i-u)^2))*(a i)^2) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro p hp
    simpa using sum_sq_weight (w:=fun _ : Fin n => (1:ℝ)) (fun _ => zero_lt_one)
      (values_ne hz hp)
  · intro p q h
    apply Finset.sum_pos' (fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
    by_contra! hn
    have van i : values z p i=0 ∧ values z q i=0 := by
      have hh := hn i (Finset.mem_univ i)
      have hl : values z p i+l*values z q i = 0 := by nlinarith [sq_nonneg (values z p i+u*values z q i)]
      have hu : values z p i+u*values z q i = 0 := by nlinarith [sq_nonneg (values z p i+l*values z q i)]
      have e : (u-l)*values z q i=0 := by linarith only [hl,hu]
      have eq := (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr hlu.ne')
      exact ⟨by simpa [eq] using hl,eq⟩
    rcases h with hp|hq
    · exact values_ne hz hp (funext fun i => (van i).1)
    · exact values_ne hz hq (funext fun i => (van i).2)
  · intro p hp
    apply sum_sq_weight _ (values_ne hz hp)
    intro i
    exact add_pos (mul_pos (sub_pos.mpr (lt_trans hlu hL)) (sub_pos.mpr hμ))
      (mul_pos (sub_pos.mpr hL) (sub_pos.mpr (lt_trans hμ hlu)))
  · intro a ha
    exact sum_sq_weight (fun i => add_pos (sub_pos.mpr (herr i).1) (sub_pos.mpr (herr i).2)) ha
end SlaterGrid
