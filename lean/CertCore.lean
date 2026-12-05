import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace ICML.Cert

/-- Dense integer numerators, with row and column numbers starting at zero. -/
abbrev Mat := Array (Array Int)

def entry (a : Mat) (i j : Nat) : Int := (a[i]?.getD #[])[j]?.getD 0
def build (n m : Nat) (f : Nat → Nat → Int) : Mat :=
  (Array.range n).map fun i => (Array.range m).map (f i)

def qform {n : Nat} (a : Fin n → Fin n → ℝ) (v : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, a i j * v i * v j

def asReal (a : Mat) (i j : Fin n) : ℝ := (entry a i.val j.val : ℝ)

def Nonneg (n : Nat) (a : Mat) : Prop := ∀ v, 0 ≤ qform (asReal (n := n) a) v

/-- Every division is accompanied by an exact multiplied-out identity. -/
def eliminate (n : Nat) (a : Mat) (prev : Int) : Mat :=
  build n n fun i j => (entry a 0 0 * entry a (i+1) (j+1) -
    entry a 0 (i+1) * entry a 0 (j+1)) / prev

def pivots : (n : Nat) → Mat → Int → Bool
  | 0, _, _ => true
  | n+1, a, prev =>
    let b := eliminate n a prev
    decide (0 < entry a 0 0 ∧ 0 < prev ∧
      (∀ i : Fin n, entry a 0 (i.val+1) = entry a (i.val+1) 0) ∧
      (∀ i j : Fin n, prev * entry b i.val j.val =
       entry a 0 0 * entry a (i.val+1) (j.val+1) -
       entry a 0 (i.val+1) * entry a 0 (j.val+1))) && pivots n b (entry a 0 0)

private theorem schur {n : Nat} (a : Fin (n+1) → Fin (n+1) → ℝ)
    (b : Fin n → Fin n → ℝ) (s : ℝ)
    (hp : 0 < a 0 0) (hs : 0 < s)
    (row : ∀ i : Fin n, a 0 i.succ = a i.succ 0)
    (hb : ∀ i j : Fin n, s * b i j =
      a 0 0 * a i.succ j.succ - a 0 i.succ * a 0 j.succ)
    (h : ∀ v, 0 ≤ qform b v) : ∀ v, 0 ≤ qform a v := by
  intro v
  let w := fun i : Fin n => v i.succ
  let r := fun i : Fin n => a 0 i.succ * w i
  let d := ∑ i, r i
  let t := ∑ i, ∑ j, a i.succ j.succ * w i * w j
  have htail : s * qform b w = a 0 0 * t - d * d := by
    simp only [qform, t, d, Finset.mul_sum, Finset.sum_mul]
    simp only [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [r]
    calc
      _ = (s * b i j) * w i * w j := by ring
      _ = _ := by rw [hb]; ring
  have hexpand : qform a v = a 0 0 * v 0 * v 0 + 2 * v 0 * d + t := by
    unfold qform
    rw [Fin.sum_univ_succ]
    simp_rw [Fin.sum_univ_succ (fun j => a _ j * v _ * v j)]
    simp only [Finset.sum_add_distrib, t, d, r, w, ← row]
    have h₁ : (∑ i : Fin n, a 0 i.succ * v 0 * v i.succ) =
        v 0 * ∑ i : Fin n, a 0 i.succ * v i.succ := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    have h₂ : (∑ i : Fin n, a 0 i.succ * v i.succ * v 0) =
        v 0 * ∑ i : Fin n, a 0 i.succ * v i.succ := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    rw [h₁,h₂]
    ring
  have hsum : a 0 0 * qform a v = (a 0 0 * v 0 + d)^2 + s * qform b w := by
    rw [hexpand, htail]; ring
  exact nonneg_of_mul_nonneg_right (hsum.symm ▸ add_nonneg (sq_nonneg _) (mul_nonneg hs.le (h w))) hp

theorem pivots_nonneg (n : Nat) (a : Mat) (s : Int) (ok : pivots n a s = true) :
    Nonneg n a := by
  induction n generalizing a s with
  | zero => intro v; simp [qform]
  | succ n ih =>
    simp only [pivots, Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨hp,hs,hr,hb⟩, ht⟩ := ok
    apply schur (asReal a) (asReal (eliminate n a s)) (s : ℝ)
    · unfold asReal; exact_mod_cast hp
    · exact_mod_cast hs
    · intro i; unfold asReal; exact_mod_cast hr i
    · intro i j; unfold asReal; exact_mod_cast hb i j
    · exact ih _ _ ht

end ICML.Cert
