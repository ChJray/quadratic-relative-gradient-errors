import CertReadout
import DynamicFixed
import Plateau

namespace ICML.Cert.Primal
open FiniteHorizon.Dynamic
open scoped BigOperators Matrix InnerProductSpace
noncomputable section

def bil {n m : ℕ} (a : Matrix (Fin n) (Fin m) ℝ) (u : Fin n → ℝ) (v : Fin m → ℝ) :=
  ∑ i, ∑ j, a i j * u i * v j

theorem bil_dot {n m} (a : Matrix (Fin n) (Fin m) ℝ) (u v) :
    u ⬝ᵥ (a *ᵥ v) = bil a u v := by
  simp only [dotProduct, Matrix.mulVec, bil, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem raw_psd {n} (a : Mat) (sym : ∀ i j : Fin n, entry a i j=entry a j i)
    (h : Nonneg n a) : Matrix.PosSemidef (asReal (n:=n) a) := by
  constructor
  · ext i j
    change (entry a j i : ℝ)=(entry a i j : ℝ)
    rw [sym j i]
  · intro x
    rw [show star x=x by ext; simp, bil_dot]
    exact h x

theorem scale_psd {ι : Type*} [Fintype ι] {a : Matrix ι ι ℝ}
    (h : a.PosSemidef) {t : ℝ} (ht : 0≤t) : (t • a).PosSemidef := by
  refine ⟨?_, ?_⟩
  · ext i j
    have e := congrFun (congrFun h.1 i) j
    change a j i = a i j at e
    change t*a j i=t*a i j
    rw [e]
  · intro v
    rw [Matrix.smul_mulVec, dotProduct_smul]
    exact mul_nonneg ht (h.2 v)

def keep (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun v := Fin.snoc v 0
  map_add' u v := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' t v := by funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def shift (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] (Fin (n+1) → ℝ) where
  toFun v := Fin.cons 0 v
  map_add' u v := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' t v := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem bil_keep_keep {n} (a : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (x y : Fin n → ℝ) :
    bil a (keep n x) (keep n y) = bil (fun i j => a i.castSucc j.castSucc) x y := by
  unfold bil
  change (∑ i, ∑ j, a i j*Fin.snoc (α:=fun _ : Fin (n+1) => ℝ) x 0 i*Fin.snoc (α:=fun _ : Fin (n+1) => ℝ) y 0 j)=_
  rw [Fin.sum_univ_castSucc]
  simp_rw [Fin.sum_univ_castSucc (fun j => a _ j * _ * Fin.snoc (α:=fun _ : Fin (n+1) => ℝ) y 0 j)]
  simp

theorem bil_shift_keep {n} (a : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (x y : Fin n → ℝ) :
    bil a (shift n x) (keep n y) = bil (fun i j => a i.succ j.castSucc) x y := by
  unfold bil
  change (∑ i, ∑ j, a i j*Fin.cons (α:=fun _ : Fin (n+1) => ℝ) 0 x i*Fin.snoc (α:=fun _ : Fin (n+1) => ℝ) y 0 j)=_
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_castSucc (fun j => a _ j * _ * Fin.snoc (α:=fun _ : Fin (n+1) => ℝ) y 0 j)]
  simp

theorem bil_shift_shift {n} (a : Matrix (Fin (n+1)) (Fin (n+1)) ℝ) (x y : Fin n → ℝ) :
    bil a (shift n x) (shift n y) = bil (fun i j => a i.succ j.succ) x y := by
  unfold bil
  change (∑ i, ∑ j, a i j*Fin.cons (α:=fun _ : Fin (n+1) => ℝ) 0 x i*Fin.cons (α:=fun _ : Fin (n+1) => ℝ) 0 y j)=_
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (fun j => a _ j * _ * Fin.cons (α:=fun _ : Fin (n+1) => ℝ) 0 y j)]
  simp

theorem bil_transpose {n} (a : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    bil a.transpose v v = bil a v v := by
  unfold bil
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Matrix.transpose_apply]; ring

theorem bil_scaled {n} (t : ℝ) (a : Matrix (Fin n) (Fin n) ℝ) (u v) :
    bil (t • a) u v=t*bil a u v := by
  simp only [bil, Finset.mul_sum, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem bil_combine {n} (a b d : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ)
    (c₁ c₂ c₃ : ℝ) : bil (fun i j => c₁*a i j+c₂*(b i j+b j i)+c₃*d i j) v v =
    c₁*bil a v v+2*c₂*bil b v v+c₃*bil d v v := by
  have h : bil (fun i j => c₁*a i j+c₂*(b i j+b j i)+c₃*d i j) v v =
      c₁*bil a v v+c₂*bil b v v+c₂*bil b.transpose v v+c₃*bil d v v := by
    simp only [bil,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.transpose_apply]; ring
  rw [h,bil_transpose]; ring

end
end ICML.Cert.Primal
