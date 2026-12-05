import DynamicStandard
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.Polynomial.BigOperators

/-! Degree-graded polynomial coordinates for the finite-horizon moment SDP. -/
open scoped BigOperators Matrix
noncomputable section
namespace FiniteHorizon.Dynamic
open Polynomial

/-- Each column gives the monomial coefficients of one supplied polynomial. -/
def gradedMatrix {n : ℕ} (p : Fin n→ℝ[X]) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => (p j).coeff i.val

theorem gradedMatrix_upper {n : ℕ} (p : Fin n→ℝ[X]) (hd : ∀ j,(p j).natDegree=j.val) :
    (gradedMatrix p).BlockTriangular id := by
  intro i j h
  exact coeff_eq_zero_of_natDegree_lt ((hd j).trans_lt h)

private theorem graded_det_unit {n : ℕ} (p : Fin n→ℝ[X]) (hd : ∀ j,(p j).natDegree=j.val)
    (hn : ∀ j,p j≠0) : IsUnit (gradedMatrix p).det := by
  rw [Matrix.det_of_upperTriangular (gradedMatrix_upper p hd),isUnit_iff_ne_zero]
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  change (p j).coeff j.val≠0
  rw [←hd j,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (hn j)

private def gradedEquiv {n : ℕ} (p : Fin n→ℝ[X]) (hd : ∀ j,(p j).natDegree=j.val)
    (hn : ∀ j,p j≠0) : (Fin n→ℝ) ≃ₗ[ℝ] (Fin n→ℝ) :=
  (gradedMatrix p).toLinearEquiv' (Matrix.invertibleOfIsUnitDet _ (graded_det_unit p hd hn))

private theorem graded_ne {T : ℕ} (p : Fin (T+1)→ℝ[X]) (h0 : p 0=1)
    (hd : ∀ j,(p j).natDegree=j.val) (j) : p j≠0 := by
  intro eq
  have h := hd j
  rw [eq,natDegree_zero] at h
  have jz : j=0 := Fin.ext h.symm
  rw [jz,h0] at eq
  exact one_ne_zero eq

variable {T : ℕ} (p : Fin (T+1)→ℝ[X]) (h0 : p 0=1) (hd : ∀ j,(p j).natDegree=j.val)

def gradedU : (Fin (T+1)→ℝ) ≃ₗ[ℝ] (Fin (T+1)→ℝ) :=
  gradedEquiv p hd (graded_ne p h0 hd)

def gradedV : (Fin T→ℝ) ≃ₗ[ℝ] (Fin T→ℝ) :=
  gradedEquiv (fun j => p j.castSucc) (fun j => hd j.castSucc) (fun j => graded_ne p h0 hd j.castSucc)

def gradedM : (Fin T→ℝ) →ₗ[ℝ] (Fin (T+1)→ℝ) :=
  (gradedU p h0 hd).symm.toLinearMap.comp ((monoM T).comp (gradedV p h0 hd).toLinearMap)

theorem gradedU_apply (a : Fin (T+1)→ℝ) (i : Fin (T+1)) :
    gradedU p h0 hd a i=∑ j,(p j).coeff i.val*a j := rfl

theorem gradedV_apply (a : Fin T→ℝ) (i : Fin T) :
    gradedV p h0 hd a i=∑ j,(p j.castSucc).coeff i.val*a j := rfl

theorem gradedU_anchor : gradedU p h0 hd (Pi.single 0 1)=Pi.single 0 1 := by
  change gradedMatrix p *ᵥ Pi.single 0 1=Pi.single 0 1
  rw [Matrix.mulVec_single_one]
  ext i
  change (p 0).coeff i.val=_
  rw [h0,coeff_one]
  by_cases hi : i=0
  · subst i; simp
  · have nz : i.val≠0 := fun z => hi (Fin.ext z)
    simp [hi,nz]

theorem gradedU_monoS (a : Fin T→ℝ) :
    gradedU p h0 hd (monoS T a)=monoS T (gradedV p h0 hd a) := by
  ext i
  rw [gradedU_apply,Fin.sum_univ_castSucc]
  simp only [monoS,LinearMap.coe_mk,AddHom.coe_mk,Fin.snoc_last,Fin.snoc_castSucc,mul_zero,add_zero]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last,Fin.val_last]
    apply Finset.sum_eq_zero
    intro j _
    rw [coeff_eq_zero_of_natDegree_lt (by rw [hd]; exact j.isLt),zero_mul]
  · simp [gradedV_apply]

theorem gradedU_eval0 (a : Fin (T+1)→ℝ) :
    gradedU p h0 hd a 0=∑ j,a j*(p j).eval 0 := by
  rw [gradedU_apply]
  simp only [Fin.val_zero,coeff_zero_eq_eval_zero,mul_comm]

/-- The ordinary polynomial represented by a vector of coordinates. -/
def gradedPolynomial {n : ℕ} (q : Fin n→ℝ[X]) (a : Fin n→ℝ) : ℝ[X] := ∑ j,C (a j)*q j

private theorem coeff_gradedPolynomial {n : ℕ} (q : Fin n→ℝ[X]) (a : Fin n→ℝ) (k : ℕ) :
    (gradedPolynomial q a).coeff k = ∑ j,(q j).coeff k*a j := by
  simp only [gradedPolynomial,finset_sum_coeff,coeff_C_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

/-- The represented polynomial after multiplication is literally the input
polynomial times the indeterminate, for every truncated coefficient vector. -/
theorem gradedM_polynomial (a : Fin T→ℝ) :
    gradedPolynomial p (gradedM p h0 hd a)=X*gradedPolynomial (fun j => p j.castSucc) a := by
  let v := gradedV p h0 hd a
  have mat : gradedU p h0 hd (gradedM p h0 hd a)=monoM T v := (gradedU p h0 hd).apply_symm_apply _
  ext k
  by_cases hk : k<T+1
  · let i : Fin (T+1) := ⟨k,hk⟩
    have coord := congrFun mat i
    rw [gradedU_apply] at coord
    rw [coeff_gradedPolynomial]
    change (∑ j,(p j).coeff i.val*(gradedM p h0 hd a) j)=_
    rw [coord]
    change monoM T v i=(X*gradedPolynomial (fun j => p j.castSucc) a).coeff i.val
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [monoM]
    · simp [monoM,v,gradedV_apply,coeff_X_mul,coeff_gradedPolynomial]
  · rw [coeff_gradedPolynomial,Finset.sum_eq_zero (fun j _ => by
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hd]; omega),zero_mul])]
    obtain _ | k := k
    · omega
    · rw [coeff_X_mul,coeff_gradedPolynomial]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [coeff_eq_zero_of_natDegree_lt (by rw [hd]; change j.val<k; omega),zero_mul]

end FiniteHorizon.Dynamic
