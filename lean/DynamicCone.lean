import DynamicMoments
import DynamicAlgebra
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-! Matrix-cone duality and a reverse triangular square root including singular matrices. -/

open scoped Matrix BigOperators InnerProductSpace
open InnerProductSpace


namespace FiniteHorizon.Dynamic

noncomputable section

/-- Use the self-adjoint subspace as ambient space for the PSD cone. -/
abbrev Sym (ι : Type*) := ↥(selfAdjoint (Matrix ι ι ℝ))

def pairing {ι : Type*} [Fintype ι] (P X : Matrix ι ι ℝ) : ℝ := ∑ i, ∑ j, P i j * X i j

/-- Every nonnegative dual functional on the real PSD cone is exactly a trace
pairing with a PSD matrix. This uses rank-one tests in all real directions. -/
theorem psd_dual_representative {ι : Type*} [Fintype ι]
    (f : Sym ι →ₗ[ℝ] ℝ) (hf : ∀ X : Sym ι, X.1.PosSemidef → 0 ≤ f X) :
    ∃ P : Matrix ι ι ℝ, P.PosSemidef ∧ ∀ X : Sym ι, f X = pairing P X.1 := by
  classical
  let g := f.comp (selfAdjointPart ℝ)
  let P : Matrix ι ι ℝ := fun i j => g (Matrix.single i j 1)
  have rep : ∀ X : Matrix ι ι ℝ, g X = pairing P X := by
    intro X
    calc
      g X = g (∑ i, ∑ j, Matrix.single i j (X i j)) := congrArg g (Matrix.matrix_eq_sum_single X)
      _ = pairing P X := by
        simp only [map_sum, pairing, P]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        have he : Matrix.single i j (X i j) = X i j • (Matrix.single i j 1 : Matrix ι ι ℝ) := by
          ext a b
          simp [Matrix.single, mul_ite]
        rw [he, map_smul, smul_eq_mul, mul_comm]
  have reps : ∀ X : Sym ι, f X = pairing P X.1 := by
    intro X
    have hr := rep X.1
    change f (selfAdjointPart ℝ X.1) = _ at hr
    rwa [X.2.selfAdjointPart_apply ℝ] at hr
  refine ⟨P, ⟨?_,?_⟩, reps⟩
  · ext i j
    change g (Matrix.single j i 1) = g (Matrix.single i j 1)
    apply congrArg f
    apply Subtype.ext
    simp [selfAdjointPart_apply_coe, Matrix.star_eq_conjTranspose, add_comm]
  · intro x
    let R := Matrix.vecMulVec x x
    have hr : R.PosSemidef := by simpa [R] using Matrix.posSemidef_vecMulVec_self_star x
    let X : Sym ι := ⟨R,hr.1⟩
    have hv := hf X hr
    rw [reps] at hv
    convert hv using 1
    simp only [star_trivial, Matrix.mulVec, dotProduct, pairing, X, R, Matrix.vecMulVec,
      Matrix.of_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring

/-- A reverse-ordered Gram-Schmidt system gives an upper-triangular C with
P=CCᵀ even when P is singular. The resulting diagonal may be zero. -/
theorem reverse_cholesky {T : ℕ} (P : Matrix (Fin T) (Fin T) ℝ) (hP : P.PosSemidef) :
    ∃ C : Matrix (Fin T) (Fin T) ℝ, (∀ i j, j < i → C i j = 0) ∧
      ∀ i k, P i k = ∑ j, C i j * C k j := by
  obtain ⟨u,hu⟩ := psd_gram_columns P hP
  let v : (Fin T)ᵒᵈ → EuclideanSpace ℝ (Fin T) := fun i => u (OrderDual.ofDual i)
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin T)) = Fintype.card (Fin T)ᵒᵈ := by simp
  let b := gramSchmidtOrthonormalBasis hdim v
  let C : Matrix (Fin T) (Fin T) ℝ := fun i j => ⟪b (OrderDual.toDual j), u i⟫_ℝ
  refine ⟨C, ?_, ?_⟩
  · intro i j hij
    exact gramSchmidtOrthonormalBasis_inv_triangular hdim v
      (show OrderDual.toDual i < OrderDual.toDual j from hij)
  · intro i k
    rw [← hu]
    have h := (b.sum_inner_mul_inner (u i) (u k)).symm
    simpa only [C, real_inner_comm (u i)] using h

end

end FiniteHorizon.Dynamic
