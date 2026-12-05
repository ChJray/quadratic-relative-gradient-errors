import PrimalBasisChange

open scoped Matrix
open Matrix
noncomputable section
namespace FiniteHorizon.Dynamic

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- The matrix denoted by D(H) in the manuscript. -/
def PrimalData.errorMatrix (p : PrimalData n m) (δ : ℝ) : Matrix m m ℝ :=
  let S := LinearMap.toMatrix' p.S
  let M := LinearMap.toMatrix' p.M
  Mᵀ*p.H₀*M - Mᵀ*p.H₁*S - Sᵀ*p.H₁*M + (1-δ^2) • (Sᵀ*p.H₂*S)

theorem rebased_anchor_functional (T : ℕ) (U : (Fin (T+1)→ℝ) ≃ₗ[ℝ] (Fin (T+1)→ℝ))
    (W : (Fin T→ℝ) ≃ₗ[ℝ] (Fin T→ℝ)) (G K H : Matrix (Fin (T+1)) (Fin (T+1)) ℝ)
    (x : Fin (T+1)→ℝ) :
    (rebasedPrimal T U W G K H).b x=((LinearMap.toMatrix' U.toLinearMap)ᵀ *ᵥ Pi.single 0 1) ⬝ᵥ x := by
  change (U x) 0=_
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose,LinearMap.toMatrix'_mulVec,
    dotProduct_single_one]
  rfl

/-- The distinct full and truncated changes of basis are necessary for the
rectangular selection and multiplication maps and the T-by-T error matrix. -/
theorem rebased_error_matrix (T : ℕ) (U : (Fin (T+1)→ℝ) ≃ₗ[ℝ] (Fin (T+1)→ℝ))
    (W : (Fin T→ℝ) ≃ₗ[ℝ] (Fin T→ℝ)) (G K H : Matrix (Fin (T+1)) (Fin (T+1)) ℝ)
    (δ : ℝ) :
    (rebasedPrimal T U W (basisCongruence U G) (basisCongruence U K) (basisCongruence U H)).errorMatrix δ =
    basisCongruence W ((standardPrimal G K H).errorMatrix δ) := by
  let C := LinearMap.toMatrix' U.toLinearMap
  let N := LinearMap.toMatrix' U.symm.toLinearMap
  let J := LinearMap.toMatrix' W.toLinearMap
  have inv : C*N=1 := by
    change _ * _=1
    rw [← LinearMap.toMatrix'_comp,U.comp_symm,LinearMap.toMatrix'_id]
  have invt : Nᵀ*Cᵀ=1 := by rw [← Matrix.transpose_mul,inv,Matrix.transpose_one]
  have product (A : Matrix (Fin (T+1)) (Fin (T+1)) ℝ)
      (B D : Matrix (Fin (T+1)) (Fin T) ℝ) :
      (N*(B*J))ᵀ*(Cᵀ*A*C)*(N*(D*J)) = Jᵀ*(Bᵀ*A*D)*J := by
    calc
      _ = Jᵀ*Bᵀ*(Nᵀ*Cᵀ)*A*(C*N)*D*J := by simp only [Matrix.transpose_mul,Matrix.mul_assoc]
      _ = _ := by simp only [invt,inv,Matrix.mul_one,Matrix.mul_assoc]
  simp only [PrimalData.errorMatrix,rebasedPrimal,standardPrimal,basisCongruence,LinearMap.toMatrix'_comp]
  dsimp only [C,N,J] at product
  simp only [product,mul_add,add_mul,mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul]

end FiniteHorizon.Dynamic
