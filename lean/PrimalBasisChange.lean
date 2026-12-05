import DynamicStandard

/-! Changes of polynomial coordinates in the finite three-moment SDP. -/
open scoped Matrix
open Matrix
noncomputable section
namespace FiniteHorizon.Dynamic

variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Coordinate substitution in every one of the three moment matrices. -/
def basisCongruence (U : (n→ℝ) ≃ₗ[ℝ] (n→ℝ)) (A : Matrix n n ℝ) : Matrix n n ℝ :=
  (LinearMap.toMatrix' U.toLinearMap)ᵀ * A * (LinearMap.toMatrix' U.toLinearMap)

theorem basisCongruence_form (U : (n→ℝ) ≃ₗ[ℝ] (n→ℝ)) (A : Matrix n n ℝ) (x y : n→ℝ) :
    x ⬝ᵥ (basisCongruence U A *ᵥ y) = (U x) ⬝ᵥ (A *ᵥ U y) := by
  unfold basisCongruence
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_transpose]
  simp

theorem basisCongruence_inverse (U : (n→ℝ) ≃ₗ[ℝ] (n→ℝ)) (A : Matrix n n ℝ) :
    basisCongruence U.symm (basisCongruence U A)=A := by
  let C := LinearMap.toMatrix' U.toLinearMap
  let N := LinearMap.toMatrix' U.symm.toLinearMap
  have inv : C*N=1 := by
    change _ * _=1
    rw [← LinearMap.toMatrix'_comp,U.comp_symm,LinearMap.toMatrix'_id]
  change Nᵀ*(Cᵀ*A*C)*N=A
  calc
    _ = (C*N)ᵀ * A * (C*N) := by rw [Matrix.transpose_mul]; simp only [mul_assoc]
    _ = _ := by simp [inv]

/-- The coefficient maps and the normalization functional transform together
with the moments. U and W send full and truncated basis coordinates to
monomial coordinates, respectively. -/
def rebasedPrimal (T : ℕ) (U : (Fin (T+1)→ℝ) ≃ₗ[ℝ] (Fin (T+1)→ℝ))
    (W : (Fin T→ℝ) ≃ₗ[ℝ] (Fin T→ℝ)) (G K H : Matrix (Fin (T+1)) (Fin (T+1)) ℝ) :
    PrimalData (Fin (T+1)) (Fin T) :=
  ⟨G,K,H,U.symm.toLinearMap.comp ((monoS T).comp W.toLinearMap),
    U.symm.toLinearMap.comp ((monoM T).comp W.toLinearMap),
    (LinearMap.proj 0).comp U.toLinearMap,U.symm (Pi.single 0 1)⟩

omit [Fintype m] [DecidableEq m] in
private theorem feasible_transport (p q : PrimalData n m) (U : (n→ℝ) ≃ₗ[ℝ] (n→ℝ))
    (W : (m→ℝ) ≃ₗ[ℝ] (m→ℝ)) {μ L δ h : ℝ}
    (g : q.H₀=basisCongruence U p.H₀) (k : q.H₁=basisCongruence U p.H₁)
    (r : q.H₂=basisCongruence U p.H₂) (anc : U q.e₀=p.e₀) (ev : ∀ x,q.b x=p.b (U x))
    (sc : ∀ x, U (q.S x)=p.S (W x)) (mc : ∀ x, U (q.M x)=p.M (W x))
    (hp : p.Feasible μ L δ h) : q.Feasible μ L δ h := by
  obtain ⟨sym,block,loc,unit,rank,err⟩ := hp
  let C := LinearMap.toMatrix' U.toLinearMap
  have sk : p.H₁ᵀ=p.H₁ := by ext i j; exact sym j i
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [k]
    have tr : (basisCongruence U p.H₁)ᵀ=basisCongruence U p.H₁ := by
      simp only [basisCongruence,Matrix.transpose_mul,Matrix.transpose_transpose,sk,mul_assoc]
    exact fun i j => congrFun (congrFun tr j) i
  · rw [g,k,r]
    have hb := block.conjTranspose_mul_mul_same (Matrix.fromBlocks C 0 0 C)
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,Matrix.fromBlocks_transpose,
      Matrix.transpose_zero,Matrix.fromBlocks_multiply,mul_zero,zero_mul,add_zero,zero_add,C,
      basisCongruence] using hb
  · rw [g,k,r]
    have hl := loc.conjTranspose_mul_mul_same C
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,mul_sub,sub_mul,Matrix.mul_smul,
      Matrix.smul_mul,C,basisCongruence] using hl
  · rw [g,basisCongruence_form,anc,unit]
  · intro x
    rw [g,basisCongruence_form,ev]
    exact rank (U x)
  · intro x
    dsimp only
    rw [g,k,r,basisCongruence_form,basisCongruence_form,basisCongruence_form,sc,mc]
    exact err (W x)

theorem rebased_feasible_iff (T : ℕ) (U : (Fin (T+1)→ℝ) ≃ₗ[ℝ] (Fin (T+1)→ℝ))
    (W : (Fin T→ℝ) ≃ₗ[ℝ] (Fin T→ℝ)) (G K H : Matrix (Fin (T+1)) (Fin (T+1)) ℝ)
    (μ L δ h : ℝ) :
    (rebasedPrimal T U W (basisCongruence U G) (basisCongruence U K) (basisCongruence U H)).Feasible μ L δ h ↔
      (standardPrimal G K H).Feasible μ L δ h := by
  constructor
  · apply feasible_transport _ _ U.symm W.symm
    · exact (basisCongruence_inverse U G).symm
    · exact (basisCongruence_inverse U K).symm
    · exact (basisCongruence_inverse U H).symm
    · rfl
    · intro x; simp [rebasedPrimal,standardPrimal]
    · intro x; simp [rebasedPrimal,standardPrimal]
    · intro x; simp [rebasedPrimal,standardPrimal]
  · apply feasible_transport _ _ U W rfl rfl rfl
    · exact U.apply_symm_apply _
    · intro x; rfl
    · intro x; exact U.apply_symm_apply _
    · intro x; exact U.apply_symm_apply _

/-- Equality of the entire sets of feasible objectives, in particular their
attained maxima. Holds also at T=0 and singular curvature/noise endpoints. -/
theorem rebased_primal_values_eq (T : ℕ) (U : (Fin (T+1)→ℝ) ≃ₗ[ℝ] (Fin (T+1)→ℝ))
    (W : (Fin T→ℝ) ≃ₗ[ℝ] (Fin T→ℝ)) (μ L δ : ℝ) :
    {h | ∃ G K H, (rebasedPrimal T U W G K H).Feasible μ L δ h}=primalValues T μ L δ := by
  ext h
  constructor
  · rintro ⟨G,K,H,hf⟩
    refine ⟨basisCongruence U.symm G,basisCongruence U.symm K,basisCongruence U.symm H,
      (rebased_feasible_iff T U W _ _ _ μ L δ h).mp ?_⟩
    have inv (A : Matrix (Fin (T+1)) (Fin (T+1)) ℝ) :
        basisCongruence U (basisCongruence U.symm A)=A := basisCongruence_inverse U.symm A
    simpa only [inv] using hf
  · rintro ⟨G,K,H,hf⟩
    exact ⟨_,_,_,(rebased_feasible_iff T U W G K H μ L δ h).mpr hf⟩

end FiniteHorizon.Dynamic
