import DynamicTrace
import SDPBridgeAtoms

open scoped BigOperators Matrix

namespace FiniteHorizon.Dynamic
noncomputable section

def monoS (T : ℕ) : (Fin T → ℝ) →ₗ[ℝ] (Fin (T+1) → ℝ) where
  toFun x := Fin.snoc x 0
  map_add' x y := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
  map_smul' t x := by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def monoM (T : ℕ) : (Fin T → ℝ) →ₗ[ℝ] (Fin (T+1) → ℝ) where
  toFun x := Fin.cons 0 x
  map_add' x y := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp
  map_smul' t x := by ext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

def standardPrimal {T : ℕ} (H₀ H₁ H₂ : Matrix (Fin (T+1)) (Fin (T+1)) ℝ) :
    PrimalData (Fin (T+1)) (Fin T) :=
  ⟨H₀,H₁,H₂,monoS T,monoM T,LinearMap.proj 0,Pi.single 0 1⟩

theorem standard_columns {T : ℕ} (j : Fin T) :
    monoS T (Pi.single j 1) = Pi.single j.castSucc 1 ∧
      monoM T (Pi.single j 1) = Pi.single j.succ 1 := by
  constructor
  · ext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · simp [monoS]
    · simp [monoS, Pi.single_apply]
  · ext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [monoM]
    · simp [monoM, Pi.single_apply]

theorem monoS_dot {T : ℕ} (x : Fin T → ℝ) (y : Fin (T+1) → ℝ) :
    (monoS T x) ⬝ᵥ y = x ⬝ᵥ (fun i => y i.castSucc) := by
  unfold dotProduct
  rw [Fin.sum_univ_castSucc]
  simp [monoS]

theorem monoM_dot {T : ℕ} (x : Fin T → ℝ) (y : Fin (T+1) → ℝ) :
    (monoM T x) ⬝ᵥ y = x ⬝ᵥ (fun i => y i.succ) := by
  unfold dotProduct
  rw [Fin.sum_univ_succ]
  simp [monoM]

/-- Attainable primal objective values in the canonical monomial basis. -/
def primalValues (T : ℕ) (μ L δ : ℝ) : Set ℝ :=
  {h | ∃ H₀ H₁ H₂, (standardPrimal (T := T) H₀ H₁ H₂).Feasible μ L δ h}

theorem primalValues_bounded (T : ℕ) (μ L δ : ℝ) : BddAbove (primalValues T μ L δ) := by
  refine ⟨1, ?_⟩
  rintro h ⟨G,K,R,_,_,_,hunit,hrank,_⟩
  let p := standardPrimal G K R
  have hb : p.b p.e₀ = 1 := by simp [p, standardPrimal]
  have h := hrank p.e₀
  rw [hb, one_pow, mul_one, hunit] at h
  exact h

theorem regularized_primal_upper {T : ℕ} {μ L δ h ε : ℝ}
    (H₀ H₁ H₂ : Matrix (Fin (T+1)) (Fin (T+1)) ℝ)
    (hμ : 0 ≤ μ) (hgap : μ < L) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hp : (standardPrimal H₀ H₁ H₂).Feasible μ L δ h) :
    h + ε * H₀.trace ≤ sSup (primalValues T μ L δ) +
      ε * ∑ i : Fin (T+1), (((1+δ)*L)^i.val)^2 := by
  apply add_le_add
  · exact le_csSup (primalValues_bounded T μ L δ) ⟨H₀,H₁,H₂,hp⟩
  · exact mul_le_mul_of_nonneg_left (feasible_monomial_trace_bound _ μ L δ h hμ hgap hδ hp rfl
      (standard_columns (T := T))) hε

end
end FiniteHorizon.Dynamic
