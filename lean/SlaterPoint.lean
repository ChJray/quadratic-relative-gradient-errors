import SlaterGrid
import SDPBridgeAtoms
import Mathlib.Analysis.Convex.Combination
namespace SDPBridge
open FiniteHorizon.Dynamic Matrix Set
open scoped Matrix BigOperators
noncomputable section

private def quad {ι : Type*} [Fintype ι] (v : ι → ℝ) : Sym ι →ₗ[ℝ] ℝ where
  toFun A := v ⬝ᵥ (A.1 *ᵥ v)
  map_add' A B := by change v ⬝ᵥ ((A.1+B.1)*ᵥv) = _; rw [Matrix.add_mulVec,dotProduct_add]
  map_smul' t A := by change v ⬝ᵥ ((t • A.1)*ᵥv) = _; rw [Matrix.smul_mulVec,dotProduct_smul]; rfl

private theorem quad_rank {ι : Type*} [Fintype ι] (x v : ι → ℝ) :
    quad v (rankOne x)=(x ⬝ᵥ v)^2 := by
  change v ⬝ᵥ ((Matrix.vecMulVec x x)*ᵥv)=_
  simp only [Matrix.vecMulVec, Matrix.mulVec, Matrix.of_apply,dotProduct,pow_two,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

private def q₁ {T} (v : Fin T → ℝ) : SlackSpace T →ₗ[ℝ] ℝ :=
  (quad v).comp ((LinearMap.fst ℝ _ _).comp (LinearMap.fst ℝ _ _))
private def q₂ {T} (v : Vec T) : SlackSpace T →ₗ[ℝ] ℝ :=
  (quad v).comp ((LinearMap.snd ℝ _ _).comp (LinearMap.fst ℝ _ _))

private def row (n : ℕ) (z : ℝ) (j : Fin n) : ℝ := z^j.val

private theorem q_atom {T} (δ ε l z : ℝ) (v : Fin T → ℝ) :
    q₁ v (atomicPoint δ ε l (row (T+1) z) 0) =
      ((δ*l)^2-(z-l)^2) * ((row T z) ⬝ᵥ v)^2 := by
  change quad v (-supply δ l (row (T+1) z)) = _
  have e : (fun j : Fin T => row (T+1) z j.succ - l* row (T+1) z j.castSucc) =
      (z-l) • row T z := by
    ext j
    change z^(j.val+1)-l*z^j.val=(z-l)*z^j.val
    rw [pow_succ]; ring
  have e' : (fun j : Fin T => l * row (T+1) z j.castSucc) = l • row T z := rfl
  rw [supply,e,e', map_neg,map_sub,map_smul,quad_rank,quad_rank,smul_dotProduct,smul_dotProduct]
  simp only [smul_eq_mul]; ring

private theorem q_anchor {T} (δ ε l z : ℝ) (v : Vec T) :
    q₂ v (atomicPoint δ ε l (row (T+1) z) 0) = ((row (T+1) z) ⬝ᵥ v)^2 := by
  change quad v (rankOne _ - (0:ℝ) • rankOne _) = _
  rw [zero_smul,sub_zero,quad_rank]

private theorem some_eval {n} {z : Fin n → ℝ} (hz : Function.Injective z)
    {x : Fin n → ℝ} (hx : x≠0) : ∃ i, row n (z i) ⬝ᵥ x ≠ 0 := by
  by_contra! h
  apply hx
  apply SlaterGrid.values_injective hz
  ext i
  change row n (z i) ⬝ᵥ x = row n (z i) ⬝ᵥ 0
  simp [h i]

/-- A strict Slater point for the two dualized cones, with a normalized
zero-th moment. Every atom uses the same interior true curvature l. -/
theorem strictPoint (T : ℕ) {μ L δ ε : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0<δ) :
    ∃ w ∈ mixtures T μ L δ ε, w.1.1.val.PosDef ∧ w.1.2.val.PosDef := by
  classical
  obtain ⟨l,u,z,hl,hu,hU,hinj,herr⟩ := SlaterGrid.grid hm hL hd (T+1)
  let N : ℝ := T+1
  have hn : 0<N := by dsimp [N]; positivity
  let pt := fun i : Fin (T+1) => atomicPoint δ ε l (row (T+1) (z i)) 0
  let w := ∑ i : Fin (T+1), N⁻¹ • pt i
  have member : w ∈ mixtures T μ L δ ε := by
    apply (convex_convexHull ℝ _).sum_mem (fun i _ => inv_nonneg.mpr hn.le)
    · simp [N,show (T:ℝ)+1≠0 by positivity]
    · intro i _
      exact atom_mem ⟨hl.le,(hu.trans hU).le⟩ _ (by simp [row]) _
  refine ⟨w,member,⟨w.1.1.2,?_⟩,⟨w.1.2.2,?_⟩⟩
  · intro x hx
    rw [star_trivial]
    change 0 < q₁ x w
    simp only [w,map_sum,map_smul,pt,q_atom,smul_eq_mul]
    obtain ⟨i,hi⟩ := some_eval (hinj.comp (Fin.castSucc_injective T)) hx
    have pos (j) : 0 < (δ*l)^2-(z j-l)^2 := sub_pos.mpr (herr j).1
    apply Finset.sum_pos' (fun i _ => mul_nonneg (inv_nonneg.mpr hn.le)
      (mul_nonneg (pos i).le (sq_nonneg _)))
    exact ⟨i.castSucc,Finset.mem_univ _, mul_pos (inv_pos.mpr hn)
      (mul_pos (pos _) (sq_pos_of_ne_zero hi))⟩
  · intro x hx
    rw [star_trivial]
    change 0 < q₂ x w
    simp only [w,map_sum,map_smul,pt,q_anchor,smul_eq_mul]
    obtain ⟨i,hi⟩ := some_eval hinj hx
    exact Finset.sum_pos' (fun i _ => mul_nonneg (inv_nonneg.mpr hn.le) (sq_nonneg _))
      ⟨i,Finset.mem_univ _,mul_pos (inv_pos.mpr hn) (sq_pos_of_ne_zero hi)⟩
end
end SDPBridge
