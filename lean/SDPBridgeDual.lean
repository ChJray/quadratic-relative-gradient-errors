import SDPBridgeAtoms
import SDPBridgeCone

namespace SDPBridge
open FiniteHorizon.Dynamic Set
open scoped Matrix BigOperators
noncomputable section

private theorem pair_rankOne {ι : Type*} [Fintype ι] (Q : Matrix ι ι ℝ) (y : ι → ℝ) :
    pairing Q (rankOne y).val = y ⬝ᵥ (Q *ᵥ y) := by
  unfold pairing rankOne Matrix.mulVec dotProduct
  simp only [Matrix.vecMulVec, Matrix.of_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

private theorem pair_neg {ι : Type*} [Fintype ι] (P : Matrix ι ι ℝ) (X : Sym ι) :
    pairing P (-X).val = -pairing P X.val := by
  change (∑ i, ∑ j, P i j * -X.val i j) = _
  simp [pairing]

private theorem pair_slack {T : ℕ} (Q : Matrix (Fin (T+1)) (Fin (T+1)) ℝ)
    (y : Vec T) (h : ℝ) :
    pairing Q (rankOne y - h • rankOne (Pi.single 0 1)).val = y ⬝ᵥ (Q *ᵥ y) - h*Q 0 0 := by
  let e : Vec T := Pi.single 0 1
  have he : pairing Q (rankOne e).val = Q 0 0 := by rw [pair_rankOne]; simp [e]
  rw [← pair_rankOne, ← he]
  unfold pairing
  change (∑ i, ∑ j, Q i j * ((rankOne y).val i j - h * (rankOne e).val i j)) = _
  simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

private theorem forced_slope {a b m : ℝ} (h : ∀ t : ℝ, a + t*m ≤ b) : m=0 := by
  by_contra hn
  have ht := h ((b-a+1)/m)
  rw [div_mul_cancel₀ _ hn] at ht
  linarith

/-- A strictly feasible normalized spectral mixture and any upper bound on
the feasible mixtures yield both PSD dual matrices, the affine normalization,
and the regularized physical inequality on every normalized scalar virtual row. -/
theorem matrix_dual_of_mixtures {T : ℕ} (μ L δ ε η : ℝ) (hgap : μ ≤ L)
    (hfeas : ∃ w ∈ mixtures T μ L δ ε, w.1.1.val.PosDef ∧ w.1.2.val.PosDef)
    (hub : ∀ w ∈ mixtures T μ L δ ε, w.1.1.val.PosSemidef → w.1.2.val.PosSemidef → w.2 ≤ η) :
    ∃ P : Matrix (Fin T) (Fin T) ℝ, ∃ Q : Matrix (Fin (T+1)) (Fin (T+1)) ℝ,
      P.PosSemidef ∧ Q.PosSemidef ∧ Q 0 0 = 1 ∧
        ∀ z ∈ Set.Icc μ L, ∀ y : Vec T, y 0 = 1 → RawDualAt δ η ε P Q z y := by
  obtain ⟨P,Q,hP,hQ,hw⟩ := two_psd_multipliers _ η (convex_convexHull ℝ _) hfeas hub
  have hall (z : ℝ) (hz : z ∈ Icc μ L) (y : Vec T) (hy : y 0=1) (h : ℝ) :
      h + ε*(∑ i, (y i)^2) - pairing P (supply δ z y).val +
        (y ⬝ᵥ (Q *ᵥ y) - h*Q 0 0) ≤ η := by
    have H := hw _ (atom_mem hz y hy h)
    simp only [atomicPoint, pair_neg, pair_slack] at H
    linarith only [H]
  let e : Vec T := Pi.single 0 1
  have h0 : Q 0 0 = 1 := by
    have bound := hall μ ⟨le_rfl,hgap⟩ e (by simp [e])
    have hs : (1 - Q 0 0) = 0 := forced_slope (a := ε*(∑ i, (e i)^2) -
        pairing P (supply δ μ e).val + e ⬝ᵥ (Q *ᵥ e)) (b := η) <| by
      intro t
      linarith only [bound t]
    linarith
  refine ⟨P,Q,hP,hQ,h0,?_⟩
  intro z hz y hy
  have hh := hall z hz y hy 0
  have he : (supply δ z y).val = (fun i k : Fin T =>
      (y i.succ-z*y i.castSucc)*(y k.succ-z*y k.castSucc) -
        δ^2*(z*y i.castSucc)*(z*y k.castSucc)) := by
    ext i j
    change (y i.succ-z*y i.castSucc)*(y j.succ-z*y j.castSucc) -
      δ^2*((z*y i.castSucc)*(z*y j.castSucc)) = _
    ring
  unfold RawDualAt
  rw [← he, hy, one_pow, mul_one]
  linarith only [hh]

end
end SDPBridge
