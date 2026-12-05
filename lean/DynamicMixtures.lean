import DynamicStandard

open scoped BigOperators Matrix
open Set SDPBridge

namespace FiniteHorizon.Dynamic
noncomputable section

private abbrev Mat (T : ℕ) := Matrix (Fin (T+1)) (Fin (T+1)) ℝ

private def bil {ι : Type*} [Fintype ι] (G : Matrix ι ι ℝ) (x y : ι → ℝ) : ℝ :=
  x ⬝ᵥ (G *ᵥ y)

private theorem bil_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    bil (A+B) x y = bil A x y + bil B x y := by
  simp [bil, Matrix.add_mulVec, dotProduct_add]

private theorem bil_smul {ι : Type*} [Fintype ι] (s : ℝ) (A : Matrix ι ι ℝ) (x y : ι → ℝ) :
    bil (s • A) x y = s * bil A x y := by
  simp [bil, Matrix.smul_mulVec, dotProduct_smul]

private theorem bil_sub {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    bil (A-B) x y = bil A x y - bil B x y := by
  simp [bil, Matrix.sub_mulVec, dotProduct_sub]

private theorem rank_eval {ι : Type*} [Fintype ι] (u x y : ι → ℝ) :
    bil (rankOne u).val x y = (x ⬝ᵥ u) * (y ⬝ᵥ u) := by
  change x ⬝ᵥ (Matrix.vecMulVec u u *ᵥ y) = _
  rw [Matrix.vecMulVec_mulVec, dotProduct_smul]
  change (x ⬝ᵥ u) * (u ⬝ᵥ y) = _
  rw [dotProduct_comm u y]

private def dForm {T : ℕ} (G K H : Mat T) (δ : ℝ) (c : Fin T → ℝ) : ℝ :=
  let s := monoS T c
  let m := monoM T c
  bil G m m - 2*bil K m s + (1-δ^2)*bil H s s

private def lifted {T : ℕ} (μ L δ ε : ℝ) (w : SlackSpace T) : Prop :=
  ∃ (G K H : Mat T) (h : ℝ),
    (∀ i j, K i j = K j i) ∧
    (Matrix.fromBlocks G K K H).PosSemidef ∧
    ((L+μ) • K-H-(μ*L) • G).PosSemidef ∧
    G 0 0 = 1 ∧
    (∀ c, bil w.1.1.val c c = -dForm G K H δ c) ∧
    (∀ x, bil w.1.2.val x x = bil G x x - h*(x 0)^2) ∧
    w.2 = h + ε*G.trace

private theorem atomic_lift {T : ℕ} (μ L δ ε z : ℝ) (hz : z ∈ Icc μ L)
    (y : Vec T) (hy : y 0 = 1) (h : ℝ) : lifted μ L δ ε (atomicPoint δ ε z y h) := by
  let G := (rankOne y).val
  have hG : G.PosSemidef := by simpa [G,rankOne] using Matrix.posSemidef_vecMulVec_self_star y
  refine ⟨G,z • G,z^2 • G,h,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    change z*(y i*y j) = z*(y j*y i)
    ring
  · let v := Sum.elim y (fun i => z*y i)
    have hmat : Matrix.fromBlocks G (z • G) (z • G) (z^2 • G) = (rankOne v).val := by
      ext i j
      cases i <;> cases j <;> simp [G,v,rankOne,Matrix.fromBlocks,Matrix.vecMulVec_apply] <;> ring
    rw [hmat]
    simpa [rankOne] using Matrix.posSemidef_vecMulVec_self_star v
  · have he : (L+μ) • (z • G) - z^2 • G - (μ*L) • G = ((L-z)*(z-μ)) • G := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [he]
    exact hG.smul (mul_nonneg (sub_nonneg.mpr hz.2) (sub_nonneg.mpr hz.1))
  · change y 0 * y 0 = 1
    rw [hy, one_mul]
  · intro c
    let m := fun i : Fin T => y i.succ
    let s := fun i : Fin T => y i.castSucc
    change bil (-((rankOne (m-z • s)).val - δ^2 • (rankOne (z • s)).val)) c c = _
    have hn (A : Matrix (Fin T) (Fin T) ℝ) : bil (-A) c c = -bil A c c := by
      simp [bil, Matrix.neg_mulVec, dotProduct_neg]
    simp only [hn, bil_sub, bil_smul, rank_eval, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      dForm, G, monoS_dot, monoM_dot, m, s]
    ring
  · intro x
    change bil (G - h • (rankOne (Pi.single 0 1)).val) x x = _
    rw [bil_sub,bil_smul,rank_eval (Pi.single 0 1)]
    simp [pow_two]
  · change _ = h + ε*G.trace
    simp [atomicPoint,G,rankOne,Matrix.trace,Matrix.diag,Matrix.vecMulVec_apply,pow_two]

private theorem lifted_convex {T : ℕ} (μ L δ ε : ℝ) :
    Convex ℝ {w : SlackSpace T | lifted μ L δ ε w} := by
  intro w₁ hw₁ w₂ hw₂ a b ha hb hab
  obtain ⟨G,K,H,h,hK,hB,hL,hN,hD,hR,hO⟩ := hw₁
  obtain ⟨G',K',H',h',hK',hB',hL',hN',hD',hR',hO'⟩ := hw₂
  refine ⟨a • G + b • G',a • K + b • K',a • H + b • H',a*h+b*h',?_,?_,?_,?_,?_,?_,?_⟩
  · intro i j
    simp [hK i j,hK' i j]
  · rw [← Matrix.fromBlocks_add, ← Matrix.fromBlocks_smul, ← Matrix.fromBlocks_smul]
    exact (hB.smul ha).add (hB'.smul hb)
  · have hmat : (L+μ) • (a • K+b • K') - (a • H+b • H') - (μ*L) • (a • G+b • G') =
        a • ((L+μ) • K-H-(μ*L) • G) + b • ((L+μ) • K'-H'-(μ*L) • G') := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hmat]
    exact (hL.smul ha).add (hL'.smul hb)
  · simpa [hN,hN'] using hab
  · intro c
    change bil (a • w₁.1.1.val + b • w₂.1.1.val) c c = _
    simp only [bil_add,bil_smul,hD,hD',dForm]
    ring
  · intro c
    change bil (a • w₁.1.2.val + b • w₂.1.2.val) c c = _
    simp only [bil_add,bil_smul,hR,hR']
    ring
  · change a*w₁.2+b*w₂.2 = _
    rw [hO,hO',Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul]
    simp only [smul_eq_mul]
    ring

theorem mixture_lifts_to_primal {T : ℕ} (μ L δ ε : ℝ) (w : SlackSpace T)
    (hw : w ∈ mixtures T μ L δ ε) (hD : w.1.1.val.PosSemidef) (hR : w.1.2.val.PosSemidef) :
    ∃ (G K H : Mat T) (h : ℝ), (standardPrimal G K H).Feasible μ L δ h ∧ w.2 = h+ε*G.trace := by
  have hatom : atoms T μ L δ ε ⊆ {w | lifted μ L δ ε w} := by
    rintro _ ⟨z,hz,y,hy,h,rfl⟩
    exact atomic_lift μ L δ ε z hz y hy h
  obtain ⟨G,K,H,h,hK,hB,hL,hN,hDf,hRf,ho⟩ := convexHull_min hatom (lifted_convex μ L δ ε) hw
  refine ⟨G,K,H,h,⟨hK,hB,hL,?_,?_,?_⟩,ho⟩
  · simpa [standardPrimal] using hN
  · intro c
    have h1 : 0 ≤ bil w.1.2.val c c := by simpa only [star_trivial, bil] using hR.2 c
    rw [hRf] at h1
    exact sub_nonneg.mp h1
  · intro c
    have h1 : 0 ≤ bil w.1.1.val c c := by simpa only [star_trivial, bil] using hD.2 c
    rw [hDf, neg_nonneg] at h1
    exact h1

theorem mixture_objective_upper {T : ℕ} (μ L δ ε : ℝ) (hμ : 0 ≤ μ) (hgap : μ < L)
    (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (w : SlackSpace T) (hw : w ∈ mixtures T μ L δ ε)
    (hD : w.1.1.val.PosSemidef) (hR : w.1.2.val.PosSemidef) :
    w.2 ≤ sSup (primalValues T μ L δ) + ε*∑ i : Fin (T+1), (((1+δ)*L)^i.val)^2 := by
  obtain ⟨G,K,H,h,hp,ho⟩ := mixture_lifts_to_primal μ L δ ε w hw hD hR
  rw [ho]
  exact regularized_primal_upper G K H hμ hgap hδ hε hp

end
end FiniteHorizon.Dynamic
