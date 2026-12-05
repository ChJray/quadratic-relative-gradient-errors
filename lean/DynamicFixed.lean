import Dynamic
import DynamicMoments

/-! A feasible point of the primal SDP produces one simultaneous fixed-oracle
obstruction for all normalized degree-at-most-T polynomials in the monomial basis. -/

open scoped BigOperators Matrix InnerProductSpace

namespace FiniteHorizon.Dynamic

noncomputable section

variable {ι κ : Type*} [Fintype ι]

/-- Coefficient-side data of the SDP. The error constraint is the quadratic
form of D(H); the lower-bound constraint is the quadratic form of H₀-hbbᵀ. -/
structure PrimalData (ι κ : Type*) [Fintype ι] where
  H₀ : Matrix ι ι ℝ
  H₁ : Matrix ι ι ℝ
  H₂ : Matrix ι ι ℝ
  S : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)
  M : (κ → ℝ) →ₗ[ℝ] (ι → ℝ)
  b : (ι → ℝ) →ₗ[ℝ] ℝ
  e₀ : ι → ℝ

def PrimalData.Feasible (p : PrimalData ι κ) (μ L δ h : ℝ) : Prop :=
  (∀ i j, p.H₁ i j = p.H₁ j i) ∧
  (Matrix.fromBlocks p.H₀ p.H₁ p.H₁ p.H₂).PosSemidef ∧
  ((L+μ) • p.H₁ - p.H₂ - (μ*L) • p.H₀).PosSemidef ∧
  p.e₀ ⬝ᵥ (p.H₀ *ᵥ p.e₀) = 1 ∧
  (∀ x, h * (p.b x)^2 ≤ x ⬝ᵥ (p.H₀ *ᵥ x)) ∧
  ∀ c, let u := p.S c; let w := p.M c
    w ⬝ᵥ (p.H₀ *ᵥ w) - 2 * (w ⬝ᵥ (p.H₁ *ᵥ u)) +
      (1-δ^2) * (u ⬝ᵥ (p.H₂ *ᵥ u)) ≤ 0

/-- Feasible moments have a single fixed realization satisfying every column
recurrence and every normalized terminal lower bound. -/
theorem fixed_instance_with_gram (p : PrimalData ι κ) (μ L δ h : ℝ)
    (hgap : μ < L) (hδ : 0 ≤ δ) (hp : p.Feasible μ L δ h) :
    ∃ (Y : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι))
      (A E : Module.End ℝ (EuclideanSpace ℝ (ι ⊕ ι))),
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) ∧
      (∀ x, μ * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ ∧ ⟪x, A x⟫_ℝ ≤ L * ‖x‖^2) ∧
      (∀ x, ‖E x‖ ≤ δ * ‖x‖) ∧ ‖Y p.e₀‖^2 = 1 ∧
      (∀ c, (A + E.comp A) (Y (p.S c)) = Y (p.M c)) ∧
      (∀ x, p.b x = 1 → h ≤ ‖Y x‖^2) ∧
      ∀ x y, ⟪Y x, Y y⟫_ℝ = x ⬝ᵥ (p.H₀ *ᵥ y) := by
  obtain ⟨hs,hblock,hloc,hn,hr,hd⟩ := hp
  obtain ⟨Y,A,has,hb,hm⟩ := three_moment_realization _ _ _ μ L hgap hs hblock hloc
  let U := (A.comp Y).comp p.S
  let W := Y.comp p.M - U
  have herror : ∀ x, ‖W x‖^2 ≤ δ^2 * ‖U x‖^2 := by
    intro c
    change ‖Y (p.M c) - A (Y (p.S c))‖^2 ≤ δ^2 * ‖A (Y (p.S c))‖^2
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm (Y (p.M c)) (A (Y (p.S c)))]
    rw [(hm _ _).1, (hm _ _).2.1, (hm _ _).2.2]
    have hh := hd c
    dsimp only at hh
    linarith
  obtain ⟨E,he,hew⟩ := fixed_contraction U W δ hδ herror
  refine ⟨Y,A,E,has,hb,he,?_,?_,?_,fun x y => (hm x y).1⟩
  · rw [← real_inner_self_eq_norm_sq, (hm _ _).1, hn]
  · intro c
    change A (Y (p.S c)) + E (U c) = Y (p.M c)
    rw [hew]
    exact add_sub_cancel _ _
  · intro x hx
    have hh := hr x
    rw [hx, one_pow, mul_one, ← (hm _ _).1, real_inner_self_eq_norm_sq] at hh
    exact hh

theorem fixed_instance_of_primal (p : PrimalData ι κ) (μ L δ h : ℝ)
    (hgap : μ < L) (hδ : 0 ≤ δ) (hp : p.Feasible μ L δ h) :
    ∃ (Y : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι))
      (A E : Module.End ℝ (EuclideanSpace ℝ (ι ⊕ ι))),
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) ∧
      (∀ x, μ * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ ∧ ⟪x, A x⟫_ℝ ≤ L * ‖x‖^2) ∧
      (∀ x, ‖E x‖ ≤ δ * ‖x‖) ∧ ‖Y p.e₀‖^2 = 1 ∧
      (∀ c, (A + E.comp A) (Y (p.S c)) = Y (p.M c)) ∧
      ∀ x, p.b x = 1 → h ≤ ‖Y x‖^2 := by
  obtain ⟨Y,A,E,hs,hb,he,hn,hrec,hbound,_⟩ := fixed_instance_with_gram p μ L δ h hgap hδ hp
  exact ⟨Y,A,E,hs,hb,he,hn,hrec,hbound⟩

/-- Monomial bases need only these two identities for each degree: S retains
that column, M sends it to the next one. The test vectors are coordinate units
for the usual monomial indexing and may also be embedded in a larger basis. -/
theorem fixed_polynomial_obstruction (p : PrimalData ι κ) (μ L δ h : ℝ)
    (T : ℕ) (basisCol : ℕ → ι → ℝ) (callCol : ℕ → κ → ℝ)
    (hgap : μ < L) (hδ : 0 ≤ δ) (hp : p.Feasible μ L δ h)
    (hzero : basisCol 0 = p.e₀) (hb0 : p.b p.e₀ = 1)
    (hcol : ∀ j < T, p.S (callCol j) = basisCol j ∧ p.M (callCol j) = basisCol (j+1)
      ∧ p.b (basisCol (j+1)) = 0) :
    ∃ (A E : Module.End ℝ (EuclideanSpace ℝ (ι ⊕ ι))) (v : EuclideanSpace ℝ (ι ⊕ ι)),
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) ∧
      (∀ x, μ * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ ∧ ⟪x, A x⟫_ℝ ≤ L * ‖x‖^2) ∧
      (∀ x, ‖E x‖ ≤ δ * ‖x‖) ∧ ‖v‖^2 = 1 ∧
      ∀ q : ℕ → ℝ, h ≤ ‖v + weightedPrefix q (fun i => powers (A + E.comp A) v (i+1)) T‖^2 := by
  obtain ⟨Y,A,E,has,hb,he,hn,hrec,hbound⟩ := fixed_instance_of_primal p μ L δ h hgap hδ hp
  let B := A + E.comp A
  let v := Y p.e₀
  have hpow : ∀ i ≤ T, powers B v i = Y (basisCol i) := by
    intro i hi
    induction i with
    | zero => simp [powers, hzero, v]
    | succ i ih =>
      obtain ⟨hS,hM,_⟩ := hcol i (by omega)
      rw [powers, ih (by omega), ← hS, hrec, hM]
  refine ⟨A,E,v,has,hb,he,hn,?_⟩
  intro q
  let coeff : ι → ℝ := p.e₀ + ∑ i ∈ Finset.range T, q i • basisCol (i+1)
  have hnorm : p.b coeff = 1 := by
    simp only [coeff, map_add, map_sum, map_smul, hb0]
    rw [Finset.sum_eq_zero (fun i hi => by rw [(hcol i (Finset.mem_range.mp hi)).2.2, smul_zero]), add_zero]
  have hterm : Y coeff = v + weightedPrefix q (fun i => powers B v (i+1)) T := by
    simp only [coeff, map_add, map_sum, map_smul, v, weightedPrefix]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [hpow (i+1) (Finset.mem_range.mp hi)]
  exact hterm ▸ hbound coeff hnorm

end

end FiniteHorizon.Dynamic
