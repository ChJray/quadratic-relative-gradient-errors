import DynamicResistGame
open scoped BigOperators Matrix InnerProductSpace
namespace FiniteHorizon.Dynamic
noncomputable section
variable {ι κ : Type} [Fintype ι]

theorem equal_moment_realization (H₀ H₁ H₂ : Matrix ι ι ℝ) (μ : ℝ)
    (hblock : (Matrix.fromBlocks H₀ H₁ H₁ H₂).PosSemidef)
    (hloc : ((μ+μ) • H₁ - H₂ - (μ*μ) • H₀).PosSemidef) :
    ∃ (Y : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι))
      (A : EuclideanSpace ℝ (ι ⊕ ι) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι)),
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) ∧
      (∀ x, μ * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ ∧ ⟪x, A x⟫_ℝ ≤ μ * ‖x‖^2) ∧
      ∀ x y, ⟪Y x, Y y⟫_ℝ = x ⬝ᵥ (H₀ *ᵥ y) ∧
        ⟪Y x, A (Y y)⟫_ℝ = x ⬝ᵥ (H₁ *ᵥ y) ∧
        ⟪A (Y x), A (Y y)⟫_ℝ = x ⬝ᵥ (H₂ *ᵥ y) := by
  obtain ⟨g, hg⟩ := psd_gram_columns _ hblock
  let u := fun i : ι => g (Sum.inl i)
  let z := fun i : ι => g (Sum.inr i)
  have huu : ∀ i j, ⟪u i, u j⟫_ℝ = H₀ i j := fun i j => hg (.inl i) (.inl j)
  have huz : ∀ i j, ⟪u i, z j⟫_ℝ = H₁ i j := fun i j => hg (.inl i) (.inr j)
  have hzz : ∀ i j, ⟪z i, z j⟫_ℝ = H₂ i j := fun i j => hg (.inr i) (.inr j)
  have h₀ : ∀ x y, ⟪synthesis u x, synthesis u y⟫_ℝ = x ⬝ᵥ (H₀ *ᵥ y) := by
    intro x y
    simp only [gram_synthesis, huu]
  have h₁ : ∀ x y, ⟪synthesis u x, synthesis z y⟫_ℝ = x ⬝ᵥ (H₁ *ᵥ y) := by
    intro x y
    simp only [gram_synthesis, huz]
  have h₂ : ∀ x y, ⟪synthesis z x, synthesis z y⟫_ℝ = x ⬝ᵥ (H₂ *ᵥ y) := by
    intro x y
    simp only [gram_synthesis, hzz]
  have eqn (x : ι→ℝ) : synthesis z x=μ • synthesis u x := by
    have hh := hloc.2 x
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, ← h₀, ← h₁, ← h₂] at hh
    apply sub_eq_zero.mp
    apply norm_eq_zero.mp
    have id := real_inner_self_eq_norm_sq (synthesis z x-μ • synthesis u x)
    simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
      real_inner_comm (synthesis z x) (synthesis u x)] at id
    rw [←real_inner_comm (synthesis u x) (synthesis z x)] at hh
    nlinarith only [hh,id,norm_nonneg (synthesis z x-μ • synthesis u x)]
  let A := μ • (LinearMap.id : Module.End ℝ (EuclideanSpace ℝ (ι ⊕ ι)))
  refine ⟨synthesis u,A,?_,?_,?_⟩
  · intro x y; exact (real_inner_smul_left ..).trans (real_inner_smul_right ..).symm
  · intro x; change _ ≤ ⟪x,μ • x⟫_ℝ ∧ ⟪x,μ • x⟫_ℝ ≤ _
    simp only [real_inner_smul_right,real_inner_self_eq_norm_sq,le_refl,and_self]
  · intro x y
    change _ ∧ ⟪synthesis u x,μ • synthesis u y⟫_ℝ=_ ∧ ⟪μ • synthesis u x,μ • synthesis u y⟫_ℝ=_
    rw [←eqn x,←eqn y]
    exact ⟨h₀ _ _,h₁ _ _,h₂ _ _⟩

theorem equal_fixed_instance_with_gram (p : PrimalData ι κ) (μ δ h : ℝ)
    (hδ : 0 ≤ δ) (hp : p.Feasible μ μ δ h) :
    ∃ (Y : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι))
      (A E : Module.End ℝ (EuclideanSpace ℝ (ι ⊕ ι))),
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) ∧
      (∀ x, μ * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ ∧ ⟪x, A x⟫_ℝ ≤ μ * ‖x‖^2) ∧
      (∀ x, ‖E x‖ ≤ δ * ‖x‖) ∧ ‖Y p.e₀‖^2 = 1 ∧
      (∀ c, (A + E.comp A) (Y (p.S c)) = Y (p.M c)) ∧
      (∀ x, p.b x = 1 → h ≤ ‖Y x‖^2) ∧
      ∀ x y, ⟪Y x, Y y⟫_ℝ = x ⬝ᵥ (p.H₀ *ᵥ y) := by
  obtain ⟨hs,hblock,hloc,hn,hr,hd⟩ := hp
  obtain ⟨Y,A,has,hb,hm⟩ := equal_moment_realization _ _ _ μ hblock hloc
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

theorem equal_fixed_instance_of_primal (p : PrimalData ι κ) (μ δ h : ℝ)
    (hδ : 0 ≤ δ) (hp : p.Feasible μ μ δ h) :
    ∃ (Y : (ι → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (ι ⊕ ι))
      (A E : Module.End ℝ (EuclideanSpace ℝ (ι ⊕ ι))),
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) ∧
      (∀ x, μ * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ ∧ ⟪x, A x⟫_ℝ ≤ μ * ‖x‖^2) ∧
      (∀ x, ‖E x‖ ≤ δ * ‖x‖) ∧ ‖Y p.e₀‖^2 = 1 ∧
      (∀ c, (A + E.comp A) (Y (p.S c)) = Y (p.M c)) ∧
      ∀ x, p.b x = 1 → h ≤ ‖Y x‖^2 := by
  obtain ⟨Y,A,E,hs,hb,he,hn,hrec,hbound,_⟩ := equal_fixed_instance_with_gram p μ δ h hδ hp
  exact ⟨Y,A,E,hs,hb,he,hn,hrec,hbound⟩

/-- Monomial bases need only these two identities for each degree: S retains
that column, M sends it to the next one. The test vectors are coordinate units
for the usual monomial indexing and may also be embedded in a larger basis. -/
theorem equal_fixed_polynomial_obstruction (p : PrimalData ι κ) (μ δ h : ℝ)
    (T : ℕ) (basisCol : ℕ → ι → ℝ) (callCol : ℕ → κ → ℝ)
    (hδ : 0 ≤ δ) (hp : p.Feasible μ μ δ h)
    (hzero : basisCol 0 = p.e₀) (hb0 : p.b p.e₀ = 1)
    (hcol : ∀ j < T, p.S (callCol j) = basisCol j ∧ p.M (callCol j) = basisCol (j+1)
      ∧ p.b (basisCol (j+1)) = 0) :
    ∃ (A E : Module.End ℝ (EuclideanSpace ℝ (ι ⊕ ι))) (v : EuclideanSpace ℝ (ι ⊕ ι)),
      (∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) ∧
      (∀ x, μ * ‖x‖^2 ≤ ⟪x, A x⟫_ℝ ∧ ⟪x, A x⟫_ℝ ≤ μ * ‖x‖^2) ∧
      (∀ x, ‖E x‖ ≤ δ * ‖x‖) ∧ ‖v‖^2 = 1 ∧
      ∀ q : ℕ → ℝ, h ≤ ‖v + weightedPrefix q (fun i => powers (A + E.comp A) v (i+1)) T‖^2 := by
  obtain ⟨Y,A,E,has,hb,he,hn,hrec,hbound⟩ := equal_fixed_instance_of_primal p μ δ h hδ hp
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


private def equalUnitNat (n i : ℕ) : Fin n → ℝ :=
  if hi : i<n then Pi.single ⟨i,hi⟩ 1 else 0



/-- The hard fixed oracle and displacement depend only on the feasible primal
point, before any particular adaptive policy or random seed is chosen. -/
theorem equal_standard_hard_instance {T : ℕ} (μ δ h : ℝ) (hδ : 0≤δ)
    (hp : h ∈ primalValues T μ μ δ) :
    ∃ (A E : Module.End ℝ (HardSpace T)) (v : HardSpace T), A.IsSymmetric ∧
      (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ μ*‖x‖^2) ∧
      (∀ x, ‖E x‖ ≤ δ*‖x‖) ∧ ‖v‖^2=1 ∧
      (∀ q : ℕ → ℝ, h ≤ ‖v + weightedPrefix q (fun i => powers (A+E.comp A) v (i+1)) T‖^2) := by
  obtain ⟨G,K,H,hf⟩ := hp
  let p := standardPrimal G K H
  have hc (i : ℕ) (hi : i<T) :
      p.S (equalUnitNat T i) = equalUnitNat (T+1) i ∧
      p.M (equalUnitNat T i) = equalUnitNat (T+1) (i+1) ∧ p.b (equalUnitNat (T+1) (i+1)) = 0 := by
    have hj : i<T+1 := by omega
    have hk : i+1<T+1 := by omega
    have hpos : (⟨i+1,hk⟩ : Fin (T+1)) ≠ 0 := by intro hh; exact Nat.succ_ne_zero i (congrArg Fin.val hh)
    refine ⟨?_,?_,?_⟩
    · simpa [p,standardPrimal,equalUnitNat,hi,hj] using (standard_columns (⟨i,hi⟩ : Fin T)).1
    · simpa [p,standardPrimal,equalUnitNat,hi,hk] using (standard_columns (⟨i,hi⟩ : Fin T)).2
    · simp [p,standardPrimal,equalUnitNat,hk,Ne.symm hpos]
  exact equal_fixed_polynomial_obstruction p μ δ h T (equalUnitNat (T+1)) (equalUnitNat T) hδ hf
      (by simp [equalUnitNat,p,standardPrimal]) (by simp [p,standardPrimal]) hc

end
end FiniteHorizon.Dynamic
