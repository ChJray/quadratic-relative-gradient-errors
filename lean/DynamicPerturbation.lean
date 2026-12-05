import DynamicCone

/-! A single physical normalization perturbation works uniformly over all
curvatures and all (possibly unbounded) virtual coefficient columns. -/

open scoped BigOperators Matrix Topology
open Filter Set

namespace FiniteHorizon.Dynamic

noncomputable section

def gramFactor {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) : Matrix (Fin T) (Fin T) ℝ :=
  fun i k => ∑ j, C i j * C k j

/-- Existence of one nondegenerate triangular factor simultaneously preserving a
strict inequality over every parameter in a compact set. -/
theorem factor_with_uniform_slack {T : ℕ} {X : Type*} [TopologicalSpace X]
    (P : Matrix (Fin T) (Fin T) ℝ) (hP : P.PosSemidef) (K : Set X) (hK : IsCompact K)
    (f : Matrix (Fin T) (Fin T) ℝ → X → ℝ)
    (hcont : Continuous (fun z : Matrix (Fin T) (Fin T) ℝ × X => f z.1 z.2))
    (hstrict : ∀ x ∈ K, 0 < f P x) :
    ∃ C : Matrix (Fin T) (Fin T) ℝ,
      (∀ i j, j < i → C i j = 0) ∧
      (∀ i j, i.val = 0 ∨ i = j → C i j ≠ 0) ∧
      ∀ x ∈ K, 0 < f (gramFactor C) x := by
  classical
  obtain ⟨B,htri,hgram⟩ := reverse_cholesky P hP
  let C := fun (t : ℝ) (i j : Fin T) =>
    if B i j = 0 ∧ (i.val = 0 ∨ i = j) then t else B i j
  have hC0 : C 0 = B := by
    funext i j
    by_cases hb : B i j = 0 <;> simp [C, hb]
  have hG0 : gramFactor (C 0) = P := by
    rw [hC0]
    exact funext (fun i => funext (fun k => (hgram i k).symm))
  have hc : ∀ i j, Continuous (fun t => C t i j) := by
    intro i j
    by_cases hh : B i j = 0 ∧ (i.val = 0 ∨ i = j) <;> simp [C, hh] <;> fun_prop
  have hg : Continuous (fun t : ℝ => gramFactor (C t)) := by
    apply continuous_pi
    intro i
    apply continuous_pi
    intro k
    exact continuous_finset_sum _ (fun j _ => (hc i j).mul (hc k j))
  have hpair : Continuous (fun z : ℝ × X => f (gramFactor (C z.1)) z.2) :=
    hcont.comp ((hg.comp continuous_fst).prodMk continuous_snd)
  have hevent : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ K, 0 < f (gramFactor (C t)) x := by
    apply hK.eventually_forall_of_forall_eventually
    intro x hx
    apply hpair.continuousAt.eventually (lt_mem_nhds ?_)
    simpa only [hG0] using hstrict x hx
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,htest⟩ := (hpos.and (hevent.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨C t, ?_, ?_, htest⟩
  · intro i j hij
    have h1 : i.val ≠ 0 := by omega
    have h2 : i ≠ j := (ne_of_gt hij)
    simp [C, h1, h2, htri i j hij]
  · intro i j hi
    by_cases hb : B i j = 0 <;> simp [C, hb, hi, ht.ne']

/-- An arbitrarily small factor change spends the strict quadratic slack over
a compact curvature interval. Homogeneity removes the unit-norm restriction. -/
theorem factor_for_strict_quadratic {T n : ℕ}
    (P : Matrix (Fin T) (Fin T) ℝ) (hP : P.PosSemidef) (μ L : ℝ)
    (f : Matrix (Fin T) (Fin T) ℝ → ℝ → (Fin n → ℝ) → ℝ)
    (hcont : Continuous (fun z : Matrix (Fin T) (Fin T) ℝ × (ℝ × (Fin n → ℝ)) =>
      f z.1 z.2.1 z.2.2))
    (hscale : ∀ M z a x, f M z (a • x) = a^2 * f M z x)
    (hstrict : ∀ z ∈ Icc μ L, ∀ x ≠ 0, 0 < f P z x) :
    ∃ C : Matrix (Fin T) (Fin T) ℝ,
      (∀ i j, j < i → C i j = 0) ∧
      (∀ i j, i.val = 0 ∨ i = j → C i j ≠ 0) ∧
      ∀ z ∈ Icc μ L, ∀ x, 0 ≤ f (gramFactor C) z x := by
  let K := Icc μ L ×ˢ Metric.sphere (0 : Fin n → ℝ) 1
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_sphere _ _)
  have hpos : ∀ x ∈ K, 0 < f P x.1 x.2 := by
    rintro ⟨z,x⟩ ⟨hz,hx⟩
    apply hstrict z hz x
    intro hh
    simp [hh] at hx
  obtain ⟨C,h1,h2,h3⟩ := factor_with_uniform_slack P hP K hk
    (fun M x => f M x.1 x.2) hcont hpos
  refine ⟨C,h1,h2,?_⟩
  intro z hz x
  by_cases hx : x = 0
  · subst x
    simpa using (hscale (gramFactor C) z 0 (0 : Fin n → ℝ)).symm.le
  · let y := ‖x‖⁻¹ • x
    have hy : y ∈ Metric.sphere (0 : Fin n → ℝ) 1 := by
      simpa only [Metric.mem_sphere, dist_zero_right] using (norm_smul_inv_norm (𝕜 := ℝ) hx)
    have hh := (h3 (z,y) ⟨hz,hy⟩).le
    have he : x = ‖x‖ • y := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x).symm
    calc
      0 ≤ ‖x‖^2 * f (gramFactor C) z y := mul_nonneg (sq_nonneg _) hh
      _ = f (gramFactor C) z x := (hscale _ _ _ _).symm.trans (congrArg _ he.symm)

end

end FiniteHorizon.Dynamic
