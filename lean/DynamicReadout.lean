import DynamicDualSound

open scoped BigOperators Matrix InnerProductSpace Topology
open Filter

namespace FiniteHorizon.Dynamic

noncomputable section

/-- Normalized affine slices of a continuous homogeneous quadratic test all
directions, including directions of zero initial displacement. -/
theorem extend_from_normalized_anchor {n : ℕ} (f : (Fin (n+1) → ℝ) → ℝ)
    (hc : Continuous f) (hh : ∀ s x, f (s • x) = s^2 * f x)
    (hn : ∀ x, x 0 = 1 → 0 ≤ f x) : ∀ x, 0 ≤ f x := by
  have hnonzero : ∀ x, x 0 ≠ 0 → 0 ≤ f x := by
    intro x hx
    have hn1 : ((x 0)⁻¹ • x) 0 = 1 := by simp [hx]
    have hh1 := hn _ hn1
    rw [hh] at hh1
    exact nonneg_of_mul_nonneg_right hh1 (sq_pos_of_ne_zero (inv_ne_zero hx))
  intro x
  by_cases hx : x 0 ≠ 0
  · exact hnonzero x hx
  · push_neg at hx
    let u := fun (s : ℝ) (i : Fin (n+1)) => if i = 0 then s else x i
    have hcu : Continuous u := by
      apply continuous_pi
      intro i
      by_cases h : i = 0 <;> simp [u,h] <;> fun_prop
    have he : u 0 = x := by
      funext i
      by_cases h : i = 0 <;> simp [u,h,hx]
    have hlim : Tendsto (fun t => f (u t)) (𝓝[>] (0:ℝ)) (𝓝 (f x)) := by
      rw [← he]
      exact (hc.comp hcu).continuousAt.mono_left nhdsWithin_le_nhds
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    intro t
    by_cases h : t = 0
    · subst t
      by_contra! hbad
      have hnbr : ∀ᶠ s : ℝ in 𝓝[>] 0, f (u s) < 0 :=
        hlim.eventually (gt_mem_nhds (by simpa only [he] using hbad))
      have hp : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
      obtain ⟨s,hs,hneg⟩ := (hp.and hnbr).exists
      exact (not_lt_of_ge (hnonzero (u s) (by simpa [u] using hs.ne'))) hneg
    · exact hnonzero (u t) (by simpa [u] using h)

/-- Concrete coordinates of the normalized rank-one readout. -/
theorem anchored_psd_readout {n : ℕ} (Q : Matrix (Fin (n+1)) (Fin (n+1)) ℝ)
    (hQ : Q.PosSemidef) (h0 : Q 0 0 = 1) (y : Fin (n+1) → ℝ) :
    (∑ i, Q i 0 * y i)^2 ≤ y ⬝ᵥ (Q *ᵥ y) := by
  obtain ⟨u,hu⟩ := psd_gram_columns Q hQ
  have hn : ‖u 0‖^2 = 1 := by rw [← real_inner_self_eq_norm_sq, hu, h0]
  have hrepr : ⟪synthesis u y,u 0⟫_ℝ = ∑ i, Q i 0 * y i := by
    simp [synthesis, sum_inner, real_inner_smul_left, hu, mul_comm]
  have htotal : ‖synthesis u y‖^2 = y ⬝ᵥ (Q *ᵥ y) := by
    rw [← real_inner_self_eq_norm_sq, gram_synthesis]
    simp only [hu]
  have hnorm := abs_real_inner_le_norm (synthesis u y) (u 0)
  have hs := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hnorm
  simpa only [mul_pow,hn,mul_one,sq_abs,hrepr,htotal] using hs

/-- A trace regularizer supplies the strict slack needed by the compiler. -/
theorem strict_slack_of_regularized_dual {T : ℕ} (δ η ε μ L : ℝ) (hε : 0 < ε)
    (P : Matrix (Fin T) (Fin T) ℝ) (Q : Matrix (Fin (T+1)) (Fin (T+1)) ℝ)
    (hQ : Q.PosSemidef) (h0 : Q 0 0 = 1)
    (hd : ∀ z ∈ Set.Icc μ L, ∀ y : Fin (T+1) → ℝ,
      y ⬝ᵥ (Q *ᵥ y) + ε*(∑ i, (y i)^2) ≤ η*(y 0)^2 +
        pairing P (fun i k =>
          (y i.succ-z*y i.castSucc)*(y k.succ-z*y k.castSucc) -
            δ^2*(z*y i.castSucc)*(z*y k.castSucc))) :
    ∀ z ∈ Set.Icc μ L, ∀ y ≠ 0, 0 < dualSlack δ η (fun i => Q i 0) P z y := by
  intro z hz y hy
  have hex : ∃ i, y i ≠ 0 := by
    by_contra! h
    exact hy (funext h)
  obtain ⟨i,hi⟩ := hex
  have hpositive : 0 < ∑ j, (y j)^2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero hi⟩
  have hscale := mul_pos hε hpositive
  have hq := anchored_psd_readout Q hQ h0 y
  have hh := hd z hz y
  unfold dualSlack
  linarith

end

end FiniteHorizon.Dynamic
