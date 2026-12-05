import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A Slater multiplier from geometric Hahn--Banach, used by the finite-horizon
argument. S is a convex set of (constraint slack, objective). O is the open
strictly positive cone, K the closed positive directions. -/
namespace ConicSeparation
open Set

private theorem nonnegative_slope {a b m : ℝ} (h : ∀ t : ℝ, 0 < t → a < b+t*m) :
    0 ≤ m := by
  by_contra! hm
  let t := (|b-a|+1)/(-m)
  have ht : 0<t := div_pos (by positivity) (neg_pos.mpr hm)
  have eq : t*m = -(|b-a|+1) := by dsimp [t]; field_simp [ne_of_lt hm]
  have hh := h t ht
  linarith [le_abs_self (b-a)]

private theorem intercept_le {a b m : ℝ} (h : ∀ t : ℝ, 0 < t → a < b+t*m) :
    a ≤ b := by
  by_contra! hba
  by_cases hm : 0<m
  · let t := (a-b)/(2*m)
    have ht : 0<t := div_pos (sub_pos.mpr hba) (by positivity)
    have e : t*m=(a-b)/2 := by dsimp [t]; field_simp
    linarith [h t ht]
  · linarith [h 1 (by norm_num)]

/-- No dual multiplier or equality of optimization values is assumed.
The linear functional is normalized by its strictly positive objective
coefficient. Any upper bound on the strictly feasible part yields the
inequality on all of S, including infeasible data. -/
theorem conic_dual_of_slater {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {K O : Set Y} {S : Set (Y × ℝ)} {η : ℝ}
    (hopen : IsOpen O) (hconv : Convex ℝ O) (hsconv : Convex ℝ S)
    (hscale : ∀ y ∈ O, ∀ t : ℝ, 0<t → t • y ∈ O)
    (hrecess : ∀ y ∈ O, ∀ k ∈ K, ∀ t : ℝ, 0<t → y+t • k ∈ O)
    (hfeas : ∃ z ∈ S, z.1 ∈ O)
    (hub : ∀ z ∈ S, z.1 ∈ O → z.2 ≤ η) :
    ∃ P : Y →L[ℝ] ℝ, (∀ k ∈ K, 0 ≤ P k) ∧ ∀ z ∈ S, z.2+P z.1 ≤ η := by
  let U := O ×ˢ Set.Ioi η
  have hd : Disjoint U S := Set.disjoint_left.mpr (by
    intro z hz hs
    exact (not_lt_of_ge (hub z hs hz.1)) hz.2)
  obtain ⟨f, b, hU, hS⟩ := geometric_hahn_banach_open
    (hconv.prod (convex_Ioi η)) (hopen.prod isOpen_Ioi) hsconv hd
  let F : (Y × ℝ) →L[ℝ] ℝ := -f
  let G : Y →L[ℝ] ℝ := F.comp (ContinuousLinearMap.inl ℝ Y ℝ)
  let γ := F (0,1)
  have expand (y : Y) (t : ℝ) : F (y,t) = G y + t*γ := by
    have e : (y,t) = (y,0) + t • ((0,1) : Y × ℝ) := by simp
    rw [e, map_add, map_smul]
    rfl
  have strict (y) (hy : y ∈ O) (t) (ht : η<t) : -b < G y+t*γ := by
    rw [← expand]
    exact neg_lt_neg (hU (y,t) ⟨hy, ht⟩)
  have weak (z) (hz : z ∈ S) : G z.1+z.2*γ ≤ -b := by
    rw [← expand]
    exact neg_le_neg (hS z hz)
  obtain ⟨z₀, hz₀, ho₀⟩ := hfeas
  have hγ : 0<γ := by
    have a := weak z₀ hz₀
    have b' := strict z₀.1 ho₀ (η+1) (by linarith)
    have hb₀ := hub z₀ hz₀ ho₀
    by_contra! hn
    nlinarith only [a,b',mul_nonpos_of_nonneg_of_nonpos
      (show 0 ≤ η+1-z₀.2 by linarith) hn]
  have hG (k) (hk : k ∈ K) : 0≤G k := by
    apply nonnegative_slope (a := -b) (b := G z₀.1+(η+1)*γ)
    intro t ht
    have h := strict _ (hrecess z₀.1 ho₀ k hk t ht) (η+1) (by linarith)
    rw [map_add, map_smul] at h
    change -b < G z₀.1 + t*G k+(η+1)*γ at h
    linarith
  have hlimit : -b ≤ η*γ := by
    apply intercept_le (m := G z₀.1+γ)
    intro t ht
    have h := strict _ (hscale z₀.1 ho₀ t ht) (η+t) (by linarith)
    rw [map_smul] at h
    change -b < t*G z₀.1+(η+t)*γ at h
    linarith
  refine ⟨γ⁻¹ • G, ?_, ?_⟩
  · intro k hk
    exact mul_nonneg (inv_nonneg.mpr hγ.le) (hG _ hk)
  · intro z hz
    change z.2+γ⁻¹*G z.1 ≤ η
    have h := (weak z hz).trans hlimit
    rw [← div_eq_inv_mul, ← le_sub_iff_add_le', div_le_iff₀ hγ]
    linarith
end ConicSeparation
