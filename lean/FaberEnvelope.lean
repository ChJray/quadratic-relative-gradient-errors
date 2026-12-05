import FaberCandidate
import FaberScalar
import PolynomialPolicy

namespace QuadraticRate
open Polynomial
noncomputable section

/-- Explicit inputs at the two real exterior points and in the energy coordinates.
The scale property is required only on the large-radius branch. -/
structure FaberInputs (μ L δ r : ℝ) where
  F : ℕ → ℝ[X]
  degree : ∀ j, (F j).natDegree ≤ j
  energy : ∀ j, EnergyFaber (F j) μ L δ
  near_lower : ∀ j, (r^j)⁻¹-r ≤ |(F j).eval 0|
  small_similarity : r ≤ 2/3 → Real.sqrt (L/μ) ≤ (1+r)/(1-r)
  large_scale : 2/3 < r → ∃ s : ℝ, 0<s ∧ s/(μ*(1-δ)) ≤ 325/36 ∧
    ∀ j, |(F j).eval 0| ≤ (r^j)⁻¹+1 ∧ ((r^j)⁻¹)^3-1 ≤ |(F j).eval (-s)|

private theorem filtered_cap (μ L δ r s : ℝ) (hr : 0<r) (hr1 : r<1)
    (hm : 0<μ) (hd : δ<1) (hs : 0<s) (ha : s/(μ*(1-δ)) ≤ 325/36)
    (H : FaberInputs μ L δ r) (he : ∀ j, |(H.F j).eval 0| ≤ (r^j)⁻¹+1 ∧
      ((r^j)⁻¹)^3-1 ≤ |(H.F j).eval (-s)|)
    (k n : ℕ) (ht : 5/2 ≤ (r^(k+1))⁻¹) :
    FixedPolynomialCap (k+n) μ L δ (envelopeK*r^n/(1-r^(n+1))) := by
  let F := H.F (k+1)
  let G := H.F n
  let f := F.eval (-s)
  let u := F.eval 0
  have ⟨gap,rat⟩ := faber_filter_normalization ht (he _).1 (he _).2
  change |u| < |f| at gap
  change 1+2/|f| ≤ (133/89)*|1-u/f| at rat
  obtain ⟨nz,inv⟩ := faber_inverse n hr hr1 (H.near_lower n)
  have nhi : G.eval 0≠0 := abs_pos.mp nz
  have base := large_candidate hm hd hs (k+1) n F G (H.degree _) (H.degree _)
    (H.energy _) (H.energy _) gap nhi
  change FixedPolynomialCap (k+n) μ L δ _ at base
  apply cap_mono base
  let a := μ*(1-δ)
  have a0 : 0<a := mul_pos hm (sub_pos.mpr hd)
  have sc := faber_scale hs a0 ha
  have num : 1-u/f≠0 := by
    intro z
    have z' : u/f=1 := by linarith
    have f0 := abs_pos.mp ((abs_nonneg _).trans_lt gap)
    exact gap.ne (congrArg abs ((div_eq_one_iff_eq f0).mp z'))
  have rat' := (div_le_iff₀ (abs_pos.mpr num)).mpr rat
  change Real.sqrt (s/(4*μ*(1-δ))) * (2*(1+2/|f|)) /
    (|1-u/f| * |G.eval 0|) ≤ _
  calc
    _ = (2*Real.sqrt (s/(4*a)))*((1+2/|f|)/|1-u/f|)*|(G.eval 0)|⁻¹ := by
      simp only [a,div_eq_mul_inv,mul_inv_rev]; ring_nf
    _ ≤ (Real.sqrt 325/6)*(133/89)*(r^n/(1-r^(n+1))) := by
      apply mul_le_mul _ inv (inv_nonneg.mpr (abs_nonneg _)) (by positivity)
      exact mul_le_mul sc rat' (by positivity) (by positivity)
    _ = _ := by unfold envelopeK; ring

/-- A single residual polynomial works for every fixed admissible operator and real vector.
Its degree, anchor normalization and error constant all hold for every horizon, including zero. -/
theorem faber_polynomial_envelope {μ L δ r : ℝ} (hm : 0<μ) (hL : μ<L) (hd : δ<1)
    (hr : 0<r) (hr1 : r<1) (H : FaberInputs μ L δ r) (T : ℕ) :
    FixedPolynomialCap T μ L δ (14*r^T) := by
  rcases le_or_gt r (2/3) with small|large
  · obtain ⟨pos,inv⟩ := faber_inverse T hr hr1 (H.near_lower T)
    let k := Real.sqrt (L/μ)
    have cand := cap_min (small_candidate hm (hm.trans hL).le T (H.F T) (H.degree T)
      (H.energy T) (abs_pos.mp pos))
    apply cap_mono cand
    let y := min 1 (2*k/|(H.F T).eval 0|)
    have haux : y≤(2*k)*r^T/(1-r^(T+1)) := by
      apply (min_le_right _ _).trans
      simpa only [div_eq_mul_inv,mul_assoc] using mul_le_mul_of_nonneg_left inv
        (show 0≤2*k by dsimp [k]; positivity)
    exact (small_radius T hr small (H.small_similarity small) (min_le_left _ _) haux).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hr.le T))
  · obtain ⟨s,hs,sc,ext⟩ := H.large_scale large
    obtain ⟨k,lower,upper⟩ := faber_cutoff hr hr1
    let R : ℕ→ℝ := fun j => if k≤j then min 1 (envelopeK*r^(j-k)/(1-r^((j-k)+1))) else 1
    have feasible : FixedPolynomialCap T μ L δ (R T) := by
      by_cases h : k≤T
      · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le h
        simpa [R] using cap_min (filtered_cap μ L δ r s hr hr1 hm hd hs sc H ext k n upper)
      · simpa [R,h] using cap_anchor T μ L δ
    apply cap_mono feasible
    apply envelope_after_cutoff R k T hr hr1 lower
    · intro j; dsimp [R]; split <;> simp
    · intro j; simp [R]

/-- Finite-dimensional deterministic fixed and changing minimax values in the original squared game. -/
theorem faber_game_envelope {μ L δ r : ℝ} (hm : 0<μ) (hL : μ<L) (hd0 : 0<δ)
    (hd : δ<1) (hr : 0<r) (hr1 : r<1) (H : FaberInputs μ L δ r) (T : ℕ) :
    sInf (FiniteHorizon.Dynamic.fixedGuarantees T μ L δ) ≤ (14*r^T)^2 ∧
    sInf (FiniteHorizon.Dynamic.changingGuarantees T μ L δ) ≤ (14*r^T)^2 ∧
    sSup (FiniteHorizon.Dynamic.primalValues T μ L δ) ≤ (14*r^T)^2 := by
  obtain ⟨p,p0,deg,bound⟩ := faber_polynomial_envelope hm hL hd hr hr1 H T
  exact ICML.PolynomialPolicy.value_upper_of_fixed hm hL hd0
    (ICML.PolynomialPolicy.fixed_polynomial_guarantee p deg p0 bound)

end
end QuadraticRate
