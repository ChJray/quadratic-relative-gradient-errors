import PlateauBarrier

noncomputable section
namespace ICML.PlateauBarrier
open scoped Polynomial
open Metric Set Polynomial ICML.PlateauPower

/-- Real part of the explicit two-power barrier on a circle of radius Rm. -/
theorem barrier_circle_upper {m s p C D R : ℝ} (hm : 0 < m) (hs : 0 ≤ s)
    (hsp : s ≤ p) (hC : 0 < C) (hD : 0 < D) (hR : 2 ≤ R)
    {z : ℂ} (hz : ‖z‖ = R*m) :
    (barrier m s p C D z).re ≤ (C*(2^p+D*2^(p-s)))*(R*m)^p := by
  have hRm : 0 < R*m := mul_pos (by linarith) hm
  have hmRm : m ≤ R*m := by nlinarith only [mul_nonneg (show 0 ≤ R-1 by linarith) hm.le]
  have hr : ‖(m:ℂ)-z‖ ≤ 2*(R*m) := by
    have h := norm_sub_le (m:ℂ) z
    rw [Complex.norm_of_nonneg hm.le, hz] at h
    linarith
  have power (a : ℝ) (ha : 0 ≤ a) : (((m:ℂ)-z)^(a:ℂ)).re ≤ 2^a*(R*m)^a := by
    have h := (Complex.re_le_norm (((m:ℂ)-z)^(a:ℂ))).trans_eq (Complex.norm_cpow_real _ a)
    exact (h.trans (Real.rpow_le_rpow (norm_nonneg _) hr ha)).trans_eq (Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hRm.le)
  simp only [barrier, Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have h₁ := power p (hs.trans hsp)
  have h₂ := power (p-s) (sub_nonneg.mpr hsp)
  have h₃ := Real.rpow_le_rpow hm.le hmRm hs
  have hpart : m^s * (((m:ℂ)-z)^((p-s:ℝ):ℂ)).re ≤
      (R*m)^s * (2^(p-s)*(R*m)^(p-s)) := by
    calc
      _ ≤ m^s * (2^(p-s)*(R*m)^(p-s)) := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hm.le _)
      _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)
  have heq : (R*m)^s * (R*m)^(p-s) = (R*m)^p := by
    rw [← Real.rpow_add hRm]; congr 1; ring
  calc
    _ ≤ C*(2^p*(R*m)^p + D*((R*m)^s*(2^(p-s)*(R*m)^(p-s)))) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      have h := mul_le_mul_of_nonneg_left hpart hD.le
      linarith
    _ = _ := by rw [← heq]; ring

/-- Pure boundary geometry on the graded disks implies the scalar estimate,
with no Green function as an input. -/
theorem circle_growth_of_boundary {δ s p : ℝ} (hd : 0 < δ) (hd1 : δ < 1)
    (hs : 0 ≤ s) (hsp : s ≤ p) (geo : BoundaryGeometry δ s p) : CircleGrowth δ s p := by
  obtain ⟨K,C,D,r,m₀,hK,hC,hD,hr,hm₀,hgeo⟩ := geo
  let A := max (2*K) (1/(1-δ))
  let B := C*(2^p+D*2^(p-s))
  have hA : 0 < A := (mul_pos (by norm_num) hK).trans_le (le_max_left _ _)
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨A^s,B,r,m₀,Real.rpow_pos_of_pos hA _,hB,hr,hm₀,?_⟩
  intro m T R hm hmo hR hloc P hdeg hn z hz
  obtain ⟨cut,touch⟩ := hgeo m hm hmo
  have hRpos : 0 < R := by linarith
  have hRm := mul_pos hRpos hm
  have hmRm : m ≤ R*m := by nlinarith only [mul_nonneg (show 0 ≤ R-1 by linarith) hm.le]
  have hdist : ‖(m:ℂ)-z‖ ≤ (R+1)*m := by
    have h := norm_sub_le (m:ℂ) z
    rw [Complex.norm_of_nonneg hm.le, hz] at h
    linarith
  have hmag : (A*R)^s = A^s*R^s := Real.mul_rpow hA.le hRpos.le
  by_cases hk : z ∈ Set.range (node (m:=m) δ s)
  · obtain ⟨a,rfl⟩ := hk
    have hl : 0 < curvature a := hm.trans_le a.1.property.1
    have hb : beta δ s a ≤ δ := by
      unfold beta
      nlinarith only [mul_nonneg hd.le (weight_pos (s:=s) hm a).le]
    have hratio : (1-δ)*curvature a ≤ ‖node δ s a‖ := by
      have h := norm_sub_norm_le (curvature a : ℂ) (node δ s a)
      rw [Complex.norm_of_nonneg hl.le, norm_sub_rev] at h
      linarith [node_disk hm hd hs a, mul_le_mul_of_nonneg_left hb hl.le]
    have hg : curvature a / m ≤ A*R := by
      rw [hz] at hratio
      have H := mul_le_mul_of_nonneg_right (le_max_right (2*K) (1/(1-δ))) hRm.le
      apply (div_le_iff₀ hm).mpr
      calc
        curvature a ≤ (1/(1-δ))*(R*m) := by
          rw [one_div, ← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr hd1)]
          linarith
        _ ≤ A*(R*m) := H
        _ = _ := by ring
    have hP := hn a
    change (m/curvature a)^s * ‖P.eval (node δ s a)‖ ≤ 1 at hP
    have hW := Real.rpow_pos_of_pos (div_pos hm hl) s
    have hnorm : ‖P.eval (node δ s a)‖ ≤ (curvature a/m)^s := by
      have H : ‖P.eval (node δ s a)‖ ≤ 1 / (m/curvature a)^s :=
        (le_div_iff₀ hW).mpr (by rwa [mul_comm])
      calc
        _ ≤ 1 / (m/curvature a)^s := H
        _ = _ := by rw [one_div, ← Real.inv_rpow (div_nonneg hm.le hl.le), inv_div]
    apply (hnorm.trans (Real.rpow_le_rpow (div_nonneg hl.le hm.le) hg hs)).trans
    rw [hmag]
    exact le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity))
  · have hext : z ∈ exterior δ s m r := by
      refine ⟨?_,hk⟩
      rw [mem_ball, dist_comm, dist_eq_norm]
      exact hdist.trans_lt hloc
    apply (local_maximum hm hd hs hK cut touch T P hdeg hn (subset_closure hext)).trans
    rw [← hmag]
    apply mul_le_mul
    · apply Real.rpow_le_rpow (div_nonneg (mul_nonneg hK.le (norm_nonneg _)) hm.le) _ hs
      apply (div_le_iff₀ hm).mpr
      have hh : R+1 ≤ 2*R := by linarith
      have dist : ‖(m:ℂ)-z‖ ≤ 2*(R*m) := by nlinarith only [hdist, mul_le_mul_of_nonneg_right hh hm.le]
      have h₁ := mul_le_mul_of_nonneg_left dist hK.le
      have h₂ := mul_le_mul_of_nonneg_right (le_max_left (2*K) (1/(1-δ))) hRm.le
      dsimp [A]
      nlinarith only [h₁,h₂]
    · apply Real.exp_le_exp.mpr
      have H := mul_le_mul_of_nonneg_left (barrier_circle_upper hm hs hsp hC hD hR hz)
        (show (0:ℝ) ≤ T by positivity)
      dsimp [B]
      linarith
    · exact (Real.exp_pos _).le
    · exact Real.rpow_nonneg (mul_nonneg hA.le hRpos.le) _

theorem sharp_span_of_boundary {δ s p : ℝ} (hd : 0 < δ) (hd1 : δ < 1)
    (hs : 0 ≤ s) (hs1 : s < 1) (hsp : s ≤ p) (geo : BoundaryGeometry δ s p) :
    ∃ c m₁ : ℝ, 0 < c ∧ 0 < m₁ ∧ ∀ (m : ℝ) (T : ℕ), 0 < m → m < m₁ →
      (T:ℝ) ≤ c*m^(-p) → ∃ (I : Type) (_ : Fintype I), ICML.PlateauReal.HasFixedPlateau I m δ T :=
  sharp_span_of_circle_growth hd hd1 hs hs1 (circle_growth_of_boundary hd hd1 hs hsp geo)

end ICML.PlateauBarrier
