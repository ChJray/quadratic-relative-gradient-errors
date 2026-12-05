import Rate
import Mathlib.Analysis.SpecificLimits.Basic

namespace QuadraticRate
noncomputable section

/-- Lower bound for the evaluation at zero in inverse form. -/
theorem faber_inverse {r a : ℝ} (j : ℕ) (hr : 0<r) (hr1 : r<1)
    (ha : (r^j)⁻¹-r ≤ a) :
    0<a ∧ a⁻¹ ≤ r^j/(1-r^(j+1)) := by
  have p := pow_pos hr j
  have d := sub_pos.mpr (pow_lt_one₀ hr.le hr1 (Nat.succ_ne_zero j))
  have z : 1-r^(j+1) ≤ a*r^j := by
    have b := mul_le_mul_of_nonneg_right ha p.le
    rw [sub_mul,inv_mul_cancel₀ p.ne',pow_succ] at *
    linarith
  have ap := pos_of_mul_pos_left (d.trans_le z) p.le
  refine ⟨ap, (le_div_iff₀ d).2 ?_⟩
  apply le_of_mul_le_mul_left (a := a) _ ap
  simpa only [← mul_assoc,mul_inv_cancel₀ ap.ne',one_mul] using z

/-- The reverse triangle inequality controls the exact normalization of the pole-canceling factor. -/
theorem faber_filter_normalization {f u t : ℝ} (ht : 5/2≤t)
    (hu : |u| ≤ t+1) (hf : t^3-1 ≤ |f|) :
    |u| < |f| ∧ 1+2/|f| ≤ (133/89)*|1-u/f| := by
  have hcube := mul_nonneg (show 0≤t-5/2 by linarith) (sq_nonneg (t-5/2))
  have hden : 0<t^3-t-2 := by nlinarith [sq_nonneg (t-5/2)]
  have hgap : |u| < |f| := by linarith
  have hpos := (abs_nonneg u).trans_lt hgap
  have hfn := abs_pos.mp hpos
  have hh : |f|-|u| ≤ |f| *|1-u/f| := by
    have eq : |f| *|1-u/f| = |f-u| := by
      rw [← abs_mul]; congr 1; field_simp
    rw [eq]
    exact abs_sub_abs_le_abs_sub f u
  have hcross := (div_le_iff₀ hden).1 (filter_ratio ht)
  refine ⟨hgap, ?_⟩
  apply le_of_mul_le_mul_right (a := |f|) _ hpos
  rw [add_mul,div_mul_cancel₀ _ hpos.ne',one_mul]
  nlinarith only [hh,hcross,hu,hf]

theorem faber_scale {s a : ℝ} (hs : 0<s) (ha : 0<a) (h : s/a ≤ 325/36) :
    2*Real.sqrt (s/(4*a)) ≤ Real.sqrt 325/6 := by
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,div_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by norm_num)]
  rw [le_div_iff₀ (by norm_num)] 
  have hh := (div_le_iff₀ ha).mp h
  field_simp
  linarith

theorem faber_cutoff {r : ℝ} (hr : 0<r) (hr1 : r<1) :
    ∃ k : ℕ, 1≤(5/2)*r^k ∧ 5/2≤(r^(k+1))⁻¹ := by
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one (by norm_num : (0:ℝ)<2/5) hr1
  have ex : ∃ j : ℕ, r^j < 2/5 := ⟨m,hm⟩
  let j := Nat.find ex
  have hj : r^j < 2/5 := Nat.find_spec ex
  have jp : j≠0 := by rintro q; rw [q,pow_zero] at hj; norm_num at hj
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero jp
  have prev : 2/5≤r^k := le_of_not_gt (Nat.find_min ex (show k<j by omega))
  rw [hk] at hj
  change r^(k+1) < 2/5 at hj
  refine ⟨k, by linarith, ?_⟩
  apply le_of_mul_le_mul_right (a := r^(k+1)) _ (pow_pos hr _)
  rw [inv_mul_cancel₀ (pow_pos hr _).ne']
  linarith

end
end QuadraticRate
