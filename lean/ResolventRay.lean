import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace QuadraticRate
open Set Metric
noncomputable section

/-- Schwarz's disk lemma applied to the Cayley transform of the logarithmic
derivative. It gives the upper Herglotz bound used on the exterior real ray. -/
theorem positive_real_majorant (P : ℂ → ℂ) (hp : DifferentiableOn ℂ P (ball 0 1))
    (hpos : ∀ z ∈ ball (0:ℂ) 1, 0 < (P z).re) (h0 : P 0=1)
    (z : ℂ) (hz : ‖z‖<1) : (P z).re ≤ (1+‖z‖)/(1-‖z‖) := by
  let f := fun w => (P w - 1)/(P w + 1)
  have denom (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : P w+1 ≠ 0 := by
    intro h
    have he := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at he
    linarith [hpos w hw]
  have hf : DifferentiableOn ℂ f (ball 0 1) :=
    (hp.sub (differentiableOn_const _)).div (hp.add (differentiableOn_const _)) denom
  have maps : MapsTo f (ball (0:ℂ) 1) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff]
    change ‖(P w-1)/(P w+1)‖ < 1
    rw [norm_div,div_lt_one (norm_pos_iff.mpr (denom _ hw))]
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_add,map_one,mul_one]
    linarith [hpos w hw]
  have hf0 : f 0 = 0 := by simp [f,h0]
  have hh := Complex.norm_le_norm_of_mapsTo_ball_self hf maps hf0 hz
  change ‖(P z-1)/(P z+1)‖ ≤ ‖z‖ at hh
  rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (denom _ (mem_ball_zero_iff.mpr hz)))] at hh
  have hsum : ‖P z‖ ≤ ‖P z-1‖ + 1 := by
    simpa using norm_add_le (P z-1) 1
  have hbound := mul_le_mul_of_nonneg_left (norm_add_le (P z) 1) (norm_nonneg z)
  simp only [norm_one] at hbound
  apply (Complex.re_le_norm _).trans
  apply (le_div_iff₀ (sub_pos.mpr hz)).mpr
  nlinarith only [hsum, hh, hbound]

/-- Exact integration of the real-ray inequality in disk-radius coordinates.
Multiplying by t/(1-t)² gives a monotone quantity, avoiding a logarithmic integral. -/
theorem ray_distortion (h d : ℝ → ℝ) {r : ℝ} (hr : 0<r) (h1 : r<1)
    (hd : ∀ t ∈ Icc (r^3) r, HasDerivAt h (d t) t)
    (hineq : ∀ t ∈ Icc (r^3) r, -t*d t*(1-t) ≤ (1+t)*h t) :
    h (r^3) ≤ h r * (1+r+r⁻¹)^2 := by
  let f := fun t : ℝ => h t*t/(1-t)^2
  let g := fun t : ℝ => (t*(1-t)*d t+(1+t)*h t)/(1-t)^3
  have helper (t : ℝ) (ht : t ∈ Icc (r^3) r) : HasDerivAt f (g t) t := by
    have ha : 1-t≠0 := (sub_pos.mpr (ht.2.trans_lt h1)).ne'
    have hden := ((hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)).pow 2
    have hu := ((hd t ht).mul (hasDerivAt_id t)).div hden (pow_ne_zero 2 ha)
    convert hu using 1
    dsimp [g,id]
    field_simp
    ring
  have mon : MonotoneOn f (Icc (r^3) r) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t ht => (helper t ht).continuousAt.continuousWithinAt)
      (fun t ht => (helper t (interior_subset ht)).hasDerivWithinAt)
    intro t ht
    have ht' := interior_subset ht
    dsimp [g]
    exact div_nonneg (by linarith only [hineq t ht']) (pow_nonneg (sub_nonneg.mpr (ht'.2.trans h1.le)) 3)
  have hr3 : r^3 ≤ r := by nlinarith [mul_pos hr (sub_pos.mpr h1), mul_pos (sq_pos_of_pos hr) (sub_pos.mpr h1)]
  have a := mon ⟨le_rfl,hr3⟩ ⟨hr3,le_rfl⟩ hr3
  dsimp [f] at a
  have h3 : 0 < (1-r^3)^2 := sq_pos_of_pos (sub_pos.mpr (hr3.trans_lt h1))
  have hh : 0 < (1-r)^2 := sq_pos_of_pos (sub_pos.mpr h1)
  rw [div_le_div_iff₀ h3 hh] at a
  have big : 0 < r^3*(1-r)^2 := mul_pos (pow_pos hr _) hh
  apply le_of_mul_le_mul_right (a := r^3*(1-r)^2) _ big
  calc
    _ = h (r^3)*r^3*(1-r)^2 := by ring
    _ ≤ h r*r*(1-r^3)^2 := a
    _ = (h r*(1+r+r⁻¹)^2)*(r^3*(1-r)^2) := by field_simp [hr.ne']; ring

/-- The scalar s/a constant of the direct Faber envelope, given the actual
logarithmic derivative and endpoint identities of the exterior map. -/
theorem ray_scale_bound (P : ℂ → ℂ) (h d : ℝ → ℝ) {a s r : ℝ}
    (hp : DifferentiableOn ℂ P (ball 0 1)) (hpos : ∀ z ∈ ball (0:ℂ) 1, 0 < (P z).re)
    (h0 : P 0=1) (ha : 0<a) (hr : 2/3≤r) (h1 : r<1)
    (hder : ∀ t ∈ Icc (r^3) r, HasDerivAt h (d t) t)
    (hlog : ∀ t ∈ Icc (r^3) r, -t*d t = (P (-(t:ℂ))).re * h t)
    (hval : ∀ t ∈ Icc (r^3) r, 0 ≤ h t)
    (hfar : h (r^3)=a+s) (hnear : h r=a) : s/a ≤ 325/36 := by
  have hr0 : 0<r := by linarith
  have hb := ray_distortion h d hr0 h1 hder <| by
    intro t ht
    have ht0 : 0≤t := (pow_nonneg hr0.le _).trans ht.1
    have ht1 := ht.2.trans_lt h1
    have normt : ‖(-(t:ℂ))‖ = t := by rw [norm_neg,Complex.norm_of_nonneg ht0]
    have pp := positive_real_majorant P hp hpos h0 (-(t:ℂ)) (by simpa only [normt] using ht1)
    rw [normt,le_div_iff₀ (sub_pos.mpr ht1)] at pp
    rw [hlog t ht]
    nlinarith only [mul_le_mul_of_nonneg_right pp (hval t ht)]
  rw [hfar,hnear] at hb
  have rem : (r-2/3)*(3/2-r) ≥ 0 := mul_nonneg (sub_nonneg.mpr hr) (by linarith)
  have scale : 1+r+r⁻¹ ≤ 19/6 := by
    apply le_of_mul_le_mul_right (a := r) _ hr0
    rw [add_mul, inv_mul_cancel₀ hr0.ne', add_mul,one_mul]
    nlinarith only [rem]
  have scale' := pow_le_pow_left₀ (show (0:ℝ) ≤ 1+r+r⁻¹ by positivity) scale 2
  apply (div_le_iff₀ ha).mpr
  nlinarith only [hb,mul_le_mul_of_nonneg_left scale' ha.le]

end
end QuadraticRate
