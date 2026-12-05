import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! Geometry of the graded disks in Appendix D.  Cartesian coordinates avoid
a branch convention for arg at the positive axis. -/
namespace ICML.Plateau.Geometry
open Complex

theorem sine_margin {a θ : ℝ} (ha : 0 ≤ a) (haθ : a ≤ θ) (hθ : θ ≤ Real.pi) :
    Real.cos θ * (θ-a) ≤ Real.sin θ-Real.sin a := by
  apply (convex_Icc (0:ℝ) θ).mul_sub_le_image_sub_of_le_deriv
      Real.continuous_sin.continuousOn Real.differentiable_sin.differentiableOn
  · intro x hx
    have hh := interior_subset hx
    rw [Real.deriv_sin]
    exact Real.cos_le_cos_of_nonneg_of_le_pi hh.1 hθ hh.2
  · exact ⟨ha,haθ⟩
  · exact ⟨ha.trans haθ,le_rfl⟩
  · exact haθ

/-- For the translated ray, λ=|z|²/Re z falls in the admissible curvature range
and the relative distance to the real center is at most |sin φ|. -/
theorem translated_center {m r c s c₀ : ℝ} (hm : 0<m) (hr : 0<r)
    (hc₀ : 0<c₀) (hc : c₀≤c) (hc1 : c≤1) (hcircle : c^2+s^2=1) :
    let x := m+r*c
    let y := r*s
    let z : ℂ := ⟨x,y⟩
    let a := (x^2+y^2)/x
    m≤a ∧ r≤a ∧ a≤(m+r)/c₀ ∧ ‖z-(a:ℂ)‖ ≤ a*|s| := by
  let x := m+r*c
  let y := r*s
  let N := x^2+y^2
  let a := N/x
  have hc' := lt_of_lt_of_le hc₀ hc
  have hx : 0<x := by dsimp [x]; positivity
  have hN : 0<N := by dsimp [N]; positivity
  have ha : 0<a := div_pos hN hx
  have hN' : N=m^2+2*m*r*c+r^2 := by
    dsimp [N,x,y]
    linear_combination r^2*hcircle
  have hmx : m≤x := by dsimp [x]; nlinarith [mul_nonneg hr.le hc'.le]
  have hN₁ : r^2≤N := by rw [hN']; nlinarith [mul_pos (mul_pos hm hr) hc',sq_nonneg m]
  have hN₂ : N≤(m+r)^2 := by
    rw [hN']; nlinarith [mul_nonneg (mul_nonneg hm.le hr.le) (sub_nonneg.mpr hc1)]
  have h₁ : m≤a := (le_div_iff₀ hx).2 <| by
    have h := mul_le_mul_of_nonneg_right hmx hx.le
    dsimp [N]; nlinarith [sq_nonneg y]
  have h₂ : r≤a := by
    apply (le_div_iff₀ hx).2
    rcases le_total r m with h|h
    · have hh := mul_le_mul_of_nonneg_right (h.trans hmx) hx.le
      dsimp [N]; nlinarith [sq_nonneg y]
    · rw [hN']
      dsimp [x]
      nlinarith only [mul_nonneg (mul_nonneg (sub_nonneg.mpr h) hr.le)
        (sub_nonneg.mpr hc1),mul_nonneg (mul_nonneg hm.le hr.le) hc'.le,sq_nonneg m]
  have h₃ : a≤(m+r)/c₀ := by
    have hxc : c₀*(m+r)≤x := by
      dsimp [x]
      nlinarith only [mul_nonneg hm.le (sub_nonneg.mpr (hc.trans hc1)),
        mul_nonneg hr.le (sub_nonneg.mpr hc)]
    change N/x ≤ (m+r)/c₀
    apply (div_le_div_iff₀ hx hc₀).2
    nlinarith only [mul_le_mul_of_nonneg_left hN₂ hc₀.le,
      mul_le_mul_of_nonneg_left hxc (add_nonneg hm.le hr.le)]
  refine ⟨h₁,h₂,h₃,?_⟩
  change ‖(⟨x,y⟩:ℂ)-(a:ℂ)‖≤a*|s|
  have id : ((x-a)^2+y^2)*N=a^2*y^2 := by
    dsimp [a,N]
    field_simp [hx.ne']; ring
  have hh : ((x-a)^2+y^2)*N ≤ (a*|s|)^2*N := by
    rw [id, mul_pow a |s| 2, sq_abs]
    have e := mul_le_mul_of_nonneg_right hN₁ (sq_nonneg s)
    dsimp [y]; nlinarith only [mul_le_mul_of_nonneg_left e (sq_nonneg a)]
  have hh' := le_of_mul_le_mul_right hh hN
  have q : ‖(⟨x,y⟩:ℂ)-(a:ℂ)‖^2=(x-a)^2+y^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp; ring
  nlinarith only [q, hh',norm_nonneg ((⟨x,y⟩:ℂ)-(a:ℂ)),mul_nonneg ha.le (abs_nonneg s)]
end ICML.Plateau.Geometry
