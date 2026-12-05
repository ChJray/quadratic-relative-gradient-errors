import ResolventRay

noncomputable section
namespace ICML.GreenCorner
open Set Metric ComplexConjugate
/-- Bounded holomorphic functions on the exterior, with a holomorphic zero
at infinity in the chart w ↦ 2/w. Only the exterior values of f are used. -/
structure ExteriorSchur (K : Set ℂ) (f : ℂ → ℂ) : Prop where
  regular : ∀ z∉K, DifferentiableAt ℂ f z
  into : ∀ z∉K, ‖f z‖<1
  infinity : ∃ g : ℂ→ℂ, DifferentiableOn ℂ g (ball 0 1) ∧ g 0=0 ∧
    ∀ w : ℂ, ‖w‖<1 → w≠0 → g w=f (2/w)

theorem far_bound {K : Set ℂ} {f : ℂ→ℂ} (H : ExteriorSchur K f)
    (bound : ∀ z∈K, ‖z‖≤2) {z : ℂ} (hz : 2<‖z‖) : ‖f z‖ ≤ 2/‖z‖ := by
  obtain ⟨g,hg,hg0,eq⟩ := H.infinity
  have maps : MapsTo g (ball 0 1) (ball 0 1) := by
    intro w hw
    have hw1 : ‖w‖<1 := by simpa using hw
    by_cases h0 : w=0
    · simp [h0,hg0]
    · have hn := norm_pos_iff.mpr h0
      have h2 : 2<‖2/w‖ := by
        rw [norm_div,Complex.norm_ofNat,lt_div_iff₀ hn]; linarith
      simpa only [mem_ball, dist_zero_right, eq w hw1 h0] using H.into (2/w) (fun h => h2.not_ge (bound _ h))
  have z0 := norm_pos_iff.mp (lt_trans (by norm_num) hz)
  have n0 : (2/z:ℂ) ≠ 0 := div_ne_zero (by norm_num) z0
  have h2 : ‖2/z‖ < 1 := by rw [norm_div,Complex.norm_ofNat]; exact (div_lt_one (norm_pos_iff.mpr z0)).mpr hz
  have hh := Complex.norm_le_norm_of_mapsTo_ball_self hg maps hg0 (show 2/z∈ball (0:ℂ) 1 by simpa using h2)
  simpa only [sub_zero,eq _ h2 n0,div_div_cancel₀ (by norm_num : (2:ℂ)≠0),norm_div,Complex.norm_ofNat] using hh

/-- A Schwarz estimate for positive real part transfers a deficit in modulus
from the half-radius point to the centre. It works even when f has zeros. -/
theorem half_deficit (f : ℂ→ℂ) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hunit : ∀ z∈ball (0:ℂ) 1, ‖f z‖<1) (w : ℂ) (hw : ‖w‖=1/2) :
    1-‖f w‖ ≤ 3*(1-‖f 0‖) := by
  have h0 := hunit 0 (mem_ball_self (by norm_num))
  by_cases hz : f 0=0
  · rw [hz,norm_zero]; linarith [norm_nonneg (f w)]
  let t : ℂ := conj (f 0)/(‖f 0‖:ℂ)
  have hp := norm_pos_iff.mpr hz
  have ht : ‖t‖=1 := by
    simp [t,Complex.norm_real,abs_of_nonneg (norm_nonneg _),hp.ne']
  have he : t*f 0=(‖f 0‖:ℂ) := by
    dsimp [t]
    rw [div_mul_eq_mul_div, Complex.conj_mul']
    have hn : (‖f 0‖:ℂ)≠0 := by exact_mod_cast hp.ne'
    push_cast; field_simp
  let b := 1-‖f 0‖
  have hb : 0<b := sub_pos.mpr h0
  let P := fun z => (1-t*f z)/(b:ℂ)
  have hcb : (b:ℂ)≠0 := by exact_mod_cast hb.ne'
  have hP : DifferentiableOn ℂ P (ball 0 1) := by
    exact (differentiableOn_const _ |>.sub ((differentiableOn_const _).mul hf)).div_const _
  have re (z : ℂ) : (P z).re=(1-(t*f z).re)/b := by
    simp only [P,Complex.div_ofReal_re,Complex.sub_re,Complex.one_re]
  have R (z : ℂ) : (t*f z).re ≤ ‖f z‖ := by simpa [ht] using Complex.re_le_norm (t*f z)
  have H := QuadraticRate.positive_real_majorant P hP
    (fun z h => by rw [re]; exact div_pos (sub_pos.mpr ((R z).trans_lt (hunit _ h))) hb)
    (by dsimp [P]; rw [he]; change (↑(1:ℝ)-(‖f 0‖:ℂ))/(↑(1-‖f 0‖:ℝ):ℂ)=1; rw [← Complex.ofReal_sub]; exact div_self hcb)
    w (hw.trans_lt (by norm_num))
  rw [re,hw] at H
  norm_num only at H
  have h := (div_le_iff₀ hb).mp H
  change _ ≤ 3*b
  linarith [R w]
end ICML.GreenCorner
