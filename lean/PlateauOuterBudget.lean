import PlateauJoin

/-! Converting a nearby disk on the outer circle into the dilation bound for
the maximum modulus argument, with all constants independent of m and T. -/
noncomputable section
namespace ICML.PlateauOuterBudget
open ICML.PlateauPower ICML.PlateauJoin

def outerConstant (δ p G r : ℝ) :=
  max ((4/δ)/((2/Real.pi)*p)) ((4/δ)*G) / r^p

theorem outerConstant_pos {δ p G r : ℝ} (hd : 0 < δ) (hp : 0 < p) (hr : 0 < r) :
    0 < outerConstant δ p G r := by
  apply div_pos _ (Real.rpow_pos_of_pos hr _)
  exact (div_pos (by positivity) (by positivity)).trans_le (le_max_left _ _)

/-- The distance to a covered point on the clamped ray suffices. -/
theorem outer_dilation {m δ s p G r θ α : ℝ} (hm : 0 < m) (hd : 0 < δ) (hs : 0 ≤ s)
    (hp : 0 < p) (hr : 0 < r) (hG : 0 ≤ G) (halpha : α = Real.pi - θ)
    (a : Param m) (z : ℂ) (hz : ‖z-(m:ℂ)‖ = r) (hl : r ≤ curvature a)
    (close : ‖z-node δ s a‖ ≤ 2*r*(max (|(z-(m:ℂ)).arg|-θ) 0 + G*(m/r)^s)) :
    max 1 (‖z-(curvature a:ℂ)‖ / (curvature a*beta δ s a)) ≤
      Real.exp (lowerEnvelope α p s m (outerConstant δ p G r) z) := by
  let X := max (|(z-(m:ℂ)).arg|-θ) 0
  let w := (m/r)^s
  let L := (2/Real.pi)*p
  let U := max ((4/δ)/L) ((4/δ)*G)
  have hX : 0 ≤ X := le_max_right _ _
  have hw : 0 ≤ w := (Real.rpow_pos_of_pos (div_pos hm hr) _).le
  have hL : 0 < L := by dsimp [L]; positivity
  have U1 : 4/δ ≤ U*L := (div_le_iff₀ hL).mp (le_max_left _ _)
  have U2 : (4/δ)*G ≤ U := le_max_right _ _
  have bound : (4/δ)*(X+G*w) ≤ U*(L*X+w) := by
    nlinarith only [mul_le_mul_of_nonneg_right U1 hX, mul_le_mul_of_nonneg_right U2 hw]
  have hlpos : 0 < curvature a := hr.trans_le hl
  have hb : δ/2 ≤ beta δ s a := by
    unfold beta
    nlinarith only [mul_le_mul_of_nonneg_left (weight_le_one hm hs a) hd.le]
  let rad := curvature a * beta δ s a
  have hrho : r*(δ/2) ≤ rad :=
    mul_le_mul hl hb (half_pos hd).le hlpos.le
  have hrpos : 0 < rad := (mul_pos hr (half_pos hd)).trans_le hrho
  have hscale : 2*r ≤ (4/δ)*rad := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  have hGx : 0 ≤ X+G*w := add_nonneg hX (mul_nonneg hG hw)
  have tri := norm_sub_le_norm_sub_add_norm_sub z (node δ s a) (curvature a : ℂ)
  have hratio : ‖z-(curvature a:ℂ)‖/rad ≤ 1+(4/δ)*(X+G*w) := by
    apply (div_le_iff₀ hrpos).mpr
    have h₁ := mul_le_mul_of_nonneg_right hscale hGx
    change ‖z-node δ s a‖ ≤ 2*r*(X+G*w) at close
    have h₂ : ‖node δ s a-(curvature a:ℂ)‖ ≤ rad := node_disk hm hd hs a
    nlinarith only [tri,close,h₁,h₂]
  have hlo : lowerEnvelope α p s m (outerConstant δ p G r) z = U*(L*X+w) := by
    simp only [lowerEnvelope, hz]
    rw [show α - (Real.pi - |(z-(m:ℂ)).arg|) = |(z-(m:ℂ)).arg| - θ by linarith]
    change (U/r^p)*r^p*(L*X+w) = U*(L*X+w)
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr _).ne']
  rw [hlo]
  apply le_trans _ (Real.add_one_le_exp _)
  apply max_le
  · linarith [mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 4) hd.le) hGx]
  · linarith

end ICML.PlateauOuterBudget
