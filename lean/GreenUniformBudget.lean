import GreenPhysicalChart

noncomputable section
namespace ICML.GreenCorner
open Set Metric Real QuadraticRate QuadraticRate.ExteriorChart ICML.PlateauSharp FiniteHorizon.Dynamic

theorem normalized_mem {μ L δ : ℝ} (hm : 0<μ) (hL : μ<L) {z : ℂ}
    (hz : z∈diskHull μ L δ) : z/(L:ℂ) ∈ diskHull (μ/L) 1 δ := by
  have l := hm.trans hL
  have m := div_pos hm l
  have g := (div_lt_one l).mpr hL
  rw [ICML.PositiveRate.hull_is_disk_family μ L δ hm hL] at hz
  obtain ⟨⟨⟨t,ht⟩,u⟩,he⟩ := hz
  rw [ICML.PositiveRate.hull_is_disk_family (μ/L) 1 δ m g]
  refine ⟨(⟨t/L,div_le_div_of_nonneg_right ht.1 l.le,(div_le_one l).mpr ht.2⟩,u),?_⟩
  change (t:ℂ)*(1+u.val)=z at he
  change ((t/L:ℝ):ℂ)*(1+u.val)=z/L
  rw [←he,Complex.ofReal_div]; ring

/-- Dilation of the physical Hessian interval and the endpoint inversion chart.
All constants in this bound are independent of both the scale and the noise. -/
theorem physical_deficit {μ L δ : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0<δ) (hd1 : δ<1) :
    log 2/192 * ((μ/L)*(1-δ))^(exponent δ) ≤ 1-greenRate hm hL hd := by
  have l := hm.trans hL
  have lc : (L:ℂ)≠0 := by exact_mod_cast l.ne'
  have m := div_pos hm l
  have g := (div_lt_one l).mpr hL
  let C := endpointChart hm hL hd
  let U := invertedExterior (diskHull (μ/L) 1 δ) 1
  let V := invertedExterior (diskHull μ L δ) (L:ℂ)
  have maps : MapsTo (fun w : ℂ => w/(L:ℂ)) U V := by
    intro w hw
    by_cases hn : w=0
    · simp [hn,V]
    apply Or.inr
    intro ins
    have hs := normalized_mem hm hL ins
    apply hw.resolve_left hn
    convert hs using 1
    field_simp [lc,hn]
  have diff : DifferentiableOn ℂ (fun w : ℂ => C.f (w/(L:ℂ))) U :=
    C.diff_f.comp (differentiableOn_id.div_const _) maps
  have sch := schur_of_chart m g hd hd1 diff (C.bij_f.mapsTo.comp maps) (by simp [C.f_zero])
  have result := uniform_deficit m g.le hd hd1 sch
  change _ ≤ 1-‖C.f ((0-1)⁻¹/(L:ℂ))‖ at result
  change _ ≤ 1-‖C.f (0-(L:ℂ))⁻¹‖
  simpa [div_eq_mul_inv] using result

/-- Integer query count sufficient for the conformal factor to be at most ε/14. -/
theorem green_budget {μ L δ ε : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0<δ) (hd1 : δ<1)
    (he : 0<ε) (he1 : ε≤1) :
    let d := log 2/192 * ((μ/L)*(1-δ))^(exponent δ)
    let T := ⌈log (14/ε)/d⌉₊
    14 * (greenRate hm hL hd)^T ≤ ε := by
  intro d T
  let r := greenRate hm hL hd
  have hr := greenRate_bounds hm hL hd hd1
  have dpos : 0<d := mul_pos (div_pos (Real.log_pos (by norm_num)) (by norm_num))
    (Real.rpow_pos_of_pos (mul_pos (div_pos hm (hm.trans hL)) (sub_pos.mpr hd1)) _)
  have de := physical_deficit hm hL hd hd1
  have le : r≤Real.exp (-d) := by
    have h := Real.add_one_le_exp (-d)
    change d≤1-r at de
    linarith
  have n := pow_le_pow_left₀ hr.1.le le T
  rw [← Real.exp_nat_mul] at n
  have lh := (div_le_iff₀ dpos).mp (Nat.le_ceil (log (14/ε)/d))
  have pos : 0<14/ε := div_pos (by norm_num) he
  have powb : r^T ≤ ε/14 := by
    apply n.trans
    calc
      _ ≤ Real.exp (-Real.log (14/ε)) := Real.exp_le_exp.mpr (by change _≤_ ; nlinarith only [lh])
      _ = ε/14 := by rw [Real.exp_neg,Real.exp_log pos,inv_div]
  change 14*r^T≤ε
  linarith

/-- Isolates the sole analytic input at this entry point: real Faber
polynomial data on the actual domain. The rate and its corner size are derived. -/
theorem game_budget_of_faber {μ L δ ε : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0<δ) (hd1 : δ<1)
    (he : 0<ε) (he1 : ε≤1) (F : FaberInputs μ L δ (greenRate hm hL hd)) :
    let d := log 2/192 * ((μ/L)*(1-δ))^(exponent δ)
    let T := ⌈log (14/ε)/d⌉₊
    sInf (changingGuarantees T μ L δ) ≤ ε^2 := by
  intro d T
  have hr := greenRate_bounds hm hL hd hd1
  have H := faber_game_envelope hm hL hd hd1 hr.1 hr.2 F T
  exact H.2.1.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hr.1.le T))
    (green_budget hm hL hd hd1 he he1) 2)

end ICML.GreenCorner
