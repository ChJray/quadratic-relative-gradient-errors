import FaberVerifiedRemainder

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Complex Topology
open scoped ComplexConjugate
/-- Two-point Harnack inequality in a form with a regular boundary limit. -/
theorem harnack_cross {P : ℂ→ℂ} (hd : DifferentiableOn ℂ P (ball 0 1))
    (hp : ∀ z∈ball (0:ℂ) 1, 0<(P z).re) {z w : ℂ}
    (hz : z∈ball (0:ℂ) 1) (hw : w∈ball (0:ℂ) 1) :
    (1-‖z‖^2)*(1-‖w‖^2)*(P w).re ≤ 4*(P z).re*‖1-w*conj z‖^2 := by
  let q := φ hz w
  let b := (P z).re
  have bpos : 0<b := hp _ hz
  let Q := fun t : ℂ => (P (φ (neg_in_𝔻 hz) t) - ((P z).im:ℂ)*I)/(b:ℂ)
  have diff : DifferentiableOn ℂ Q (ball 0 1) :=
    ((hd.comp (φ _).is_diff (φ _).maps_to).sub (differentiableOn_const _)).div_const _
  have re (t : ℂ) : (Q t).re=(P (φ (neg_in_𝔻 hz) t)).re/b := by
    simp [Q,Complex.div_ofReal_re]
  have norm0 : Q 0=1 := by
    have form : φ (neg_in_𝔻 hz) 0=z := by change (0- -z)/(1-0*_) = z; simp
    dsimp only [Q]; rw [form]
    apply (div_eq_iff (show (b:ℂ)≠0 by exact_mod_cast bpos.ne')).mpr
    rw [one_mul]; exact Complex.ext (by simp [b]) (by simp)
  have qball := (φ hz).maps_to hw
  have qn : ‖q‖<1 := mem_ball_zero_iff.mp qball
  have H := QuadraticRate.positive_real_majorant Q diff
    (fun t ht => by rw [re]; exact div_pos (hp _ ((φ _).maps_to ht)) bpos) norm0 q qn
  rw [re,show φ (neg_in_𝔻 hz) q=w from φ_inv hz hw] at H
  have H1 := (div_le_div_iff₀ bpos (sub_pos.mpr qn)).mp H
  have H2 := mul_le_mul_of_nonneg_right H1 (show 0≤1+‖q‖ by positivity)
  have bound : (1-‖q‖^2)*(P w).re ≤ 4*b := by
    nlinarith only [H2,mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
      (show 1+‖q‖≤2 by linarith) 2) bpos.le]
  have dn := norm_pos_iff.mpr (one_sub_mul_conj_ne_zero hz hw)
  have val : (1-‖q‖^2)*‖1-w*conj z‖^2=(1-‖w‖^2)*(1-‖z‖^2) := by
    change (1-‖(w-z)/(1-w*conj z)‖^2)*_=_
    rw [norm_div,div_pow,sub_mul,one_mul,div_mul_cancel₀ _ (pow_ne_zero _ dn.ne')]
    have H := normSq_sub_normSq (z:=w) (u:=z)
    simp only [Complex.normSq_eq_norm_sq] at H
    linarith only [H,show (1-‖w‖^2)*(1-‖z‖^2)= -((‖w‖^2-1)*(1-‖z‖^2)) by ring]
  calc
    _ = ((1-‖q‖^2)*(P w).re)*‖1-w*conj z‖^2 := by linear_combination -(P w).re*val
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (sq_nonneg _)

/-- A boundary atom of mass at least 1/2 for the limiting positive harmonic
real part. Both the holomorphic functions and their marked points may vary. -/
theorem harnack_boundary_atom {η : ℂ} (hη : ‖η‖=1) {w : ℕ→ℂ}
    (hi : ∀ n, w n∈ball (0:ℂ) 1) (hw : Tendsto w atTop (𝓝 η))
    {P : ℕ→ℂ→ℂ} (hd : ∀ n, DifferentiableOn ℂ (P n) (ball 0 1))
    (hp : ∀ n, ∀ z∈ball (0:ℂ) 1, 0<(P n z).re)
    {Q : ℂ→ℂ} (hQ : ∀ z∈ball (0:ℂ) 1, Tendsto (fun n => P n z) atTop (𝓝 (Q z)))
    {v : ℕ→ℝ} (hv : Tendsto v atTop (𝓝 1))
    (hm : ∀ᶠ n : ℕ in atTop, v n ≤ (1-‖w n‖)*(P n (w n)).re) :
    ∀ z∈ball (0:ℂ) 1, ((1+conj η*z)/(1-conj η*z)).re≤2*(Q z).re := by
  intro z hz
  have zn := mem_ball_zero_iff.mp hz
  have sn : 0≤1-‖z‖^2 := by nlinarith [sq_nonneg (‖z‖-1),pow_le_one₀ (norm_nonneg z) zn.le (n:=2)]
  have bounds : ∀ᶠ n : ℕ in atTop, (1-‖z‖^2)*(1+‖w n‖)*v n ≤
      4*(P n z).re*‖1-w n*conj z‖^2 := by
    filter_upwards [hm] with n hn
    apply (mul_le_mul_of_nonneg_left hn (mul_nonneg sn (by positivity))).trans
    convert harnack_cross (hd n) (hp n) hz (hi n) using 1 <;> ring
  have A : Tendsto (fun n => (1-‖z‖^2)*(1+‖w n‖)*v n) atTop (𝓝 ((1-‖z‖^2)*(1+‖η‖)*1)) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.add hw.norm)).mul hv
  have B : Tendsto (fun n => 4*(P n z).re*‖1-w n*conj z‖^2) atTop
      (𝓝 (4*(Q z).re*‖1-η*conj z‖^2)) := (tendsto_const_nhds.mul
    (Complex.continuous_re.continuousAt.tendsto.comp (hQ z hz))).mul
      ((tendsto_const_nhds.sub (hw.mul_const _)).norm.pow _)
  have lim := le_of_tendsto_of_tendsto A B bounds
  rw [hη] at lim
  let c := conj η*z
  have cn : ‖c‖=‖z‖ := by simp [c,hη]
  have n0 : 1-c≠0 := by
    intro eq
    have := congrArg norm (sub_eq_zero.mp eq)
    simp [cn] at this
    linarith
  have n2 : 0<‖1-c‖^2 := sq_pos_of_pos (norm_pos_iff.mpr n0)
  have conjn : ‖1-η*conj z‖=‖1-c‖ := by
    have eq : conj (1-c)=1-η*conj z := by simp [c]
    rw [←eq,Complex.norm_conj]
  rw [conjn] at lim
  have id : ((1+c)/(1-c)).re=(1-‖c‖^2)/‖1-c‖^2 := by
    rw [Complex.div_re,←Complex.normSq_eq_norm_sq (1-c),←Complex.normSq_eq_norm_sq c]
    simp only [Complex.add_re,Complex.sub_re,Complex.add_im,Complex.sub_im,Complex.one_re,Complex.one_im,
      zero_add,zero_sub,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    ring
  change ((1+c)/(1-c)).re ≤ _
  rw [id,cn,div_le_iff₀ n2]
  linarith only [lim]

end QuadraticRate.ExteriorChart
