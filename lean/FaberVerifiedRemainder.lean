import FaberVerifiedPolynomial

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Complex Function Polynomial

theorem coeff_geometric (c : ℂ) (n : ℕ) :
    scalarCoeff (fun w : ℂ => (1-c*w)⁻¹) n = c^n := by
  let F (w : ℂ) := (1-c*w)⁻¹
  have hf : AnalyticAt ℂ F 0 := (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by simp)
  have dh : AnalyticAt ℂ (dslope F 0) 0 := by
    obtain ⟨_,h⟩ := hf
    exact ⟨_,h.has_fpower_series_dslope_fslope⟩
  have e : dslope F 0 =ᶠ[𝓝 0] (fun w => F w * c) := by
    have small : ∀ᶠ w : ℂ in 𝓝 0, 1-c*w≠0 :=
      (continuous_const.sub (continuous_const.mul continuous_id)).continuousAt.eventually_ne (by simp)
    filter_upwards [small] with w hw
    by_cases hz : w=0
    · subst w
      rw [dslope_same]
      have d : HasDerivAt F (-(0-c*1)/(1-c*0)^2) 0 :=
        ((hasDerivAt_const _ _).sub ((hasDerivAt_id _).const_mul c)).inv (by simp)
      simp [d.deriv,F]
    · simp only [dslope_of_ne _ hz,slope_def_module,F,smul_eq_mul,sub_zero,mul_zero,
        sub_zero,inv_one]
      field_simp [hw,hz]
      field_simp [hw,mul_comm w c]
      ring
  change scalarCoeff F n=_
  induction n with
  | zero => simp [scalarCoeff,F]
  | succ n ih =>
    change ((swap dslope 0)^[n+1] F) 0 = _
    rw [Function.iterate_succ_apply]
    change scalarCoeff (dslope F 0) n = _
    rw [coeff_congr dh e,coeff_mul_const hf c n,ih,pow_succ]

/-- Analytic continuation in the coefficient variable across its simple
Cauchy pole. The divided difference has no zeros on the disk by univalence. -/
def dividedCorrection {K : Set ℂ} {a : ℂ} (A : DiskChart K a) (s w : ℂ) :=
  A.logDerivative w - 1 - w * (deriv (dslope A.g s) w / dslope A.g s w)

private theorem dividedCorrection_diff {K : Set ℂ} {a : ℂ} (A : DiskChart K a)
    {s : ℂ} (hs : s∈ball (0:ℂ) 1) : DifferentiableOn ℂ (dividedCorrection A s) (ball 0 1) := by
  have d := (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hs)).mpr A.diff_g
  apply (A.logDerivative_diff.sub_const _).sub (differentiableOn_id.mul ((d.deriv isOpen_ball).div d ?_))
  intro w hw
  by_cases e : w=s
  · simpa [e] using A.regular_g s hs
  · simp only [dslope_of_ne _ e,slope_def_module,smul_eq_mul,ne_eq,mul_eq_zero,inv_eq_zero,not_or]
    exact ⟨sub_ne_zero.mpr e, fun h => e (A.bij_g.injOn hw hs (sub_eq_zero.mp h))⟩

private theorem dividedCorrection_identity {K : Set ℂ} {a : ℂ} (A : DiskChart K a)
    {s w : ℂ} (hs : s∈ball (0:ℂ) 1) (hw : w∈ball (0:ℂ) 1) (hs0 : s≠0) (hws : w≠s) :
    dividedCorrection A s w = A.kernel (a+(A.g s)⁻¹) w - (1-s⁻¹*w)⁻¹ := by
  by_cases hw0 : w=0
  · subst w
    simp [dividedCorrection,DiskChart.kernel,A.logDerivative_zero,A.g_zero]
  let D := dslope A.g s
  have dD : DifferentiableAt ℂ D w := ((Complex.differentiableOn_dslope (isOpen_ball.mem_nhds hs)).mpr
    A.diff_g).differentiableAt (isOpen_ball.mem_nhds hw)
  have deq (u : ℂ) : (u-s)*D u=A.g u-A.g s := by
    by_cases e : u=s
    · simp [e]
    · simp [D, dslope_of_ne _ e,slope_def_module,sub_ne_zero.mpr e]
  have he : (fun u => (u-s)*D u) = (fun u => A.g u-A.g s) := funext deq
  have d := ((hasDerivAt_id w).sub_const s).mul dD.hasDerivAt
  have g := (A.diff_g.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.sub_const (A.g s)
  change HasDerivAt (fun u => (u-s)*D u) (1*D w+(w-s)*deriv D w) w at d
  rw [he] at d
  have der := d.unique g
  have dg : deriv D w = (deriv A.g w - D w) / (w-s) := (eq_div_iff (sub_ne_zero.mpr hws)).mpr (by
    change 1*D w+(w-s)*deriv D w = deriv A.g w at der
    linear_combination der)
  have gs : A.g s ≠ 0 := fun he => hs0 (A.bij_g.injOn hs (mem_ball_self zero_lt_one) (he.trans A.g_zero.symm))
  have gw : A.g w ≠ 0 := fun he => hw0 (A.bij_g.injOn hw (mem_ball_self zero_lt_one) (he.trans A.g_zero.symm))
  have gn : A.g w-A.g s ≠ 0 := sub_ne_zero.mpr (fun he => hws (A.bij_g.injOn hw hs he))
  have Dv : D w=(A.g w-A.g s)/(w-s) := (eq_div_iff (sub_ne_zero.mpr hws)).mpr (by
    rw [mul_comm]; exact deq w)
  change A.logDerivative w-1-w*(deriv D w/D w)=_
  rw [DiskChart.kernel,A.logDerivative_eq hw0,dg,Dv,add_sub_cancel_left]
  have hk : 1-(A.g s)⁻¹*A.g w ≠ 0 := by
    intro eq
    apply gn
    field_simp [gs] at eq; linear_combination -eq
  have hx : 1-s⁻¹*w ≠ 0 := by
    intro e
    apply sub_ne_zero.mpr hws
    field_simp [hs0] at e; linear_combination -e
  rw [show 1-(A.g s)⁻¹*A.g w=(A.g s-A.g w)/(A.g s) by field_simp [gs],
    show 1-s⁻¹*w=(s-w)/s by field_simp [hs0]]
  field_simp [gs,gw,gn,sub_ne_zero.mpr (sub_ne_zero.mp gn).symm,sub_ne_zero.mpr hws,sub_ne_zero.mpr hws.symm,hs0]
  ring

/-- Exterior evaluation is the pole s^(-n) plus a Taylor coefficient of
a holomorphic correction on the entire open disk. -/
theorem DiskChart.faber_exterior_identity {K : Set ℂ} {a : ℂ} (A : DiskChart K a)
    {s : ℂ} (hs : s∈ball (0:ℂ) 1) (hs0 : s≠0) (n : ℕ) :
    (A.faberPolynomial n).eval (a+(A.g s)⁻¹) - s⁻¹^n = scalarCoeff (dividedCorrection A s) n := by
  have eg : A.kernel (a+(A.g s)⁻¹) =ᶠ[𝓝 0]
      (fun w => (1-s⁻¹*w)⁻¹ + dividedCorrection A s w) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one, isOpen_ne.mem_nhds hs0.symm] with w hw hws
    rw [dividedCorrection_identity A hs hw hs0 hws]; ring
  have hcorr := (dividedCorrection_diff A hs).analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)
  have hgeom : AnalyticAt ℂ (fun w : ℂ => (1-s⁻¹*w)⁻¹) 0 :=
    (analyticAt_const.sub (analyticAt_const.mul analyticAt_id)).inv (by simp)
  rw [A.faberPolynomial_eval,coeff_congr (A.kernel_analytic _) eg, coeff_add hgeom hcorr,coeff_geometric]
  ring

/-- Exterior Faber correction in the disk, with its value at infinity. -/
def DiskChart.remainder {K : Set ℂ} {a : ℂ} (A : DiskChart K a) (n : ℕ) (s : ℂ) : ℂ :=
  if s=0 then 0 else (A.faberPolynomial n).eval (a+(A.g s)⁻¹)-s⁻¹^n

open MeasureTheory Real
open scoped NNReal
private theorem coeff_bound_circle {f : ℂ→ℂ} {R : ℝ≥0} (hR : 0<R)
    (hd : DifferentiableOn ℂ f (closedBall 0 R)) {M : ℝ}
    (bound : ∀ w∈sphere (0:ℂ) R, ‖f w‖≤M) (n : ℕ) : ‖scalarCoeff f n‖ ≤ M*(R:ℝ)⁻¹^n := by
  have ser := (hd.hasFPowerSeriesOnBall hR).hasFPowerSeriesAt
  rw [scalarCoeff_eq ser]
  let p := cauchyPowerSeries f 0 R n
  apply (show ‖p (fun _ => 1)‖ ≤ ‖p‖ by simpa using p.le_opNorm (fun _ => 1)).trans
  have hn := norm_cauchyPowerSeries_le f 0 (R:ℝ) n
  change ‖p‖ ≤ circleAverage (fun w => ‖f w‖) 0 R * |(R:ℝ)|⁻¹^n at hn
  simp only [abs_of_nonneg (show 0≤(R:ℝ) from R.2)] at hn
  apply hn.trans
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg (inv_nonneg.mpr R.2) _)
  apply circleAverage_mono_on_of_le_circle
  · exact (hd.continuousOn.norm.mono sphere_subset_closedBall).circleIntegrable R.2
  · simpa [abs_of_nonneg (show 0≤(R:ℝ) from R.2)] using bound

/-- Cauchy's bound on a fixed small circle controls the nth Taylor
coefficient of the two-variable correction as s tends to zero. -/
theorem DiskChart.remainder_continuous_zero {K : Set ℂ} {a : ℂ} (A : DiskChart K a) (n : ℕ) :
    ContinuousAt (A.remainder n) 0 := by
  let r : ℝ≥0 := 1/2
  have hr : 0<(r:ℝ) := by norm_num [r]
  have hr1 : (r:ℝ)<1 := by norm_num [r]
  let S := sphere (0:ℂ) (r:ℝ)
  have hS : IsCompact S := isCompact_sphere _ _
  have ins : S ⊆ ball (0:ℂ) 1 := sphere_subset_closedBall.trans (closedBall_subset_ball hr1)
  have ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr hr.le
  obtain ⟨v,hv,hvmin⟩ := hS.exists_isMinOn ne (A.diff_g.continuousOn.norm.mono ins)
  obtain ⟨u,hu,humax⟩ := hS.exists_isMaxOn ne (A.logDerivative_diff.continuousOn.norm.mono ins)
  let m := ‖A.g v‖
  let B := ‖A.logDerivative u‖
  have hm : 0<m := norm_pos_iff.mpr (fun he => by
    have e := A.bij_g.injOn (ins hv) (mem_ball_self zero_lt_one) (he.trans A.g_zero.symm)
    have hh := mem_sphere_iff_norm.mp hv
    simp [e] at hh
    exact hr.ne hh)
  let E (s : ℂ) := (B*‖A.g s‖/(m/2) + ‖s‖/((r:ℝ)/2))*(r:ℝ)⁻¹^n
  have gcont := A.diff_g.continuousOn.continuousAt (ball_mem_nhds (0:ℂ) zero_lt_one)
  have e0 : Tendsto E (𝓝 0) (𝓝 0) := by
    have c : ContinuousAt E 0 :=
      (((continuousAt_const.mul gcont.norm).div_const _).add (continuousAt_id.norm.div_const _)).mul continuousAt_const
    simpa [E,A.g_zero] using c.tendsto
  have hsmall : ∀ᶠ s in 𝓝 (0:ℂ), ‖A.g s‖<m/2 :=
    gcont.norm.eventually_lt continuousAt_const (by simp [A.g_zero,hm])
  change Tendsto _ _ _
  rw [show A.remainder n 0=0 by simp [DiskChart.remainder],tendsto_zero_iff_norm_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun s => norm_nonneg _)) _ e0
  filter_upwards [hsmall,ball_mem_nhds (0:ℂ) (half_pos hr)] with s hsm hs
  have hsR := mem_ball_zero_iff.mp hs
  by_cases hs0 : s=0
  · simp [hs0,DiskChart.remainder,E,A.g_zero]
  have hs1 := mem_ball_zero_iff.mpr (hsR.trans (by linarith : (r:ℝ)/2<1))
  have gs : A.g s≠0 := fun he => hs0 (A.bij_g.injOn hs1 (mem_ball_self zero_lt_one) (he.trans A.g_zero.symm))
  rw [DiskChart.remainder,if_neg hs0,A.faber_exterior_identity hs1 hs0]
  apply coeff_bound_circle (R:=r) hr ((dividedCorrection_diff A hs1).mono (closedBall_subset_ball hr1))
  intro w hw
  have hnorm : ‖w‖=(r:ℝ) := by simpa only [sub_zero] using mem_sphere_iff_norm.mp hw
  have hgw : m≤‖A.g w‖ := hvmin hw
  have hws : w≠s := fun h => by rw [← h,hnorm] at hsR; linarith
  have hd1 : m/2 ≤ ‖A.g s-A.g w‖ := by
    have e := norm_sub_norm_le (A.g w) (A.g s)
    rw [norm_sub_rev] at e; linarith
  have hd2 : (r:ℝ)/2 ≤ ‖s-w‖ := by
    have e := norm_sub_norm_le w s
    rw [norm_sub_rev,hnorm] at e; linarith
  have hgs : A.g s - A.g w ≠ 0 := norm_pos_iff.mp ((half_pos hm).trans_le hd1)
  have hsw := sub_ne_zero.mpr hws.symm
  have ea : A.kernel (a+(A.g s)⁻¹) w = A.logDerivative w * A.g s/(A.g s-A.g w) := by
    rw [DiskChart.kernel,add_sub_cancel_left]
    rw [show 1-(A.g s)⁻¹*A.g w=(A.g s-A.g w)/(A.g s) by field_simp [gs]]
    field_simp [hgs,gs]
  have eb : (1-s⁻¹*w)⁻¹ = s/(s-w) := by
    rw [show 1-s⁻¹*w=(s-w)/s by field_simp [hs0],inv_div]
  rw [dividedCorrection_identity A hs1 (ins hw) hs0 hws,ea,eb]
  apply (norm_sub_le ..).trans
  rw [norm_div,norm_div,norm_mul]
  exact add_le_add (div_le_div₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (humax hw) (norm_nonneg _)) (half_pos hm) hd1)
    (div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hr) hd2)

theorem DiskChart.remainder_diff {K : Set ℂ} {a : ℂ} (A : DiskChart K a) (n : ℕ) :
    DifferentiableOn ℂ (A.remainder n) (ball 0 1) := by
  apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff (ball_mem_nhds _ zero_lt_one)).mp
  refine ⟨?_,A.remainder_continuous_zero n⟩
  intro s hs
  have h0 : s≠0 := hs.2
  have hg : A.g s≠0 := fun he => h0 (A.bij_g.injOn hs.1 (mem_ball_self zero_lt_one) (he.trans A.g_zero.symm))
  have h := ((A.faberPolynomial n).differentiableAt.comp s
    (((A.diff_g.differentiableAt (isOpen_ball.mem_nhds hs.1)).inv hg).const_add a)).sub
    ((differentiableAt_inv h0).pow n)
  apply h.congr_of_eventuallyEq _ |>.differentiableWithinAt
  filter_upwards [isOpen_ne.mem_nhds h0] with v hv
  simp [DiskChart.remainder,hv]

/-- Bound on the closed-disk limit, using the body's scalar Faber estimate
and compactness instead of assuming a parametrization of its boundary. -/
theorem DiskChart.remainder_le_three {K : Set ℂ} {a : ℂ} (A : DiskChart K a)
    (hK : IsCompact K) (hk : Convex ℝ K) (ha : a∈K) (n : ℕ) {s : ℂ} (hs : s∈ball (0:ℂ) 1) :
    ‖A.remainder n s‖ ≤ 3 := by
  have diff := A.remainder_diff n
  by_contra! bad
  let ε := (‖A.remainder n s‖-3)/3
  have eps : 0<ε := by dsimp [ε]; linarith
  obtain ⟨r,hr,houter⟩ := outer_circle_bound (M:=2) ha (isOpen_invertedExterior hK a) A.diff_f
    A.bij_f A.inverse A.f_zero (A.faberPolynomial n) (show 2<2+ε by linarith)
    (fun _ h => A.faberPolynomial_bound hK hk ha n h)
  have hp : ContinuousAt (fun t:ℝ => t⁻¹^n) 1 := (continuousAt_inv₀ one_ne_zero).pow n
  have near : ∀ᶠ t:ℝ in 𝓝 1, t⁻¹^n<1+ε := hp.eventually_lt continuousAt_const (by simp [eps])
  have enoughR : ∀ᶠ t:ℝ in 𝓝[<] 1, t⁻¹^n<1+ε ∧ max r ‖s‖<t ∧ t<1 :=
    (near.filter_mono nhdsWithin_le_nhds).and
      (((eventually_gt_nhds (max_lt hr (mem_ball_zero_iff.mp hs))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨t,ht,ht0,ht1⟩ := enoughR.exists
  have htpos := (norm_nonneg s).trans_lt ((le_max_right _ _).trans_lt ht0)
  have bound : ‖A.remainder n s‖ ≤ 3+2*ε := by
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0:ℂ)) (r:=t))
    · exact ⟨diff.mono (ball_subset_ball ht1.le),diff.continuousOn.mono (by
        rw [closure_ball _ htpos.ne']; exact closedBall_subset_ball ht1)⟩
    · intro v hv
      have e : ‖v‖=t := by simpa [frontier_ball _ htpos.ne'] using hv
      have vin := mem_ball_zero_iff.mpr (e.trans_lt ht1)
      have v0 := norm_pos_iff.mp (htpos.trans_eq e.symm)
      simp only [DiskChart.remainder,if_neg v0]
      apply (norm_sub_le ..).trans
      rw [norm_pow,norm_inv,e]
      have H := houter v vin ((le_max_left _ _).trans_lt (ht0.trans_eq e.symm))
      linarith
    · exact subset_closure (mem_ball_zero_iff.mpr ((le_max_right _ _).trans_lt ht0))
  dsimp [ε] at bound; linarith

/-- The Faber exterior remainder is bounded by three times the reciprocal
conformal modulus, uniformly in the body, the polynomial degree and the exterior point. -/
theorem DiskChart.faber_remainder_bound {K : Set ℂ} {a : ℂ} (A : DiskChart K a)
    (hK : IsCompact K) (hk : Convex ℝ K) (ha : a∈K) (n : ℕ) {z : ℂ} (hz : z∉K) :
    ‖(A.faberPolynomial n).eval z-(A.reciprocal z)⁻¹^n‖ ≤ 3*‖A.reciprocal z‖ := by
  let w := A.reciprocal z
  have win := A.reciprocal_mem hz
  have wn := A.reciprocal_ne_zero ha hz
  let F (s : ℂ) := A.remainder n s/(3:ℂ)
  have normF (s:ℂ) : ‖F s‖=‖A.remainder n s‖/3 := by simp only [F,norm_div,Complex.norm_ofNat]
  have fd : DifferentiableOn ℂ F (ball 0 1) := (A.remainder_diff n).div_const _
  have f0 : F 0=0 := by simp [F,DiskChart.remainder]
  have finto : MapsTo F (ball 0 1) (ball 0 1) := by
    intro v hv
    rw [mem_ball_zero_iff]
    by_contra! large
    have b (s : ℂ) (hs : s ∈ ball (0:ℂ) 1) : ‖F s‖≤1 := by
      rw [normF,div_le_one (by norm_num)]
      exact A.remainder_le_three hK hk ha n hs
    have eq := le_antisymm (b v hv) large
    have ex := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
      isOpen_ball fd hv (show IsMaxOn (fun s=>‖F s‖) (ball 0 1) v from fun s hs => (b _ hs).trans_eq eq.symm)
      (mem_ball_self zero_lt_one)
    change F 0 = F v at ex
    rw [← ex,f0,norm_zero] at eq; norm_num at eq
  have H := Complex.norm_le_norm_of_mapsTo_ball_self fd finto f0 (mem_ball_zero_iff.mp win)
  rw [normF,div_le_iff₀ (by norm_num)] at H
  have arg : (z-a)⁻¹ ∈ invertedExterior K a := Or.inr (by simpa using hz)
  change A.f (z-a)⁻¹ ≠ 0 at wn
  simpa only [DiskChart.remainder,if_neg wn,DiskChart.reciprocal,A.inverse.1 arg,inv_inv,add_sub_cancel,
    mul_comm] using H

#print axioms DiskChart.faber_exterior_identity
#print axioms DiskChart.remainder_diff
#print axioms DiskChart.faber_remainder_bound
end QuadraticRate.ExteriorChart
