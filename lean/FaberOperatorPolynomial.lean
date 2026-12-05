import FaberOperatorKernel

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Complex Polynomial Function Filter
open scoped InnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] {K : Set ℂ} {a : ℂ}

private theorem geom_inverse {R : Type*} [Ring R] (X : R) (h : IsUnit (1-X)) (n : ℕ) :
    Ring.inverse (1-X) = ∑ j ∈ Finset.range n, X^j + X^n * Ring.inverse (1-X) := by
  have H := congrArg (fun u : R => u*Ring.inverse (1-X)) (geom_sum_mul_neg X n)
  simp only [Ring.mul_inverse_cancel_right _ _ h,sub_mul,one_mul] at H
  exact (eq_add_of_sub_eq H.symm)

private theorem spow {R : Type*} [Ring R] [Algebra ℂ R] (c : ℂ) (X : R) (j : ℕ) :
    (c • X)^j = c^j • X^j := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ,ih,smul_mul_assoc,mul_smul_comm,smul_smul,pow_succ,pow_succ]

/-- Evaluation of the single, chart-defined polynomial agrees with the
corresponding Taylor coefficient of its noncommutative resolvent kernel. -/
theorem DiskChart.faber_weak_coeff (A : DiskChart K a) (hK : IsCompact K) (hk : Convex ℝ K)
    (ha : a∈K) (C : E→L[ℂ]E) (hr : ∀ v, ‖v‖=1 → ⟪v,C v⟫_ℂ∈K)
    (l : (E→L[ℂ]E)→L[ℂ]ℂ) (n : ℕ) :
    scalarCoeff (fun w => l (A.operatorKernel C w)) n = l (aeval C (A.faberPolynomial n)) := by
  let B := C-a • 1
  let N := A.logDerivative
  let G := A.g
  let D := dslope G 0
  have dN := A.logDerivative_diff.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)
  have dG := A.diff_g.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)
  have dD : AnalyticAt ℂ D 0 := by
    obtain ⟨p,hp⟩ := dG
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  have fac (w : ℂ) : G w=w*D w := by
    by_cases hw : w=0
    · simp [hw,G,A.g_zero]
    · simp [D,dslope_of_ne _ hw,slope_def_module,G,A.g_zero,hw]
  let invD := fun w => Ring.inverse (A.operatorDen C w)
  have dinv : DifferentiableOn ℂ invD (ball 0 1) := fun w hw =>
    (A.operatorDen_diff C w hw).inverse (A.operatorDen_unit hK hk ha C hr hw)
  let tail (w : ℂ) := N w * D w^(n+1) * l (B^(n+1)*invD w)
  have dtail : AnalyticAt ℂ tail 0 := (dN.mul (dD.pow _)).mul
    ((l.analyticAt _).comp (analyticAt_const.mul (dinv.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one))))
  let term (j : ℕ) (w : ℂ) := (N w*G w^j)*l (B^j)
  have dt (j : ℕ) : AnalyticAt ℂ (term j) 0 := (dN.mul (dG.pow j)).mul analyticAt_const
  have kern := A.operatorKernel_diff hK hk ha C hr
  have dk : AnalyticAt ℂ (fun w => l (A.operatorKernel C w)) 0 :=
    (l.analyticAt _).comp (kern.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one))
  have eq : (fun w => l (A.operatorKernel C w)) =ᶠ[𝓝 0]
      (fun w => (∑ j ∈ Finset.range (n+1), term j w) + w^(n+1)*tail w) := by
    filter_upwards [ball_mem_nhds (0:ℂ) zero_lt_one] with w hw
    have h := geom_inverse (G w • B) (A.operatorDen_unit hK hk ha C hr hw) (n+1)
    change l (N w • Ring.inverse (1-G w • B)) = _
    rw [map_smul,h,map_add,map_sum,smul_eq_mul,mul_add,Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      simp only [spow,map_smul,smul_eq_mul,term,mul_assoc]
    · rw [spow,smul_mul_assoc,map_smul,smul_eq_mul]
      change N w*(G w^(n+1)*l (B^(n+1)*invD w)) = _
      dsimp only [tail]; rw [fac w,mul_pow]; ring
  have htail : AnalyticAt ℂ (fun w : ℂ => w^(n+1)*tail w) 0 := (analyticAt_id.pow _).mul dtail
  have hsum : AnalyticAt ℂ (fun w => ∑ j ∈ Finset.range (n+1), term j w) 0 := (Finset.range (n+1)).analyticAt_fun_sum (fun j _ => dt j)
  rw [coeff_congr dk eq,coeff_add hsum htail,coeff_vanish dtail,add_zero,coeff_sum _ (fun j _ => dt j)]
  simp only [DiskChart.faberPolynomial,map_sum,map_mul,aeval_C,map_pow,map_sub,aeval_X,
    ←Algebra.smul_def]
  apply Finset.sum_congr rfl
  intro j hj
  have hscalar : AnalyticAt ℂ (fun w => N w*G w^j) 0 := dN.mul (dG.pow j)
  change scalarCoeff (fun w => (N w*G w^j)*l (B^j)) n = _
  rw [coeff_mul_const hscalar (l (B^j))]
  simp [B,N,G,Algebra.algebraMap_eq_smul_one]

theorem DiskChart.faber_operator_bound (A : DiskChart K a) (hK : IsCompact K) (hk : Convex ℝ K)
    (ha : a∈K) (C : E→L[ℂ]E) (hr : ∀ v, ‖v‖=1 → ⟪v,C v⟫_ℂ∈K)
    (n : ℕ) : ‖aeval C (A.faberPolynomial n)‖≤2 := by
  have diff := A.operatorKernel_diff hK hk ha C hr
  obtain ⟨p,⟨R,hR⟩⟩ := diff.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)
  have eq : p.coeff n = aeval C (A.faberPolynomial n) := by
    ext x
    apply ext_inner_left ℂ
    intro y
    let l := (innerSL ℂ y).comp (ContinuousLinearMap.apply ℂ E x)
    have h := A.faber_weak_coeff hK hk ha C hr l n
    change scalarCoeff (l ∘ A.operatorKernel C) n = _ at h
    rw [scalarCoeff_eq (l.comp_hasFPowerSeriesOnBall hR).hasFPowerSeriesAt] at h
    exact h
  rw [←eq]
  by_cases hn : n=0
  · subst n
    have h := hR.hasFPowerSeriesAt.coeff_zero 1
    change p.coeff 0 = A.operatorKernel C 0 at h
    rw [h,A.operatorKernel_zero]; exact ContinuousLinearMap.norm_id_le.trans (by norm_num)
  exact OperatorMean.coefficient_norm_le_two diff hR.hasFPowerSeriesAt (A.operatorKernel_zero C)
    (fun _ hw v => A.operatorKernel_positive hK hk ha C hr hw v) n hn

end QuadraticRate.ExteriorChart
