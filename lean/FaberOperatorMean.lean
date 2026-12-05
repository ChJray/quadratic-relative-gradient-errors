import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A disk Carathéodory coefficient bound for analytic operator kernels.
Testing the accretive kernel on a rotating sum x + ζ y gives the constant two
in operator norm, including for nonnormal operators. -/
noncomputable section
namespace QuadraticRate.OperatorMean
open Complex Real Set Metric Filter
open scoped NNReal Topology InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem moment {f : ℂ→ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hp : HasFPowerSeriesAt f p 0)
    {ρ : ℝ} (hr : 0<ρ) (hr1 : ρ<1) (n : ℕ) :
    circleAverage (fun z => z⁻¹^n * f z) 0 ρ = p.coeff n := by
  let R : ℝ≥0 := ⟨ρ,hr.le⟩
  have hcl : closedBall (0:ℂ) (R:ℝ) ⊆ ball 0 1 := closedBall_subset_ball hr1
  have h := (hf.mono hcl).hasFPowerSeriesOnBall (show 0<R from hr)
  have eq := h.hasFPowerSeriesAt.eq_formalMultilinearSeries hp
  rw [←eq]
  change _ = cauchyPowerSeries f 0 ρ n (fun _ => 1)
  rw [circleAverage_eq_circleIntegral hr.ne',cauchyPowerSeries_apply]
  simp only [sub_zero,one_div,smul_eq_mul,mul_left_comm]

/-- The scalar two-by-two test behind the operator coefficient inequality.
Only four holomorphic matrix entries occur. -/
theorem two_entry {a b c d : ℂ→ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ} (n : ℕ) (hn : n≠0)
    (ha : DifferentiableOn ℂ a (ball 0 1)) (hb : DifferentiableOn ℂ b (ball 0 1))
    (hc : DifferentiableOn ℂ c (ball 0 1)) (hd : DifferentiableOn ℂ d (ball 0 1))
    (hp : HasFPowerSeriesAt c p 0)
    (pos : ∀ z∈ball (0:ℂ) 1, ∀ q : ℂ, ‖q‖=1 → 0≤(a z+d z+q*b z+conj q*c z).re) :
    -(a 0+d 0).re ≤ (p.coeff n).re := by
  have atR (ρ : ℝ) (hr : 0<ρ) (hr1 : ρ<1) :
      -(a 0+d 0).re ≤ ρ^n*(p.coeff n).re := by
    let G := fun z : ℂ => a z+d z+(z/(ρ:ℂ))^n*b z
    let H := fun z : ℂ => z⁻¹^n*c z
    let J := fun z : ℂ => G z+(ρ:ℂ)^n*H z
    have holo : DifferentiableOn ℂ G (ball 0 1) :=
      (ha.add hd).add (((differentiableOn_id.div_const _).pow n).mul hb)
    have cl : closedBall (0:ℂ) |ρ| ⊆ ball 0 1 :=
      closedBall_subset_ball (by rwa [abs_of_pos hr])
    have avgG : circleAverage G 0 ρ=a 0+d 0 := by
      rw [circleAverage_of_differentiable_on (fun z hz => holo.differentiableAt (isOpen_ball.mem_nhds (cl hz)))]
      simp [G,hn]
    have avgH := moment hc hp hr hr1 n
    have sphereN (z : ℂ) (hz : z∈sphere (0:ℂ) |ρ|) : ‖z‖=ρ := by
      simpa only [mem_sphere,dist_zero_right,abs_of_pos hr] using hz
    have cb : sphere (0:ℂ) |ρ| ⊆ ball 0 1 := sphere_subset_closedBall.trans cl
    have hH : ContinuousOn H (sphere 0 |ρ|) := by
      apply ContinuousOn.mul _ (hc.continuousOn.mono cb)
      exact (continuousOn_id.inv₀ (fun z hz => norm_pos_iff.mp ((sphereN z hz).symm ▸ hr))).pow n
    have hgi := (holo.continuousOn.mono cb).circleIntegrable'
    have hhi := hH.circleIntegrable'
    have hJ : ContinuousOn J (sphere 0 |ρ|) :=
      (holo.continuousOn.mono cb).add (continuousOn_const.mul hH)
    have avgJ : circleAverage J 0 ρ = a 0+d 0 + (ρ:ℂ)^n*p.coeff n := by
      change circleAverage (G + ((ρ:ℂ)^n • H)) 0 ρ = _
      rw [circleAverage_add hgi (hhi.const_smul (a:=(ρ:ℂ)^n)),circleAverage_smul,avgG]
      exact congrArg (fun z => a 0+d 0+(ρ:ℂ)^n*z) avgH
    have bound : ∀ z∈sphere (0:ℂ) |ρ|, 0≤(J z).re := by
      intro z hz
      let q := z/(ρ:ℂ)
      have qn : ‖q‖=1 := by simp only [q,norm_div,sphereN _ hz, Complex.norm_of_nonneg hr.le,div_self hr.ne']
      have invq : conj q=q⁻¹ := by
        have hnq : q≠0 := norm_pos_iff.mp (qn.symm ▸ zero_lt_one)
        calc
          conj q = (conj q*q)*q⁻¹ := by field_simp
          _ = q⁻¹ := by rw [Complex.conj_mul',qn]; norm_num
      have id : conj (q^n)=(ρ:ℂ)^n*z⁻¹^n := by
        rw [map_pow,invq]; simp [q,div_eq_mul_inv,mul_pow]
      have test := pos z (cb hz) (q^n) (by simp [qn])
      rw [id] at test
      simpa only [J,G,H,q,mul_assoc] using test
    have integr := hJ.circleIntegrable'
    let L := -Complex.reCLM
    have posmean := circleAverage_mono_on_of_le_circle
      ((L.continuous.comp_continuousOn hJ).circleIntegrable' (R:=ρ))
      (fun z hz => show L (J z)≤0 from neg_nonpos.mpr (bound z hz))
    change circleAverage (L ∘ J) 0 ρ ≤ 0 at posmean
    rw [L.circleAverage_comp_comm integr,avgJ] at posmean
    change -(a 0+d 0+(ρ:ℂ)^n*p.coeff n).re≤0 at posmean
    rw [Complex.add_re,←Complex.ofReal_pow,Complex.re_ofReal_mul] at posmean
    linarith
  have ev : ∀ᶠ ρ : ℝ in 𝓝[<] 1, -(a 0+d 0).re ≤ ρ^n*(p.coeff n).re :=
    Filter.mem_of_superset (Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num))
      (fun ρ hρ => atR ρ hρ.1 hρ.2)
  have lim : Tendsto (fun ρ : ℝ => ρ^n*(p.coeff n).re) (𝓝[<] 1) (𝓝 (1^n*(p.coeff n).re)) :=
    ((continuous_pow n).mul continuous_const).continuousAt.continuousWithinAt
  simpa using ge_of_tendsto lim ev

/-- Every positive-degree coefficient of a normalized holomorphic accretive
operator function on the disk has operator norm at most 2. -/
theorem coefficient_norm_le_two {F : ℂ→(E→L[ℂ]E)}
    {p : FormalMultilinearSeries ℂ ℂ (E→L[ℂ]E)}
    (hf : DifferentiableOn ℂ F (ball 0 1)) (hp : HasFPowerSeriesAt F p 0)
    (h0 : F 0=ContinuousLinearMap.id ℂ E)
    (positive : ∀ z∈ball (0:ℂ) 1, ∀ v : E, 0≤(⟪v,F z v⟫_ℂ).re)
    (n : ℕ) (hn : n≠0) : ‖p.coeff n‖≤2 := by
  let A := p.coeff n
  let l (u v : E) := (innerSL ℂ u).comp (ContinuousLinearMap.apply ℂ E v)
  have analytic (u v : E) : DifferentiableOn ℂ (fun z => ⟪u,F z v⟫_ℂ) (ball 0 1) :=
    (l u v).differentiable.comp_differentiableOn hf
  have bound (x y : E) : -(‖x‖^2+‖y‖^2) ≤ (⟪y,A x⟫_ℂ).re := by
    obtain ⟨R,hR⟩ := hp
    have hc := ((l y x).comp_hasFPowerSeriesOnBall hR).hasFPowerSeriesAt
    have test := two_entry n hn (analytic x x) (analytic x y) (analytic y x) (analytic y y) hc
      (by
        intro z hz q hq
        have H := positive z hz (x+q • y)
        have eq : conj q * q=1 := by rw [Complex.conj_mul',hq]; norm_num
        simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right] at H
        convert H using 1
        congr 1
        linear_combination -⟪y,F z y⟫_ℂ * eq)
    change -(⟪x,F 0 x⟫_ℂ+⟪y,F 0 y⟫_ℂ).re ≤ (⟪y,A x⟫_ℂ).re at test
    rw [h0] at test
    change -(Complex.re ⟪x,x⟫_ℂ+Complex.re ⟪y,y⟫_ℂ) ≤ _ at test
    simpa only [←inner_self_eq_norm_sq (𝕜:=ℂ)] using test
  apply A.opNorm_le_bound (by norm_num)
  intro x
  by_cases hz : A x=0
  · simp [hz]
  have ax := norm_pos_iff.mpr hz
  have xx : x≠0 := fun h => hz (by rw [h,map_zero])
  have xn := norm_pos_iff.mpr xx
  let t := ‖x‖ / ‖A x‖
  have ht : 0<t := div_pos xn ax
  let y := -(t:ℂ) • A x
  have yn : ‖y‖=‖x‖ := by
    simp only [y,norm_smul,norm_neg,Complex.norm_of_nonneg ht.le,t,div_mul_cancel₀ _ ax.ne']
  have eq : (⟪y,A x⟫_ℂ).re = -(‖x‖*‖A x‖) := by
    simp only [y,inner_smul_left,map_neg,Complex.conj_ofReal,neg_mul,Complex.neg_re,Complex.re_ofReal_mul,t]
    change -(_ * RCLike.re ⟪A x,A x⟫_ℂ)=_
    rw [inner_self_eq_norm_sq (𝕜:=ℂ)]
    field_simp
  have b := bound x y
  rw [yn,eq] at b
  apply le_of_mul_le_mul_left (a:=‖x‖) _ xn
  nlinarith only [b]
end QuadraticRate.OperatorMean
