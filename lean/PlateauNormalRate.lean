import PlateauComplete
import PlateauNormalGame

/-! The corner barrier without the grading prefactor gives a true normal
hard instance for every horizon at the condition-number power p(δ). -/
set_option maxHeartbeats 700000
noncomputable section
namespace ICML.PlateauNormalRate
open Metric Set Real Polynomial ICML.PlateauPower ICML.PlateauBarrier ICML.PlateauSharp
open ICML.PlateauNormalGame ICML.PlateauWedge FiniteHorizon.Dynamic

private theorem geometry {δ : ℝ} (hd : 0<δ) (hd1 : δ<1) :
    let p := exponent δ
    0<p-1/4 ∧ BoundaryGeometry δ (p-1/4) p := by
  let α := Real.pi - Real.arcsin δ
  have hα : 0<α := by dsimp [α]; linarith [Real.arcsin_lt_pi_div_two.mpr hd1,Real.pi_pos]
  have hp : 1/4<exponent δ := by
    rw [exponent_eq_corner]
    apply (lt_div_iff₀ (show 0<2*α by positivity)).mpr
    dsimp [α]; linarith [Real.arcsin_pos.mpr hd,Real.pi_pos]
  have pa : exponent δ*α=Real.pi/2 := by
    rw [exponent_eq_corner]
    change Real.pi/(2*α)*α=Real.pi/2
    field_simp [hα.ne']
  have hs := sub_pos.mpr hp
  have cpos : 0<Real.cos (arcsin δ) := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [Real.arcsin_pos.mpr hd,Real.pi_pos],Real.arcsin_lt_pi_div_two.mpr hd1⟩
  exact ⟨hs,geometry_of_ray_facts (G:=G δ (arcsin δ)) hd hd1 hs.le (by linarith)
    (div_nonneg hd.le (by positivity)) rfl pa (by ring)
    (ICML.PlateauComplete.graded_ray_facts hd hd1 hs)⟩

/-- Local polynomial growth on the unweighted disks. The relative dilation
bound controls the boundary values with prefactor exactly one. -/
theorem eval_from_boundary {δ s p : ℝ} (hd : 0<δ) (hd1 : δ<1) (hs : 0≤s)
    (geo : BoundaryGeometry δ s p) :
    ∃ A m₁ : ℝ, 0<A ∧ 0<m₁ ∧ m₁≤1 ∧ ∀ m : ℝ, 0<m → m<m₁ →
      ∀ (T : ℕ) (P : ℂ[X]), P.natDegree≤T → ∀ M : ℝ, 0<M →
      (∀ a : Param m, ‖P.eval (node δ s a)‖≤M) → ‖P.eval 0‖≤exp (A*T*m^p)*M := by
  obtain ⟨K,C,D,r,m₀,_,hC,hD,hr,hm₀,geo⟩ := geo
  refine ⟨C*(1+D),min 1 (min m₀ r),by positivity,lt_min zero_lt_one (lt_min hm₀ hr),
    min_le_left ..,?_⟩
  intro m hm hsm T P deg M hM bounded
  have hm' := hsm.trans_le (min_le_right ..)
  obtain ⟨cut,touch⟩ := geo m hm (hm'.trans_le (min_le_left ..))
  have hr' := hm'.trans_le (min_le_right ..)
  let H := barrier m s p C D
  let F := fun z : ℂ => P.eval z / Complex.exp ((T:ℂ)*H z)
  have dF : DiffContOnCl ℂ F (exterior δ s m r) := by
    apply DifferentiableOn.diffContOnCl
    intro z hz
    have branch := cut z hz
    have power (e : ℝ) : DifferentiableAt ℂ (fun x : ℂ => ((m:ℂ)-x)^(e:ℂ)) z :=
      ((differentiableAt_const _).sub differentiableAt_id).cpow_const branch
    have dH : DifferentiableAt ℂ H z :=
      (differentiableAt_const _).mul ((power p).add ((differentiableAt_const _).mul (power (p-s))))
    exact (P.differentiableAt.div (((differentiableAt_const _).mul dH).cexp) (Complex.exp_ne_zero _)).differentiableWithinAt
  have F_le (z : ℂ) : ‖F z‖≤M ↔ ‖P.eval z‖≤M*exp (T*(H z).re) := by
    simp [F,Complex.norm_exp,Complex.mul_re,div_le_iff₀ (exp_pos _)]
  have bdisk (a : Param m) : ‖node δ s a - (curvature a:ℂ)‖≤δ*curvature a := by
    apply (node_disk hm hd hs a).trans
    rw [mul_comm δ]
    apply mul_le_mul_of_nonneg_left _ (hm.trans_le a.1.property.1).le
    unfold beta
    nlinarith only [mul_nonneg hd.le (weight_pos (s:=s) hm a).le]
  have h0 : (0:ℂ) ∈ closure (exterior δ s m r) := by
    apply subset_closure
    refine ⟨by simpa [mem_ball,abs_of_pos hm] using hr',?_⟩
    rintro ⟨a,ha⟩
    have hx := bdisk a
    have hl : 0<curvature a := hm.trans_le a.1.property.1
    rw [ha,zero_sub,norm_neg,Complex.norm_of_nonneg hl.le] at hx
    nlinarith only [hx,mul_pos (sub_pos.mpr hd1) hl]
  have val := Complex.norm_le_of_forall_mem_frontier_norm_le
    ((isBounded_ball (x:=(m:ℂ)) (r:=r)).subset Set.diff_subset) dF (C:=M) (by
      intro z hz
      obtain ⟨a,_,dist⟩ := touch z hz
      have rad : 0<curvature a*beta δ s a :=
        mul_pos (hm.trans_le a.1.property.1) (mul_pos hd (by linarith [weight_le_one hm hs a]))
      apply (F_le z).mpr
      apply (ICML.PlateauDisk.disk_extrapolate P T deg (curvature a:ℂ) (curvature a*beta δ s a) M rad hM.le (fun u hu =>
        bounded (a.1,⟨u,by simpa [mem_closedBall] using hu⟩)) z).trans
      rw [exp_nat_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (le_max_left ..)) dist T) hM.le) h0
  have hpow : m^s*m^(p-s)=m^p := by
    rw [← Real.rpow_add hm]; congr 1; ring
  have at0 : (H 0).re=C*(1+D)*m^p := by
    dsimp only [H,barrier]
    simp only [sub_zero,←Complex.ofReal_cpow hm.le,←Complex.ofReal_mul,←Complex.ofReal_add,
      Complex.ofReal_re]
    linear_combination C*D*hpow
  rw [mul_comm _ M, show C*(1+D)*T*m^p = T*(C*(1+D)*m^p) by ring, ←at0]
  exact (F_le 0).mp val

/-- At each fixed positive error level, for all sufficiently large κ and
every budget, the same finite-dimensional normal instance enforces the
exponential-in-T lower bound with the original corner exponent. -/
theorem normal_corner_rate {δ : ℝ} (hd : 0<δ) (hd1 : δ<1) :
    ∃ C κ₀ : ℝ, 0<C ∧ 0<κ₀ ∧ ∀ (κ : ℝ) (T : ℕ), κ₀<κ →
      let k := Real.exp (C*T*κ^(-exponent δ))
      (∃ (I : Type) (_ : Fintype I), NormalLower I (1/κ) 1 δ k T) ∧
      k⁻¹^2 ≤ sInf (fixedGuarantees T (1/κ) 1 δ) ∧
      k⁻¹^2 ≤ sInf (changingGuarantees T (1/κ) 1 δ) ∧
      k⁻¹^2 ≤ sSup (primalValues T (1/κ) 1 δ) := by
  obtain ⟨hs,geom⟩ := geometry hd hd1
  obtain ⟨C,m₀,hC,hm₀,htop,eval⟩ := eval_from_boundary hd hd1 hs.le geom
  refine ⟨C,1/m₀,hC,one_div_pos.mpr hm₀,?_⟩
  intro κ T hκ
  let m := 1/κ
  have hκp := (one_div_pos.mpr hm₀).trans hκ
  have hm : 0<m := one_div_pos.mpr hκp
  have hsmall : m<m₀ := by
    apply (div_lt_iff₀ hκp).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hm₀).mp hκ
  have hm1 := hsmall.trans_le htop
  letI : Nonempty (Param m) := ⟨(⟨m,le_rfl,hm1.le⟩,⟨0,by simp⟩)⟩
  let p := exponent δ
  let s := p-1/4
  have en : m^p=κ^(-exponent δ) := by
    simp only [m,p,one_div,Real.inv_rpow hκp.le,Real.rpow_neg hκp.le]
  have e := rates_of_evaluation (node (m:=m) δ s) curvature (node_continuous hm) T
    (exp (C*T*m^p)) m 1 δ (exp_pos _) hm hm1 hd (fun a => a.1.property.1) (fun a => a.1.property.2)
    (by
      intro a
      apply (node_disk hm hd hs.le a).trans
      rw [mul_comm δ]
      apply mul_le_mul_of_nonneg_left _ (hm.trans_le a.1.property.1).le
      unfold beta
      nlinarith only [mul_nonneg hd.le (weight_pos (s:=s) hm a).le])
    (eval m hm hsmall T)
  simpa only [en] using e

end ICML.PlateauNormalRate
