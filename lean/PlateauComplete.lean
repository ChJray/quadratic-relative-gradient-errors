import PlateauSharp
import PlateauClamp

/-! Unconditional sharp lower bound for all adaptive span methods, in the
condition-number normalization of Theorem 3. -/
noncomputable section
namespace ICML.PlateauComplete
open scoped Topology
open Set Metric Real Polynomial ICML.PlateauReal ICML.PlateauSharp ICML.PlateauWedge

/-- The translated ray and clamped-node bounds hold uniformly for all
sufficiently small positive m; their constants only depend on δ, s. -/
theorem graded_ray_facts {δ s : ℝ} (hd : 0 < δ) (hd1 : δ < 1) (hs : 0 < s) :
    RayFacts δ (arcsin δ) s (G δ (arcsin δ)) := by
  let θ := arcsin δ
  have hθ : 0 < θ := Real.arcsin_pos.mpr hd
  have hθu : θ < Real.pi/2 := Real.arcsin_lt_pi_div_two.mpr hd1
  have cs : 0 < cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθu⟩
  have cp : cos θ ≤ 1 := Real.cos_le_one _
  have ht : θ ≤ Real.pi := by linarith [Real.pi_pos]
  have sd : sin θ = δ := Real.sin_arcsin (by linarith) hd1.le
  let r := cos θ/4
  have hr : 0 < r := by dsimp [r]; positivity
  have hcont : Continuous (fun x : ℝ => G δ θ*(x/r)^s) :=
    continuous_const.mul ((Real.continuous_rpow_const hs.le).comp (continuous_id.div_const _))
  have hlim := hcont.tendsto' 0 0 (by simp [Real.zero_rpow hs.ne'])
  obtain ⟨b,hb,hnear⟩ := Metric.eventually_nhds_iff.mp (hlim.eventually_lt_const hθ)
  refine ⟨r,min r b,2/cos θ,hr,lt_min hr hb,div_pos (by norm_num) cs,?_⟩
  intro m hm hmo
  have hmr := (hmo.trans_le (min_le_left _ _)).le
  have hsize : m+r ≤ cos θ := by dsimp [r] at hmr ⊢; linarith
  have hm1 : m ≤ 1 := by linarith
  have hsmall : G δ θ*(m/r)^s ≤ θ :=
    (hnear (show dist m 0 < b by simpa [Real.dist_eq, abs_of_pos hm] using
      (hmo.trans_le (min_le_right r b)))).le
  refine ⟨hm1,hsize.trans cp,?_,?_⟩
  · intro z hz
    exact closure_angle hm hm1 hs.le hd cs ht sd hsize (frontier_subset_closure hz)
  · intro z _ hzr
    exact outer_node hm hmr hr hs.le hd cs ht sd hsize hsmall hzr

theorem sharp_stagnation_curvature (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) :
    ∃ c m₁ : ℝ, 0 < c ∧ 0 < m₁ ∧ ∀ (m : ℝ) (T : ℕ), 0 < m → m < m₁ →
      (T:ℝ) ≤ c*m^(-exponent δ) →
      ∃ (I : Type) (_ : Fintype I), HasFixedPlateau I m δ T := by
  let θ := Real.arcsin δ
  have hθ : 0 < θ := Real.arcsin_pos.mpr hd
  have hθu : θ < Real.pi/2 := Real.arcsin_lt_pi_div_two.mpr hd1
  have cs : 0 < cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],hθu⟩
  have hα : 0 < Real.pi - θ := by linarith [Real.pi_pos]
  have hp : 1/4 < exponent δ := by
    rw [exponent_eq_corner]
    apply (lt_div_iff₀ (show 0 < 2*(Real.pi-θ) by positivity)).mpr
    dsimp [θ] at hθ hθu ⊢
    linarith [Real.pi_pos]
  apply sharp_of_ray_facts hd hd1 (G := G δ θ) (div_nonneg hd.le (by positivity))
  exact graded_ray_facts hd hd1 (sub_pos.mpr hp)

/-- For every fixed δ in (0,1) the same admissible fixed affine report
stalls *every* adaptive span method up to the requested T ≤ c κ^p; κ may
be any sufficiently large real number. No geometric hypotheses remain. -/
theorem sharp_stagnation (δ : ℝ) (hd : 0 < δ) (hd1 : δ < 1) :
    ∃ c κ₀ : ℝ, 0 < c ∧ 0 < κ₀ ∧ ∀ (κ : ℝ) (T : ℕ), κ₀ < κ →
      (T:ℝ) ≤ c*κ^(exponent δ) →
      ∃ (I : Type) (_ : Fintype I), HasFixedPlateau I (1/κ) δ T := by
  obtain ⟨c,m, hc,hm,h⟩ := sharp_stagnation_curvature δ hd hd1
  refine ⟨c,1/m,hc,one_div_pos.mpr hm,?_⟩
  intro κ T hκ hT
  have hκp := (one_div_pos.mpr hm).trans hκ
  have hsmall : 1/κ < m := by
    rw [div_lt_iff₀ hκp, mul_comm]
    exact (div_lt_iff₀ hm).mp hκ
  apply h (1/κ) T (one_div_pos.mpr hκp) hsmall
  simpa only [one_div, Real.rpow_neg (inv_nonneg.mpr hκp.le),
    Real.inv_rpow hκp.le, inv_inv] using hT

end ICML.PlateauComplete
