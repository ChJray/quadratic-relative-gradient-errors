import FaberVerifiedRate
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Complex
open scoped ComplexConjugate

private def centerChange (a b w : ℂ) : ℂ := w / (1+(a-b)*w)

private theorem change_den {K : Set ℂ} {a b w : ℂ} (hb : b ∈ K)
    (hw : w ∈ invertedExterior K a) : 1+(a-b)*w ≠ 0 := by
  rcases hw with rfl | h
  · simp
  intro he
  by_cases h0 : w=0
  · simp [h0] at he
  have eq : a + w⁻¹ = b := by
    field_simp [h0]
    linear_combination he
  exact h (eq ▸ hb)

private theorem change_eq {a b w : ℂ} (hw : w ≠ 0) :
    centerChange a b w = (a+w⁻¹-b)⁻¹ := by
  unfold centerChange
  rw [div_eq_mul_inv, show a+w⁻¹-b=(1+(a-b)*w)/w by field_simp [hw]; ring]
  simp [div_eq_mul_inv, mul_comm]

private theorem change_map {K : Set ℂ} {a b : ℂ} :
    MapsTo (centerChange a b) (invertedExterior K a) (invertedExterior K b) := by
  intro w hw
  by_cases h0 : w=0
  · simp [h0,centerChange]
  right
  rw [change_eq h0,inv_inv,add_sub_cancel]
  exact hw.resolve_left h0

private theorem change_left {K : Set ℂ} {a b : ℂ} (hb : b ∈ K)
    {w : ℂ} (hw : w ∈ invertedExterior K a) : centerChange b a (centerChange a b w) = w := by
  by_cases h0 : w=0
  · simp [h0,centerChange]
  have hc : centerChange a b w ≠ 0 := div_ne_zero h0 (change_den hb hw)
  rw [change_eq hc,change_eq h0,inv_inv,add_sub_cancel,add_sub_cancel_left,inv_inv]

private theorem change_diff {K : Set ℂ} {a b : ℂ} (hb : b ∈ K) :
    DifferentiableOn ℂ (centerChange a b) (invertedExterior K a) :=
  differentiableOn_id.div ((differentiableOn_const _).add
    ((differentiableOn_const _).mul differentiableOn_id)) (fun _ hw => change_den hb hw)

/-- Translating the inversion center to any point of K gives another
normalized conformal disk chart, including when the new center is on the boundary. -/
def DiskChart.recenter {K : Set ℂ} {a b : ℂ} (C : DiskChart K a)
    (hK : IsCompact K) (ha : a∈K) (hb : b∈K) : DiskChart K b := by
  let A := centerChange a b
  let B := centerChange b a
  have hA : BijOn A (invertedExterior K a) (invertedExterior K b) :=
    (show InvOn B A (invertedExterior K a) (invertedExterior K b) from
      ⟨fun _ hx => change_left hb hx, fun _ hy => change_left ha hy⟩).bijOn change_map change_map
  have hB : BijOn B (invertedExterior K b) (invertedExterior K a) :=
    hA.symm ⟨fun _ hy => change_left ha hy,fun _ hx => change_left hb hx⟩
  let f := C.f ∘ B
  let g := A ∘ C.g
  have hf : DifferentiableOn ℂ f (invertedExterior K b) := C.diff_f.comp (change_diff ha) hB.mapsTo
  have hg : DifferentiableOn ℂ g (ball 0 1) := (change_diff hb).comp C.diff_g C.bij_g.mapsTo
  have bf := C.bij_f.comp hB
  have bg := hA.comp C.bij_g
  refine ⟨f,g,hf,hg,bf,bg,?_,by simp [f,B,centerChange,C.f_zero],
    by simp [g,A,centerChange,C.g_zero],fun _ hx =>
      deriv_ne_zero_of_inj (isOpen_invertedExterior hK b) hf bf.injOn hx,
      fun _ hw => deriv_ne_zero_of_inj isOpen_ball hg bg.injOn hw⟩
  constructor
  · intro x hx
    simp only [f,g,Function.comp_apply,C.inverse.1 (hB.mapsTo hx)]
    exact change_left ha hx
  · intro w hw
    simp only [f,g,Function.comp_apply]
    rw [show B (A (C.g w)) = C.g w from change_left hb (C.bij_g.mapsTo hw),C.inverse.2 hw]

/-- Dilation inside the inverted star domain is a holomorphic disk
self-map fixing zero. Schwarz's lemma bounds its radial derivative. -/
theorem DiskChart.starlike_tangent {K : Set ℂ} {a : ℂ} (C : DiskChart K a)
    (hK : IsCompact K) (hk : Convex ℝ K) (ha : a ∈ K) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) :
    0 ≤ (conj w * (deriv C.f (C.g w) * C.g w)).re := by
  have openU := isOpen_invertedExterior hK a
  have hs := starConvex_invertedExterior hk ha
  have gw := C.bij_g.mapsTo hw
  have bound (s : ℝ) (h0 : 0≤s) (h1 : s≤1) : ‖C.f (s*C.g w)‖ ≤ ‖w‖ := by
    let u (v : ℂ) := (s:ℂ) * C.g v
    have hm : MapsTo u (ball 0 1) (invertedExterior K a) := fun x hx => by
      simpa only [u,← Complex.real_smul] using hs.smul_mem (C.bij_g.mapsTo hx) h0 h1
    have d := C.diff_f.comp ((differentiableOn_const (s:ℂ)).mul C.diff_g) hm
    have m := C.bij_f.mapsTo.comp hm
    have zr : (C.f ∘ u) 0=0 := by simp [u,C.g_zero,C.f_zero]
    simpa only [u,Function.comp_apply,sub_zero] using Complex.norm_le_norm_of_mapsTo_ball_self d m zr hw
  let H (s : ℝ) := (conj w * C.f (s * C.g w)).re
  have diff : HasDerivAt H (conj w * (deriv C.f (C.g w) * C.g w)).re 1 := by
    have hf := (C.diff_f.differentiableAt (openU.mem_nhds gw)).hasDerivAt
    have hx : HasDerivAt (fun s : ℂ => s*C.g w) (C.g w) ((1:ℝ):ℂ) := by
      simpa using ((hasDerivAt_id ((1:ℝ):ℂ)).mul_const (C.g w))
    have H1 : HasDerivAt C.f (deriv C.f (C.g w)) (((1:ℝ):ℂ)*C.g w) := by simpa using hf
    exact ((H1.comp ((1:ℝ):ℂ) hx).const_mul (conj w)).real_of_complex
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' notMem_Iio_self).mp diff.hasDerivWithinAt)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [eventually_gt_nhds (show (0:ℝ)<1 by norm_num)] with s hs hs1
  have n : (conj w * C.f (s*C.g w)).re ≤ ‖w‖*‖w‖ := (Complex.re_le_norm (conj w * C.f (s*C.g w))).trans (by
    rw [norm_mul,Complex.norm_conj]; exact mul_le_mul_of_nonneg_left (bound s hs.le hs1.le) (norm_nonneg _))
  have e : H 1 = ‖w‖*‖w‖ := by
    simp only [H,ofReal_one,one_mul,C.inverse.2 hw,← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re,Complex.normSq_eq_norm_sq,pow_two]
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (n.trans_eq e.symm)) (sub_nonpos.mpr hs1.le)

/-- The regularized logarithmic derivative of a normalized inverse chart. -/
def DiskChart.logDerivative {K : Set ℂ} {a : ℂ} (C : DiskChart K a) (w : ℂ) : ℂ :=
  deriv C.g w / dslope C.g 0 w

theorem DiskChart.logDerivative_zero {K : Set ℂ} {a : ℂ} (C : DiskChart K a) :
    C.logDerivative 0=1 := by simp [DiskChart.logDerivative,C.regular_g 0 (mem_ball_self zero_lt_one)]

theorem DiskChart.logDerivative_eq {K : Set ℂ} {a : ℂ} (C : DiskChart K a)
    {w : ℂ} (hw : w ≠ 0) : C.logDerivative w = w * deriv C.g w / C.g w := by
  simp only [DiskChart.logDerivative,dslope_of_ne _ hw,slope_def_module,sub_zero,C.g_zero,
    smul_eq_mul,div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem DiskChart.logDerivative_diff {K : Set ℂ} {a : ℂ} (C : DiskChart K a) :
    DifferentiableOn ℂ C.logDerivative (ball 0 1) := by
  apply (C.diff_g.deriv isOpen_ball).div
    ((Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr C.diff_g)
  intro w hw
  by_cases h0 : w=0
  · simpa [h0] using C.regular_g 0 (mem_ball_self zero_lt_one)
  · simp only [dslope_of_ne _ h0,slope_def_module,C.g_zero,sub_zero,smul_eq_mul,ne_eq,
      mul_eq_zero,inv_eq_zero,not_or]
    exact ⟨h0, fun he => h0 (C.bij_g.injOn hw (mem_ball_self zero_lt_one) (he.trans C.g_zero.symm))⟩

private theorem differentiable_inverse_product {K : Set ℂ} {a : ℂ} (C : DiskChart K a)
    (hK : IsCompact K) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) :
    deriv C.f (C.g w) * deriv C.g w = 1 := by
  have he : C.f ∘ C.g =ᶠ[𝓝 w] id :=
    Filter.Eventually.mono (isOpen_ball.mem_nhds hw) (fun v hv => C.inverse.2 hv)
  have h := he.deriv_eq
  simpa [deriv_comp w (C.diff_f.differentiableAt ((isOpen_invertedExterior hK a).mem_nhds (C.bij_g.mapsTo hw)))
    (C.diff_g.differentiableAt (isOpen_ball.mem_nhds hw))] using h

theorem DiskChart.logDerivative_nonneg {K : Set ℂ} {a : ℂ} (C : DiskChart K a)
    (hK : IsCompact K) (hk : Convex ℝ K) (ha : a ∈ K) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) :
    0 ≤ (C.logDerivative w).re := by
  by_cases h0 : w=0
  · rw [h0,C.logDerivative_zero]; norm_num
  have hg := C.regular_g w hw
  have hgw : C.g w ≠ 0 := fun he => h0 (C.bij_g.injOn hw (mem_ball_self zero_lt_one) (he.trans C.g_zero.symm))
  have e : conj w * (deriv C.f (C.g w) * C.g w) = (normSq w:ℂ) * (C.logDerivative w)⁻¹ := by
    rw [C.logDerivative_eq h0,Complex.normSq_eq_conj_mul_self,inv_div]
    have hd : deriv C.f (C.g w) = 1 / deriv C.g w := (eq_div_iff hg).mpr (differentiable_inverse_product C hK hw)
    rw [hd]
    field_simp [hg,h0]
  have h := C.starlike_tangent hK hk ha hw
  simp only [e,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.inv_re] at h
  have h1 := (mul_nonneg_iff_of_pos_left (Complex.normSq_pos.mpr h0)).mp h
  have hn : 0 < normSq (C.logDerivative w) := Complex.normSq_pos.mpr (by
    rw [C.logDerivative_eq h0]; exact div_ne_zero (mul_ne_zero h0 hg) hgw)
  simpa only [zero_mul] using (le_div_iff₀ hn).mp h1

/-- Strict positivity of the logarithmic derivative inside the disk. In
particular the support inequality applies with any boundary point as center. -/
theorem DiskChart.logDerivative_pos {K : Set ℂ} {a : ℂ} (C : DiskChart K a)
    (hK : IsCompact K) (hk : Convex ℝ K) (ha : a ∈ K) {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) :
    0 < (C.logDerivative w).re := by
  let E (z : ℂ) := Complex.exp (-C.logDerivative z)
  have d : DifferentiableOn ℂ E (ball 0 1) := Complex.differentiable_exp.comp_differentiableOn C.logDerivative_diff.neg
  have n {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : ‖E z‖ ≤ 1 := by
    change ‖Complex.exp (-C.logDerivative z)‖≤1
    rw [Complex.norm_exp,Complex.neg_re,Real.exp_le_one_iff]
    exact neg_nonpos.mpr (C.logDerivative_nonneg hK hk ha hz)
  by_contra! e
  have eq := le_antisymm e (C.logDerivative_nonneg hK hk ha hw)
  have n1 : ‖E w‖=1 := by simp [E,Complex.norm_exp,eq]
  have maxAt : IsMaxOn (fun z => ‖E z‖) (ball (0:ℂ) 1) w :=
    fun z hz => (n hz).trans_eq n1.symm
  have eq0 := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected isOpen_ball
    d hw maxAt (mem_ball_self zero_lt_one)
  have := congrArg norm eq0
  simp only [Function.const_apply,n1,E,C.logDerivative_zero,Complex.norm_exp,Complex.neg_re,Complex.one_re,
    Real.exp_eq_one_iff] at this
  norm_num at this

#print axioms DiskChart.recenter
#print axioms DiskChart.logDerivative_pos
end QuadraticRate.ExteriorChart
