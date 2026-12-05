import DynamicZeroLimit

open scoped BigOperators InnerProductSpace Matrix Topology ENNReal
open Set Filter MeasureTheory
namespace FiniteHorizon.Dynamic
noncomputable section

private theorem positive_nonempty (T : ℕ) {μ L δ : ℝ} (hm : 0<μ) (hl : μ<L) (hd : 0<δ) :
    (primalValues T μ L δ).Nonempty := by
  obtain ⟨w,hw,hD,hR⟩ := SDPBridge.strictPoint T (ε := 1) hm hl hd
  obtain ⟨G,K,H,h,hf,_⟩ := mixture_lifts_to_primal μ L δ 1 w hw hD.posSemidef hR.posSemidef
  exact ⟨h,G,K,H,hf⟩

theorem primal_downward {T : ℕ} {μ L δ h t : ℝ} (hh : h ∈ primalValues T μ L δ) (ht : t≤h) :
    t ∈ primalValues T μ L δ := by
  obtain ⟨G,K,H,hs,hb,hl,hn,hr,hd⟩ := hh
  exact ⟨G,K,H,hs,hb,hl,hn,fun x => (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (hr x),hd⟩

theorem zero_primal_at_zero (T : ℕ) {μ L : ℝ} (hm : 0<μ) (hl : μ<L) :
    0 ∈ primalValues T μ L 0 := by
  apply primal_at_zero_from_positive hm.le hl
  intro δ hd _
  obtain ⟨h,G,K,H,hs,hb,hloc,hn,_,hsupply⟩ := positive_nonempty T hm hl hd
  obtain ⟨Y,A,_,_,hy⟩ := three_moment_realization G K H μ L hl hs hb hloc
  refine ⟨G,K,H,hs,hb,hloc,hn,?_,hsupply⟩
  intro x
  change 0 * _ ≤ x ⬝ᵥ (G *ᵥ x)
  rw [zero_mul,←(hy x x).1,real_inner_self_eq_norm_sq]
  exact sq_nonneg _

/-- Any accuracy above the zero-error SDP value is already available at
some strictly positive error radius. -/
theorem positive_radius_below_target {T : ℕ} {μ L η : ℝ} (hm : 0<μ) (hl : μ<L)
    (ht : sSup (primalValues T μ L 0)<η) :
    ∃ δ : ℝ, 0<δ ∧ δ≤1 ∧ sSup (primalValues T μ L δ)<η := by
  by_contra! hx
  obtain ⟨h,hh,hη⟩ := exists_between ht
  have hz : h ∈ primalValues T μ L 0 := primal_at_zero_from_positive hm.le hl (by
    intro δ hd hu
    obtain ⟨v,hv,hho⟩ := exists_lt_of_lt_csSup (positive_nonempty T hm hl hd) (hη.trans_le (hx δ hd hu))
    exact primal_downward hv hho.le)
  exact (not_le_of_gt hh) (le_csSup (primalValues_bounded _ _ _ _) hz)

theorem primal_error_mono {T : ℕ} {μ L a b : ℝ} (hl : μ<L) (ha : 0≤a) (hab : a≤b) :
    primalValues T μ L a ⊆ primalValues T μ L b := by
  rintro h ⟨G,K,H,hs,hb,hloc,hn,hr,hd⟩
  obtain ⟨Y,A,_,_,hy⟩ := three_moment_realization G K H μ L hl hs hb hloc
  refine ⟨G,K,H,hs,hb,hloc,hn,hr,?_⟩
  intro c
  let u := monoS T c
  have hq : 0 ≤ u ⬝ᵥ (H *ᵥ u) := by rw [←(hy u u).2.2,real_inner_self_eq_norm_sq]; positivity
  have hs := mul_le_mul_of_nonneg_right ((sq_le_sq₀ ha (ha.trans hab)).2 hab) hq
  have h1 := hd c
  change _ - _ + (1-a^2)*(u ⬝ᵥ (H *ᵥ u)) ≤ 0 at h1
  change _ - _ + (1-b^2)*(u ⬝ᵥ (H *ᵥ u)) ≤ 0
  linarith

theorem primal_value_right_continuous_at_zero (T : ℕ) {μ L : ℝ} (hm : 0<μ) (hl : μ<L) :
    Tendsto (fun δ => sSup (primalValues T μ L δ)) (𝓝[>] 0) (𝓝 (sSup (primalValues T μ L 0))) := by
  let v := sSup (primalValues T μ L 0)
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨d,hd,_,hupper⟩ := positive_radius_below_target hm hl (lt_add_of_pos_right v he)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)] with z hz hzd
  have hz' : 0<z := hz
  have hzd' : z<d := hzd
  have low : v≤sSup (primalValues T μ L z) := csSup_le ⟨0,zero_primal_at_zero T hm hl⟩
    (fun _ hh => le_csSup (primalValues_bounded _ _ _ _) (primal_error_mono hl le_rfl hz'.le hh))
  have high : sSup (primalValues T μ L z) ≤ sSup (primalValues T μ L d) :=
    csSup_le (positive_nonempty T hm hl hz') (fun _ hh =>
      le_csSup (primalValues_bounded _ _ _ _) (primal_error_mono hl hz'.le hzd'.le hh))
  change dist _ v<ε
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr low)]
  linarith

/-- Zero relative error is a legal report process for every positive radius. -/
theorem exact_conditional_of_positive {T : ℕ} {μ L δ η : ℝ}
    (hg : η ∈ conditionalSpanGuarantees T μ L δ) : η ∈ conditionalSpanGuarantees T μ L 0 := by
  intro V _ _ _
  obtain ⟨r,hr⟩ := hg V
  refine ⟨r,?_⟩
  intro Ω _ ρ _ hist A v d hs hb hm hd
  apply hr Ω ρ hist A v d hs hb hm
  intro j hj E hE
  apply (hd j hj E hE).trans
  apply lintegral_mono
  intro ω
  apply ENNReal.ofReal_le_ofReal
  simp only [zero_pow (by norm_num : 2 ≠ 0),zero_mul]
  positivity

theorem conditional_span_above_nonnegative_error {T : ℕ} {μ L δ η : ℝ} (hm : 0<μ) (hl : μ<L)
    (hd : 0≤δ) (h : sSup (primalValues T μ L δ)<η) :
    η ∈ conditionalSpanGuarantees T μ L δ := by
  rcases hd.eq_or_lt with he|hd
  · subst δ
    obtain ⟨d,hpos,_,ht⟩ := positive_radius_below_target hm hl h
    exact exact_conditional_of_positive (conditional_span_above_primal hm hl hpos ht)
  · exact conditional_span_above_primal hm hl hd h

/-- Exact reports close all four span minimax games at δ=0, over the same
dimension supremum as the positive-noise theorem. -/
theorem exact_span_minimax (T : ℕ) {μ L : ℝ} (hm : 0<μ) (hl : μ<L) :
    let v := sSup (primalValues T μ L 0)
    IsGLB (fixedGuarantees T μ L 0) v ∧ IsGLB (changingGuarantees T μ L 0) v ∧
    IsGLB (conditionalSpanGuarantees T μ L 0) v ∧ IsGLB (seededSpanGuarantees T μ L 0) v := by
  let v := sSup (primalValues T μ L 0)
  have ne : (primalValues T μ L 0).Nonempty := ⟨0,zero_primal_at_zero T hm hl⟩
  have lo (r : ℝ) (hr : r ∈ fixedGuarantees T μ L 0) : v≤r :=
    csSup_le ne (fun h hh => fixed_bound_of_primal μ L 0 h r hl le_rfl hh hr)
  have lr (r : ℝ) (hr : r ∈ seededSpanGuarantees T μ L 0) : v≤r :=
    csSup_le ne (fun _ hh => seeded_lower_of_primal hl le_rfl hh hr)
  have up (ε : ℝ) (he : 0<ε) : v+ε ∈ conditionalSpanGuarantees T μ L 0 := by
    obtain ⟨δ,hd,_,hη⟩ := positive_radius_below_target hm hl (lt_add_of_pos_right v he)
    exact exact_conditional_of_positive (conditional_span_above_primal hm hl hd hη)
  have c := conditional_span_subset_changing (T:=T) μ L 0
  have f := changing_subset_fixed T μ L 0 le_rfl
  have q := conditional_subset_seeded T μ L 0
  refine ⟨minimax_limit lo (fun ε he => ⟨_,f (c (up ε he)),le_rfl⟩),
    minimax_limit (fun _ hr => lo _ (f hr)) (fun ε he => ⟨_,c (up ε he),le_rfl⟩),
    minimax_limit (fun _ hr => lo _ (f (c hr))) (fun ε he => ⟨_,up ε he,le_rfl⟩),
    minimax_limit lr (fun ε he => ⟨_,q (up ε he),le_rfl⟩)⟩

/-- The finite-budget SDP is the common minimax value for fixed reports,
pathwise changing reports, stochastic biased reports, and private-coin
adaptive span policies, for the whole range δ ≥ 0. -/
theorem full_span_values (T : ℕ) {μ L δ : ℝ} (hm : 0<μ) (hl : μ<L) (hd : 0≤δ) :
    let v := sSup (primalValues T μ L δ)
    sInf (fixedGuarantees T μ L δ) = v ∧ sInf (changingGuarantees T μ L δ) = v ∧
    sInf (conditionalSpanGuarantees T μ L δ) = v ∧ sInf (seededSpanGuarantees T μ L δ) = v := by
  let val := sSup (primalValues T μ L δ)
  have hne := conditional_span_above_nonnegative_error hm hl hd (lt_add_of_pos_right val zero_lt_one)
  have hc := conditional_span_subset_changing μ L δ hne
  have hfixed := changing_subset_fixed T μ L δ hd hc
  have hseed := conditional_subset_seeded T μ L δ hne
  rcases hd.eq_or_lt with he|hd
  · subst δ
    obtain ⟨f,c,n,s⟩ := exact_span_minimax T hm hl
    exact ⟨f.csInf_eq ⟨_,hfixed⟩,c.csInf_eq ⟨_,hc⟩,n.csInf_eq ⟨_,hne⟩,s.csInf_eq ⟨_,hseed⟩⟩
  · obtain ⟨f,c⟩ := deterministic_span_values T hm hl hd
    exact ⟨f,c,(conditional_deterministic_span_minimax T hm hl hd).2,
      (conditional_randomized_span_minimax T hm hl hd).2⟩

end
end FiniteHorizon.Dynamic
