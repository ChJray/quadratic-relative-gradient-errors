import FaberVerifiedRate
import PaperMain

open scoped BigOperators Matrix Topology InnerProductSpace
open Set Filter Metric MeasureTheory QuadraticRate QuadraticRate.ExteriorChart
namespace FiniteHorizon.Dynamic
noncomputable section

/-- The endpoint disk is contained in the hull. In endpoint inversion coordinates,
multiplication by its radius sends the inverse chart into the unit disk. -/
theorem endpoint_disk_lower {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) (hu : δ<1) :
    δ≤greenRate hm hg hd := by
  let A := endpointChart hm hg hd
  let f := fun w => ((δ*L:ℝ):ℂ)*A.g w
  have lp := hm.trans hg
  have rp := mul_pos hd lp
  have inside : MapsTo f (ball 0 1) (ball (0:ℂ) 1) := by
    intro w hw
    apply mem_ball_zero_iff.mpr
    change ‖((δ*L:ℝ):ℂ)*A.g w‖<1
    rw [norm_mul,Complex.norm_of_nonneg rp.le]
    by_cases hn : A.g w=0
    · simp [hn]
    · have out : (L:ℂ)+(A.g w)⁻¹∉diskHull μ L δ := (A.bij_g.mapsTo hw).resolve_left hn
      by_contra! bad
      apply out (single_disk_subset μ L δ L hm hg ⟨hg.le,le_rfl⟩ ?_)
      change ‖(L:ℂ)+(A.g w)⁻¹-L‖≤δ*L
      rw [add_sub_cancel_left,norm_inv,inv_eq_one_div]
      exact (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr bad
  let u := A.reciprocal 0
  have outside := zero_outside_diskHull hm hg hu
  have gu : A.g u=(0-(L:ℂ))⁻¹ := A.inverse.1 (Or.inr (by simpa using outside))
  have sch := Complex.norm_le_norm_of_mapsTo_ball_self
    ((differentiableOn_const (c:=((δ*L:ℝ):ℂ))).mul A.diff_g) inside
    (by simp [f,A.g_zero]) (mem_ball_zero_iff.mp (A.reciprocal_mem outside))
  change ‖((δ*L:ℝ):ℂ)*A.g u‖≤_ at sch
  rw [gu,norm_mul,norm_inv,zero_sub,norm_neg,Complex.norm_of_nonneg rp.le,
    Complex.norm_of_nonneg lp.le,mul_assoc,mul_inv_cancel₀ lp.ne',mul_one] at sch
  exact sch

private theorem disk_floor_strict {T : ℕ} {μ L δ : ℝ} (hm : 0<μ) (gap : μ<L)
    (hd : 0≤δ) (hu : δ<1) : δ^(2*T)∈primalValues T μ L δ := by
  apply primal_downward (primal_attained T hm gap hd hu.le).1
  rcases hd.eq_or_lt with hz|pos
  · subst δ
    by_cases t0 : T=0
    · subst T
      obtain ⟨v,hv,_,_,_,hc,_,_⟩ := ICML.Paper.finite_horizon 0 hm gap (by norm_num : (0:ℝ)≤0) (by norm_num)
      have hl := (ICML.NoiselessRate.noiseless_envelope hm gap 0).1
      rw [hc,pow_zero] at hl
      have h0 := hv.2 (zero_primal_at_zero 0 hm gap)
      have hs := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hl 2
      simpa only [Nat.mul_zero,pow_zero,one_pow,Real.sq_sqrt h0,hv.csSup_eq] using hs
    · rw [zero_pow (by omega : 2*T≠0)]
      exact (primal_attained T hm gap le_rfl (by norm_num)).2 (zero_primal_at_zero T hm gap)
  · exact (pow_le_pow_left₀ hd (endpoint_disk_lower hm gap pos hu) (2*T)).trans
      (normal_lower_greenRate hm gap pos hu T).2.2.2

private theorem localizer_widen {T : ℕ} {μ L δ h R : ℝ} {G K H : MomentMatrix T} (gap : μ<L)
    (hR : L≤R) (hf : (standardPrimal G K H).Feasible μ L δ h) :
    (standardPrimal G K H).Feasible μ R δ h := by
  obtain ⟨Y,A,_,hc,hy⟩ := three_moment_realization G K H μ L gap hf.1 hf.2.1 hf.2.2.1
  have Gpos : G.PosSemidef := hf.2.1.submatrix (fun i => Sum.inl i)
  have Ksym : K.IsHermitian := by ext i j; exact hf.1 j i
  have S : (K-μ • G).PosSemidef := by
    constructor
    · ext i j
      change K j i-μ*G j i=K i j-μ*G i j
      rw [show K j i=K i j from hf.1 j i,show G j i=G i j from congrFun (congrFun Gpos.1 i) j]
    · intro x
      simp only [star_trivial,Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,
        smul_eq_mul,←(hy x x).1,←(hy x x).2.1,real_inner_self_eq_norm_sq]
      exact sub_nonneg.mpr (hc (Y x)).1
  have eqn : (R+μ) • K-H-(μ*R) • G =
      ((L+μ) • K-H-(μ*L) • G)+(R-L) • (K-μ • G) := by
    ext i j
    simp only [Matrix.sub_apply,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
    ring
  exact ⟨hf.1,hf.2.1,eqn ▸ (hf.2.2.1.add (S.smul (sub_nonneg.mpr hR))),hf.2.2.2⟩

private theorem endpoint_psd_limit {ι : Type} [Fintype ι] {g : ℕ → Matrix ι ι ℝ} {G : Matrix ι ι ℝ}
    (ht : Tendsto g atTop (𝓝 G)) (hp : ∀ n,(g n).PosSemidef) : G.PosSemidef := by
  constructor
  · ext i j
    change G j i=G i j
    have ht' (i j : ι) := ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp ht
    apply tendsto_nhds_unique (ht' j i)
    have he : (fun n => g n j i)=(fun n => g n i j) := by
      funext n; exact congrFun (congrFun (hp n).1 i) j
    simpa only [Function.comp_def,he] using ht' i j
  · intro x
    simp only [star_trivial]
    have c : Continuous (fun A : Matrix ι ι ℝ => x ⬝ᵥ (A *ᵥ x)) := by fun_prop
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (c.continuousAt.tendsto.comp ht)
      (fun n => by simpa only [star_trivial] using (hp n).2 x)

/-- The same feasible lower value survives the simultaneous limit of the
spectral interval and the error radius, including δ=1 and T=0. -/
theorem equal_disk_primal (T : ℕ) {μ δ : ℝ} (hm : 0<μ) (hd : 0≤δ) (hu : δ≤1) :
    δ^(2*T)∈primalValues T μ μ δ := by
  let s := fun n : ℕ => 1/((n:ℝ)+1)
  let L := fun n => μ+s n
  let d := fun n => δ*(1-s n)
  let h := fun n => d n^(2*T)
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ts (n : ℕ) : 0<s n := by dsimp only [s]; positivity
  have os (n : ℕ) : s n≤1 := by dsimp only [s]; apply (div_le_one (by positivity)).mpr; linarith
  have d0 (n : ℕ) : 0≤d n := mul_nonneg hd (sub_nonneg.mpr (os n))
  have d1 (n : ℕ) : d n<1 :=
    (mul_le_mul_of_nonneg_right hu (sub_nonneg.mpr (os n))).trans_lt (by simpa using sub_lt_self (1:ℝ) (ts n))
  have dg (n : ℕ) : μ<L n := lt_add_of_pos_right _ (ts n)
  have dl (n : ℕ) : L n≤μ+1 := add_le_add_left (os n) _
  have dt : Tendsto d atTop (𝓝 δ) := by
    simpa only [sub_zero,mul_one] using tendsto_const_nhds (x:=δ) |>.mul (tendsto_const_nhds (x:=1) |>.sub hs)
  have lt : Tendsto L atTop (𝓝 μ) := by simpa only [add_zero] using tendsto_const_nhds (x:=μ) |>.add hs
  choose G K H hf using (fun n => disk_floor_strict (T:=T) hm (dg n) (d0 n) (d1 n))
  have wide := fun n => localizer_widen (dg n) (dl n) (hf n)
  obtain ⟨X,φ,hφ,cl⟩ := feasible_moments_cluster hm.le (show μ<μ+1 by linarith) d h G K H d0
    (fun n => (d1 n).le) wide
  have p := standard_feasible_limit_varying cl (dt.comp hφ.tendsto_atTop)
    ((dt.pow (2*T)).comp hφ.tendsto_atTop) (fun n => wide (φ n))
  let loc := fun z : ℝ×MomentTriple T => (z.1+μ) • z.2.2.1-z.2.2.2-(μ*z.1) • z.2.1
  have c : Continuous loc := by unfold loc; fun_prop
  have hl := endpoint_psd_limit ((c.tendsto (μ,X)).comp ((lt.comp hφ.tendsto_atTop).prodMk_nhds cl))
    (fun n => (hf (φ n)).2.2.1)
  exact ⟨X.1,X.2.1,X.2.2,p.1,p.2.1,hl,p.2.2.2⟩

end
end FiniteHorizon.Dynamic
