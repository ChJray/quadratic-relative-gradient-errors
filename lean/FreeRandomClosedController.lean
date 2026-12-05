import FreeRandomUniformController
import FreeRandomEqualMain

open scoped Topology InnerProductSpace
open MeasureTheory Filter
noncomputable section
namespace FiniteHorizon.Dynamic
open private FiniteHorizon.Dynamic.localizer_widen FiniteHorizon.Dynamic.endpoint_psd_limit from FreeRandomEqualLimit

/-- Compactness of finite moment matrices gives an extended curvature interval
with a strict objective margin whenever the one-point interval has one. -/
theorem expand_equal_curvature_below_target {T : ℕ} {μ δ η : ℝ} (hm : 0<μ) (hd : 0≤δ)
    (hu : δ≤1) (hi : sSup (primalValues T μ μ δ)<η) :
    ∃ L : ℝ, μ<L ∧ sSup (primalValues T μ L δ)<η := by
  by_contra! bad
  let s := fun n : ℕ => 1/((n:ℝ)+1)
  let L := fun n => μ+s n
  have hs : Tendsto s atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have ts (n : ℕ) : 0<s n := by dsimp only [s]; positivity
  have os (n : ℕ) : s n≤1 := by dsimp only [s]; apply (div_le_one (by positivity)).mpr; linarith
  have dg (n : ℕ) : μ<L n := lt_add_of_pos_right _ (ts n)
  have dl (n : ℕ) : L n≤μ+1 := add_le_add_left (os n) _
  have lt : Tendsto L atTop (𝓝 μ) := by
    simpa only [add_zero] using tendsto_const_nhds (x:=μ) |>.add hs
  choose G K H hf using fun n => primal_downward (primal_attained T hm (dg n) hd hu).1 (bad _ (dg n))
  have wide := fun n => FiniteHorizon.Dynamic.localizer_widen (dg n) (dl n) (hf n)
  obtain ⟨X,φ,hφ,cl⟩ := feasible_moments_cluster hm.le (show μ<μ+1 by linarith)
    (fun _ => δ) (fun _ => η) G K H (fun _ => hd) (fun _ => hu) wide
  have p := standard_feasible_limit_varying cl tendsto_const_nhds tendsto_const_nhds (fun n => wide (φ n))
  let loc := fun z : ℝ×MomentTriple T => (z.1+μ) • z.2.2.1-z.2.2.2-(μ*z.1) • z.2.1
  have c : Continuous loc := by unfold loc; fun_prop
  have psd := FiniteHorizon.Dynamic.endpoint_psd_limit ((c.tendsto (μ,X)).comp ((lt.comp hφ.tendsto_atTop).prodMk_nhds cl))
    (fun n => (hf (φ n)).2.2.1)
  have mem : η∈primalValues T μ μ δ := ⟨X.1,X.2.1,X.2.2,p.1,p.2.1,psd,p.2.2.2⟩
  exact hi.not_ge (le_csSup (primalValues_bounded ..) mem)

/-- Every strict relaxation of the attained SDP is physically achievable by a
single set of predetermined coefficients throughout the closed parameter range. -/
theorem uniform_controller_above_primal_closed {μ L δ η : ℝ} (T : ℕ)
    (hm : 0<μ) (hg : μ≤L) (hd : 0≤δ) (hu : δ≤1) (hi : sSup (primalValues T μ L δ)<η) :
    UniformPhysicalController T μ L δ η := by
  rcases hg.eq_or_lt with rfl|strict
  · obtain ⟨L,gap,bound⟩ := expand_equal_curvature_below_target hm hd hu hi
    obtain ⟨c,q,hn,f⟩ := uniform_controller_above_primal T hm gap hd bound
    refine ⟨c,q,hn,?_⟩
    intro V _ _ _ A hs hc
    exact f V A hs (fun x => ⟨(hc x).1,(hc x).2.trans (mul_le_mul_of_nonneg_right gap.le (sq_nonneg _))⟩)
  · exact uniform_controller_above_primal T hm strict hd hi

end FiniteHorizon.Dynamic
