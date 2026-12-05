import FaberBoundaryCoefficient

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Complex
/-- A sequential boundary bound controls the norm throughout the open disk.
No continuous extension to its circle is required. -/
theorem norm_le_one_no_bad {F : ℂ→ℂ} (hd : DifferentiableOn ℂ F (ball 0 1))
    (bad : ∀ b : ℝ, 1<b → ∀ v : ℕ→ℂ, (∀ j,v j ∈ ball (0:ℂ) 1) →
      Tendsto (fun j => ‖v j‖) atTop (𝓝 1) → (∀ j,b≤‖F (v j)‖) → False)
    {w : ℂ} (hw : w∈ball (0:ℂ) 1) : ‖F w‖≤1 := by
  by_contra! hb
  have wn := mem_ball_zero_iff.mp hw
  let c := (1-‖w‖)/2
  have cp : 0<c := by dsimp [c]; linarith
  let r := fun j : ℕ => 1-c*(1/((j:ℝ)+1))
  have ra (j : ℕ) : ‖w‖ < r j ∧ r j<1 := by
    have jd : 0 < (j:ℝ)+1 := by positivity
    have jl : 1/((j:ℝ)+1)≤1 := (div_le_one jd).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) j])
    have a := mul_le_mul_of_nonneg_left jl cp.le
    dsimp [r,c] at *; constructor <;> nlinarith [mul_pos cp (one_div_pos.mpr jd)]
  have limit : Tendsto r atTop (𝓝 1) := by
    simpa [r] using (tendsto_const_nhds (x:=(1:ℝ))).sub
      (tendsto_const_nhds (x:=c) |>.mul tendsto_one_div_add_atTop_nhds_zero_nat)
  have exist (j : ℕ) : ∃ z : ℂ, ‖z‖=r j ∧ ‖F w‖≤‖F z‖ := by
    have rp := (norm_nonneg _).trans_lt (ra j).1
    have C : DiffContOnCl ℂ F (ball 0 (r j)) :=
      ⟨hd.mono (ball_subset_ball (ra j).2.le),hd.continuousOn.mono (by
        rw [closure_ball _ rp.ne']; exact closedBall_subset_ball (ra j).2)⟩
    obtain ⟨z,hz,hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball
      ⟨0,mem_ball_self rp⟩ C
    exact ⟨z,by simpa [frontier_ball _ rp.ne'] using hz,hm (subset_closure (mem_ball_zero_iff.mpr (ra j).1))⟩
  choose v hv he using exist
  exact bad _ hb v (fun j => mem_ball_zero_iff.mpr ((hv j).trans_lt (ra j).2))
    ((funext hv).symm ▸ limit) he

theorem DiskChart.sharp_of_no_bad {K : Set ℂ} {a : ℂ} (A : DiskChart K a) (ha : a∈K)
    (n : ℕ) (bad : ∀ b : ℝ, 1<b → ∀ v : ℕ→ℂ, (∀ j,v j ∈ ball (0:ℂ) 1) →
      Tendsto (fun j => ‖v j‖) atTop (𝓝 1) → (∀ j,b≤‖A.remainder n (v j)‖) → False)
    {z : ℂ} (hz : z∉K) : ‖(A.faberPolynomial n).eval z-(A.reciprocal z)⁻¹^n‖≤‖A.reciprocal z‖ := by
  let F := A.remainder n
  have hd := A.remainder_diff n
  have f0 : F 0=0 := by simp [F,DiskChart.remainder]
  have bound {w : ℂ} (hw : w∈ball (0:ℂ) 1) : ‖F w‖≤1 := norm_le_one_no_bad hd bad hw
  have into : MapsTo F (ball (0:ℂ) 1) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff]
    by_contra! h
    have eq := (bound hw).antisymm h
    have ex := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm (convex_ball 0 1).isPreconnected
      isOpen_ball hd hw (show IsMaxOn (fun s=>‖F s‖) (ball 0 1) w from fun s hs => (bound hs).trans_eq eq.symm)
      (mem_ball_self zero_lt_one)
    change F 0 = F w at ex
    rw [←ex,f0,norm_zero] at eq; norm_num at eq
  have H := Complex.norm_le_norm_of_mapsTo_ball_self hd into f0 (A.reciprocal_mem hz)
  have wn := A.reciprocal_ne_zero ha hz
  have arg : (z-a)⁻¹ ∈ invertedExterior K a := Or.inr (by simpa only [inv_inv,add_sub_cancel] using hz)
  change A.f (z-a)⁻¹ ≠ 0 at wn
  simpa only [F,DiskChart.remainder,DiskChart.reciprocal,if_neg wn,A.inverse.1 arg,inv_inv,
    add_sub_cancel,sub_zero] using H

end QuadraticRate.ExteriorChart
