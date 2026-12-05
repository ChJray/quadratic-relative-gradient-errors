import PlateauBarrier

noncomputable section
namespace ICML.PlateauFrontier
open Metric Set Polynomial ICML.PlateauPower ICML.PlateauBarrier

def centerParam (m l : ℝ) (hl : l ∈ Set.Icc m 1) : Param m :=
  (⟨l,hl⟩,⟨0, by simp⟩)

theorem radius_pos {m s δ : ℝ} (hm : 0 < m) (hd : 0 < δ) (hs : 0 ≤ s) (a : Param m) :
    0 < curvature a*beta δ s a :=
  mul_pos (hm.trans_le a.1.property.1) (mul_pos hd (by linarith [weight_le_one hm hs a]))

theorem disk_subset {m s δ : ℝ} (hm : 0 < m) (hd : 0 < δ) (hs : 0 ≤ s) (a : Param m) :
    closedBall (curvature a:ℂ) (curvature a*beta δ s a) ⊆ Set.range (node (m:=m) δ s) := by
  intro z hz
  let rad := curvature a*beta δ s a
  have hp : 0 < rad := radius_pos hm hd hs a
  have hc : (rad:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let u := (z-(curvature a:ℂ))/(rad:ℂ)
  have hu : ‖u‖ ≤ 1 := by
    rw [show ‖u‖ = ‖z-(curvature a:ℂ)‖/rad by rw [← Complex.norm_of_nonneg hp.le, ← norm_div]]
    exact (div_le_one hp).mpr (by simpa only [mem_closedBall, dist_eq_norm] using hz)
  refine ⟨(a.1, ⟨u, by simpa only [mem_closedBall, dist_zero_right] using hu⟩), ?_⟩
  change (curvature a:ℂ)+(rad:ℂ)*((z-(curvature a:ℂ))/(rad:ℂ)) = z
  field_simp [hc]
  ring

theorem closure_avoids_open_disk {m s δ r : ℝ} (hm : 0 < m) (hd : 0 < δ)
    (hs : 0 ≤ s) (a : Param m) {z : ℂ} (hz : z ∈ closure (exterior δ s m r)) :
    curvature a*beta δ s a ≤ ‖z-(curvature a:ℂ)‖ := by
  have dis : exterior δ s m r ⊆ (ball (curvature a:ℂ) (curvature a*beta δ s a))ᶜ := by
    intro x hx hj
    exact hx.2 (disk_subset hm hd hs a (ball_subset_closedBall hj))
  have hh := closure_minimal dis isOpen_ball.isClosed_compl hz
  simpa only [Set.mem_compl_iff, Metric.mem_ball, not_lt, dist_eq_norm] using hh

theorem anchor_clearance {m s δ r : ℝ} (hm : 0 < m) (hm1 : m ≤ 1)
    (hd : 0 < δ) (hs : 0 ≤ s) {z : ℂ} (hz : z ∈ closure (exterior δ s m r)) :
    m*δ/2 ≤ ‖(m:ℂ)-z‖ := by
  let a := centerParam m m ⟨le_rfl,hm1⟩
  have hh := closure_avoids_open_disk hm hd hs a hz
  have hc : curvature a = m := rfl
  simp only [beta, weight, hc, div_self hm.ne', Real.one_rpow] at hh
  rw [norm_sub_rev]
  linarith

theorem within_radius {m s δ r : ℝ} {z : ℂ} (hz : z ∈ closure (exterior δ s m r)) :
    ‖z-(m:ℂ)‖ ≤ r := by
  have h : exterior δ s m r ⊆ closedBall (m:ℂ) r := Set.diff_subset.trans ball_subset_closedBall
  exact (show z ∈ closedBall (m:ℂ) r from closure_minimal h isClosed_closedBall hz)

theorem exterior_slit {m s δ r : ℝ} (hm : 0 < m) (hd : 0 < δ) (hs : 0 ≤ s)
    (hR : m+r ≤ 1) {z : ℂ} (hz : z ∈ closure (exterior δ s m r)) :
    (m:ℂ)-z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff, Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im]
  by_contra! hh
  have im : z.im = 0 := by linarith [hh.2]
  have hx : z.re ∈ Set.Icc m 1 := by
    refine ⟨by linarith [hh.1], ?_⟩
    have h := Complex.re_le_norm (z-(m:ℂ))
    rw [Complex.sub_re, Complex.ofReal_re] at h
    linarith [within_radius hz]
  let a := centerParam m z.re hx
  have thick := closure_avoids_open_disk hm hd hs a hz
  have eq : (curvature a:ℂ) = z := by apply Complex.ext <;> simp [curvature, centerParam, a, im]
  rw [eq, sub_self, norm_zero] at thick
  exact (radius_pos hm hd hs a).not_ge thick

theorem inner_scale {m s δ r : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hd : 0 < δ) (hd1 : δ < 1)
    (hs : 0 ≤ s) (a : Param m) (hz : node δ s a ∈ closure (exterior δ s m r)) :
    curvature a ≤ ((1+2/δ)/(1-δ))*‖(m:ℂ)-node δ s a‖ := by
  let z := node δ s a
  have hl : 0 < curvature a := hm.trans_le a.1.property.1
  have hb : beta δ s a ≤ δ := by
    unfold beta; nlinarith only [mul_nonneg hd.le (weight_pos (s:=s) hm a).le]
  have hbound : (1-δ)*curvature a ≤ ‖z‖ := by
    have h := norm_sub_norm_le (curvature a:ℂ) z
    rw [Complex.norm_of_nonneg hl.le, norm_sub_rev] at h
    nlinarith only [h, node_disk hm hd hs a, mul_le_mul_of_nonneg_left hb hl.le]
  have hc := anchor_clearance hm hm1 hd hs hz
  have mscale : m ≤ (2/δ)*‖(m:ℂ)-z‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd]
    linarith
  have zh : ‖z‖ ≤ m + ‖(m:ℂ)-z‖ := by
    have h := norm_sub_le z (m:ℂ)
    calc
      _ = ‖(m:ℂ) - ((m:ℂ)-z)‖ := by rw [sub_sub_cancel]
      _ ≤ _ := by simpa only [Complex.norm_of_nonneg hm.le] using norm_sub_le (m:ℂ) ((m:ℂ)-z)
  change curvature a ≤ ((1+2/δ)/(1-δ))*‖(m:ℂ)-z‖
  rw [div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hd1)]
  linarith

theorem dilation_one {m s δ : ℝ} (hm : 0 < m) (hd : 0 < δ) (hs : 0 ≤ s) (a : Param m) :
    max 1 (‖node δ s a-(curvature a:ℂ)‖/(curvature a*beta δ s a)) = 1 :=
  max_eq_left ((div_le_one (radius_pos hm hd hs a)).mpr (node_disk hm hd hs a))

theorem outer_or_covered {m s δ r : ℝ} (hm : 0 < m) {z : ℂ}
    (hz : z ∈ frontier (exterior δ s m r)) :
    ‖z-(m:ℂ)‖ = r ∨ z ∈ Set.range (node (m:=m) δ s) := by
  by_cases hk : z ∈ Set.range (node (m:=m) δ s)
  · exact Or.inr hk
  left
  have isOpenExt : IsOpen (exterior δ s m r) :=
    isOpen_ball.sdiff ((isCompact_range (node_continuous hm)).isClosed)
  have notIn : z ∉ exterior δ s m r := by
    have h := hz.2
    rwa [isOpenExt.interior_eq] at h
  apply le_antisymm (within_radius (frontier_subset_closure hz))
  by_contra! h
  exact notIn ⟨by simpa only [mem_ball, dist_eq_norm] using h, hk⟩

end ICML.PlateauFrontier
