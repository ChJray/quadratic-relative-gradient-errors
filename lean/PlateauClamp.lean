import PlateauWedge
namespace ICML.PlateauWedge
open Metric Set ICML.PlateauPower ICML.PlateauFrontier
noncomputable section

theorem clamp_angle {θ t : ℝ} (ht : 0≤t) (htθ : t≤θ) (φ : ℝ) :
    ∃ φ' : ℝ, |φ'|≤θ-t ∧ |φ-φ'|≤max (|φ|-θ) 0+t := by
  have hb : 0≤θ-t := sub_nonneg.mpr htθ
  by_cases hl : φ < -(θ-t)
  · refine ⟨-(θ-t),by rw [abs_neg,abs_of_nonneg hb],?_⟩
    rw [abs_of_neg (show φ<0 by linarith),abs_of_neg (show φ- -(θ-t)<0 by linarith)]
    linarith only [le_max_left (-φ-θ) 0]
  by_cases hr : θ-t < φ
  · refine ⟨θ-t, by rw [abs_of_nonneg hb],?_⟩
    rw [abs_of_pos (show 0<φ by linarith),abs_of_pos (sub_pos.mpr hr)]
    linarith only [le_max_left (φ-θ) 0]
  · exact ⟨φ, abs_le.mpr ⟨le_of_not_gt hl, le_of_not_gt hr⟩, by
      rw [sub_self,abs_zero]; linarith [le_max_right (|φ|-θ) 0]⟩

private theorem point_in_same_disk {m s δ : ℝ} (hm : 0<m) (hd : 0<δ)
    (hs : 0≤s) (a : Param m) {z : ℂ} (hz : ‖z-(curvature a:ℂ)‖≤curvature a*beta δ s a) :
    ∃ b : Param m, curvature b=curvature a ∧ node δ s b=z := by
  let R := curvature a*beta δ s a
  have hR : 0<R := radius_pos hm hd hs a
  let d := (z-(curvature a:ℂ))/(R:ℂ)
  have e : ‖d‖ ≤ 1 := by
    change ‖(z-(curvature a:ℂ))/(R:ℂ)‖≤1
    rw [norm_div, Complex.norm_of_nonneg hR.le]
    exact (div_le_one hR).2 hz
  refine ⟨(a.1,⟨d,by simpa only [mem_closedBall,dist_zero_right] using e⟩),rfl,?_⟩
  change (curvature a:ℂ)+(R:ℂ)*((z-(curvature a:ℂ))/(R:ℂ))=z
  have hne : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
  field_simp [hne]; ring

/-- On the outer circle we can move to an actual node of comparable curvature;
the movement costs at most twice the angular displacement times the radius. -/
theorem outer_node {m r δ θ s : ℝ} {z : ℂ} (hm : 0<m) (hmr : m≤r) (hr : 0<r)
    (hs : 0≤s) (hd : 0<δ) (cs : 0<Real.cos θ) (th : θ≤Real.pi)
    (sd : Real.sin θ=δ) (hsize : m+r≤Real.cos θ)
    (hsmall : G δ θ*(m/r)^s≤θ) (hcircle : ‖z-(m:ℂ)‖=r) :
    ∃ a : Param m, r≤curvature a ∧ curvature a≤(2/Real.cos θ)*r ∧
      ‖z-node δ s a‖≤2*r*(max (|(z-(m:ℂ)).arg|-θ) 0 + G δ θ*(m/r)^s) := by
  let φ := (z-(m:ℂ)).arg
  let u := G δ θ*(m/r)^s
  have hu : 0≤u := mul_nonneg (div_nonneg hd.le (by positivity))
    (Real.rpow_nonneg (div_nonneg hm.le hr.le) _)
  obtain ⟨φ',hangle,hmoved⟩ := clamp_angle hu hsmall φ
  obtain ⟨a,hra,har,hdist⟩ := ray_disk hm hr hs hd cs th sd hsize (show |φ'|≤θ by linarith)
  have hc : 0<curvature a := hm.trans_le a.1.property.1
  have hin : ‖ray m r φ'-(curvature a:ℂ)‖≤curvature a*beta δ s a := by
    have hgap : 0≤θ-|φ'|-u := by linarith
    have nn := mul_nonneg (mul_nonneg hc.le cs.le) hgap
    change _ ≤ curvature a*(beta δ s a-Real.cos θ*(θ-|φ'|-u)) at hdist
    nlinarith only [hdist,nn]
  obtain ⟨b,heq,hz⟩ := point_in_same_disk hm hd hs a hin
  have hz' : ray m r φ=z := by
    have e := ray_arg (z:=z) (m:=m) (norm_pos_iff.mp (hcircle ▸ hr))
    simpa only [hcircle,φ] using e
  refine ⟨b,heq.symm ▸ hra,?_,?_⟩
  · rw [heq]
    apply har.trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) cs.le
  · calc
      ‖z-node δ s b‖ = ‖ray m r φ-ray m r φ'‖ := by rw [hz,hz']
      _ ≤ 2*r*|φ-φ'| := ray_chord m hr.le φ φ'
      _ ≤ 2*r*(max (|φ|-θ) 0 + u) := mul_le_mul_of_nonneg_left hmoved (by positivity)
end
end ICML.PlateauWedge
