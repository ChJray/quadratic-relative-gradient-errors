import PlateauGeometry
import PlateauFrontier
namespace ICML.PlateauWedge
open Metric Complex Set Real ICML.PlateauPower ICML.PlateauBarrier ICML.PlateauFrontier ICML.Plateau.Geometry
noncomputable section

def ray (m r φ : ℝ) : ℂ := ⟨m+r*Real.cos φ,r*Real.sin φ⟩
def G (δ θ : ℝ) := δ/(2*Real.cos θ)

theorem ray_arg {m : ℝ} {z : ℂ} (hz : z-(m:ℂ) ≠ 0) :
    ray m ‖z-(m:ℂ)‖ (z-(m:ℂ)).arg = z := by
  apply Complex.ext
  · change m+‖z-(m:ℂ)‖*Real.cos _ = _
    rw [Complex.cos_arg hz]
    simp only [sub_re, ofReal_re]
    field_simp [norm_ne_zero_iff.mpr hz]; ring
  · change ‖z-(m:ℂ)‖*Real.sin _ = _
    rw [Complex.sin_arg]
    simp only [sub_im,ofReal_im,sub_zero]
    field_simp [norm_ne_zero_iff.mpr hz]

private theorem abs_sine (φ : ℝ) (h : |φ| ≤ Real.pi) :
    |Real.sin φ| = Real.sin |φ| := by
  by_cases hp : 0≤φ
  · rw [abs_of_nonneg hp] at *
    rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp h)]
  · rw [abs_of_neg (lt_of_not_ge hp)] at *
    rw [Real.sin_neg, abs_of_nonpos]
    have hh := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -φ) h
    simpa using hh

/-- An angle margin gives an explicit disk, with quantitative slack even when
the point is exactly on the margin. -/
theorem ray_disk {m r s δ θ φ : ℝ} (hm : 0<m) (hr : 0<r)
    (hs : 0≤s) (hd : 0<δ) (cs : 0<Real.cos θ) (th : θ≤Real.pi)
    (sd : Real.sin θ=δ) (hrm : m+r≤Real.cos θ) (hang : |φ|≤θ) :
    ∃ a : Param m, r≤curvature a ∧ curvature a≤(m+r)/Real.cos θ ∧
      ‖ray m r φ-(curvature a:ℂ)‖ ≤ curvature a *
      (beta δ s a - Real.cos θ*(θ-|φ|-G δ θ*(m/r)^s)) := by
  have cc : Real.cos θ ≤ Real.cos φ := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg φ) th hang
    by_cases hφ : 0≤φ
    · simpa [abs_of_nonneg hφ] using h
    · simpa [abs_of_neg (lt_of_not_ge hφ)] using h
  have cir : (Real.cos φ)^2+(Real.sin φ)^2=1 := by linarith [Real.sin_sq_add_cos_sq φ]
  obtain ⟨hml,hrl,hlu,dist⟩ := translated_center (s:=Real.sin φ) hm hr cs cc
    (Real.cos_le_one φ) cir
  let x := m+r*Real.cos φ
  let y := r*Real.sin φ
  let l := (x^2+y^2)/x
  change m≤l at hml
  change r≤l at hrl
  change l≤(m+r)/Real.cos θ at hlu
  change ‖ray m r φ-(l:ℂ)‖≤l*|Real.sin φ| at dist
  let a := centerParam m l ⟨hml, hlu.trans ((div_le_one cs).2 hrm)⟩
  have wsmall : (m/l)^s ≤ (m/r)^s :=
    Real.rpow_le_rpow (div_nonneg hm.le (hm.trans_le hml).le) (div_le_div_of_nonneg_left hm.le hr hrl) hs
  have margin := sine_margin (abs_nonneg φ) hang th
  rw [sd,← abs_sine φ (hang.trans th)] at margin
  have cg : Real.cos θ*G δ θ=δ/2 := by unfold G; field_simp [cs.ne']
  refine ⟨a,hrl,hlu,dist.trans (mul_le_mul_of_nonneg_left ?_ (hm.trans_le hml).le)⟩
  change |Real.sin φ| ≤ δ*(1-(m/l)^s/2)-Real.cos θ*(θ-|φ|-G δ θ*(m/r)^s)
  nlinarith only [margin,mul_le_mul_of_nonneg_left wsmall hd.le,
    congrArg (fun k : ℝ => k*(m/r)^s) cg]

theorem closure_angle {m r₀ s δ θ : ℝ} (hm : 0<m) (hm1 : m≤1) (hs : 0≤s)
    (hd : 0<δ) (cs : 0<Real.cos θ) (th : θ≤Real.pi) (sd : Real.sin θ=δ)
    (hsize : m+r₀≤Real.cos θ) {z : ℂ} (hz : z ∈ closure (exterior δ s m r₀)) :
    θ-|(z-(m:ℂ)).arg| ≤ G δ θ*(m/‖z-(m:ℂ)‖)^s := by
  have hr : 0 < ‖z-(m:ℂ)‖ := by
    have h := anchor_clearance hm hm1 hd hs hz
    rw [norm_sub_rev] at h
    linarith [mul_pos hd hm]
  have gpos : 0<G δ θ := div_pos hd (by positivity)
  have wpos : 0 < (m/‖z-(m:ℂ)‖)^s := Real.rpow_pos_of_pos (div_pos hm hr) _
  by_contra! bad
  have hφ : |(z-(m:ℂ)).arg| ≤ θ := by linarith [mul_pos gpos wpos]
  have hsmall := within_radius hz
  obtain ⟨a,_,_,ha⟩ := ray_disk hm hr hs hd cs th sd (by linarith) hφ
  rw [ray_arg (norm_pos_iff.mp hr)] at ha
  have gap : 0<curvature a*Real.cos θ*(θ-|(z-(m:ℂ)).arg|-G δ θ*(m/‖z-(m:ℂ)‖)^s) := by
    apply mul_pos (mul_pos (hm.trans_le a.1.property.1) cs)
    linarith
  nlinarith only [ha,closure_avoids_open_disk hm hd hs a hz,gap]

private theorem unit_lipschitz {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hb : ∀ x, |deriv f x| ≤ 1) (a b : ℝ) : |f a-f b| ≤ |a-b| := by
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf x) (fun x _ => (show ‖deriv f x‖ ≤ 1 from hb x))
    (Set.mem_univ b) (Set.mem_univ a)
  simpa only [Real.norm_eq_abs,one_mul] using h

theorem ray_chord (m : ℝ) {r : ℝ} (hr : 0≤r) (a b : ℝ) :
    ‖ray m r a-ray m r b‖ ≤ 2*r*|a-b| := by
  have c := unit_lipschitz Real.differentiable_cos (fun x => by simpa [Real.deriv_cos] using Real.abs_sin_le_one x) a b
  have s := unit_lipschitz Real.differentiable_sin (fun x => by simpa [Real.deriv_sin] using Real.abs_cos_le_one x) a b
  have h := Complex.norm_le_abs_re_add_abs_im (ray m r a-ray m r b)
  change _ ≤ |(m+r*Real.cos a)-(m+r*Real.cos b)|+|r*Real.sin a-r*Real.sin b| at h
  rw [show (m+r*Real.cos a)-(m+r*Real.cos b)=r*(Real.cos a-Real.cos b) by ring,← mul_sub,
    abs_mul,abs_mul,abs_of_nonneg hr] at h
  linarith only [h,mul_le_mul_of_nonneg_left c hr,mul_le_mul_of_nonneg_left s hr]

end
end ICML.PlateauWedge
