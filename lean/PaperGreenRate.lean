import GreenSegmentChart
import FaberExactFourteen

noncomputable section
namespace ICML.Paper
open Set Metric Filter Topology Complex Function QuadraticRate QuadraticRate.ExteriorChart

/-- Physical Green radius, including the segment at zero noise. -/
def paperRate {μ L : ℝ} (hm : 0<μ) (hg : μ<L) (δ : ℝ) :=
  if hd : 0<δ then greenRate hm hg hd else (Real.sqrt L-Real.sqrt μ)/(Real.sqrt L+Real.sqrt μ)

private theorem normalized_chart {K : Set ℂ} {a : ℂ} (C : DiskChart K a) (hk : IsCompact K)
    (ha : a∈K) :
    let U := {w : ℂ | 1<‖w‖}
    ∃ (G Φ : ℂ→ℂ) (s : ℝ), BijOn G U Kᶜ ∧ BijOn Φ Kᶜ U ∧ InvOn Φ G U Kᶜ ∧
      DifferentiableOn ℂ G U ∧ DifferentiableOn ℂ Φ Kᶜ ∧
      Tendsto (fun w => G w/w) (Bornology.cobounded ℂ) (𝓝 (s:ℂ)) ∧
      0<s ∧ ‖Φ 0‖⁻¹=‖C.reciprocal 0‖ := by
  intro U
  let d := deriv C.g 0
  have dn : d≠0 := C.regular_g _ (mem_ball_self zero_lt_one)
  let v := d/(‖d‖:ℂ)
  have hn := norm_pos_iff.mpr dn
  have vn : ‖v‖=1 := by rw [show ‖v‖=_ from norm_div ..,Complex.norm_of_nonneg hn.le,div_self hn.ne']
  have vv : v≠0 := norm_pos_iff.mp (vn.symm ▸ zero_lt_one)
  let A := C.rotate hk v vn
  have dC : HasDerivAt C.g d 0 := (C.diff_g.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))).hasDerivAt
  have dA : HasDerivAt A.g (‖d‖:ℂ) 0 := by
    have dd : HasDerivAt (fun w : ℂ => v⁻¹*w) v⁻¹ 0 := by simpa using (hasDerivAt_id (0:ℂ)).const_mul v⁻¹
    have comp := HasDerivAt.comp (0:ℂ) (show HasDerivAt C.g d (v⁻¹*0) by simpa only [mul_zero] using dC) dd
    have val : d*v⁻¹=(‖d‖:ℂ) := by dsimp [v]; rw [inv_div]; field_simp
    exact val ▸ comp
  let G := fun w : ℂ => A.physical w⁻¹
  let Φ := fun z : ℂ => (A.reciprocal z)⁻¹
  have ip {w : ℂ} (hw : w∈U) : w⁻¹∈ball (0:ℂ) 1 :=
    mem_ball_zero_iff.mpr (by rw [norm_inv]; exact (inv_lt_one₀ (zero_lt_one.trans hw)).mpr hw)
  have wn {w : ℂ} (hw : w∈U) : w≠0 := norm_pos_iff.mp (zero_lt_one.trans hw)
  have gm : MapsTo G U Kᶜ := fun _ hw => A.physical_out (ip hw) (inv_ne_zero (wn hw))
  have fm : MapsTo Φ Kᶜ U := by
    intro z hz
    change 1<‖(A.reciprocal z)⁻¹‖
    rw [norm_inv]
    exact (one_lt_inv₀ (norm_pos_iff.mpr (A.reciprocal_ne_zero ha hz))).mpr (mem_ball_zero_iff.mp (A.reciprocal_mem hz))
  have mem {z : ℂ} (hz : z∉K) : (z-a)⁻¹ ∈ invertedExterior K a := Or.inr (by simpa using hz)
  have inv : InvOn Φ G U Kᶜ := by
    constructor
    · intro w hw
      change (A.reciprocal (A.physical w⁻¹))⁻¹=w
      rw [A.reciprocal_physical (ip hw),inv_inv]
    · intro z hz
      simp only [G,Φ,inv_inv,DiskChart.physical,DiskChart.reciprocal,A.inverse.1 (mem hz),add_sub_cancel]
  have dg : DifferentiableOn ℂ G U := by
    intro w hw
    have h := (A.diff_g.differentiableAt (isOpen_ball.mem_nhds (ip hw))).comp w (differentiableAt_inv (wn hw))
    exact ((h.inv (A.g_ne (ip hw) (inv_ne_zero (wn hw)))).const_add a).differentiableWithinAt
  have df : DifferentiableOn ℂ Φ Kᶜ := by
    intro z hz
    have za : z-a≠0 := fun e => hz ((sub_eq_zero.mp e) ▸ ha)
    have h := (A.diff_f.differentiableAt ((isOpen_invertedExterior hk a).mem_nhds (mem hz))).comp z
      ((differentiableAt_id.sub_const a).inv za)
    exact (h.inv (A.reciprocal_ne_zero ha hz)).differentiableWithinAt
  have slope := dA.tendsto_slope_zero.comp (tendsto_inv₀_cobounded' (α:=ℂ))
  have limit : Tendsto (fun w : ℂ => w*A.g w⁻¹) (Bornology.cobounded ℂ) (𝓝 (‖d‖:ℂ)) := by
    simpa only [Function.comp_def,smul_eq_mul,zero_add,A.g_zero,sub_zero,inv_inv] using slope
  have inf := ((tendsto_inv₀_cobounded (α:=ℂ)).const_mul a).add
    (limit.inv₀ (Complex.ofReal_ne_zero.mpr hn.ne'))
  refine ⟨G,Φ,‖d‖⁻¹,inv.bijOn gm fm,inv.symm.bijOn fm gm,inv,dg,df,?_,inv_pos.mpr hn,?_⟩
  · simpa only [mul_zero,zero_add,Complex.ofReal_inv,mul_inv_rev,div_eq_mul_inv,
      G,DiskChart.physical,add_mul] using inf
  · change ‖(A.reciprocal 0)⁻¹‖⁻¹=_
    rw [norm_inv,inv_inv,C.rotate_reciprocal hk v vn,norm_mul,vn,one_mul]

/-- Both the segment and positive-noise conventions are the reciprocal
modulus at zero of an exterior biholomorphism normalized at infinity. -/
theorem paper_rate_is_exterior {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ) (_hu : δ<1) :
    let K := diskHull μ L δ
    let U := {w : ℂ | 1<‖w‖}
    ∃ (G Φ : ℂ→ℂ) (s : ℝ), BijOn G U Kᶜ ∧ BijOn Φ Kᶜ U ∧ InvOn Φ G U Kᶜ ∧
      DifferentiableOn ℂ G U ∧ DifferentiableOn ℂ Φ Kᶜ ∧
      Tendsto (fun w => G w/w) (Bornology.cobounded ℂ) (𝓝 (s:ℂ)) ∧
      0<s ∧ ‖Φ 0‖⁻¹=paperRate hm hg δ := by
  rcases hd.eq_or_lt with rfl|pos
  · obtain ⟨Φ,b,c,i,d,e,n,s,z⟩ := segment_exterior_chart hm hg
    exact ⟨joukowski μ L,Φ,_,b,c,i,d,e,n,s,by simpa [paperRate] using z⟩
  · simpa only [paperRate,dif_pos pos,greenRate] using normalized_chart (endpointChart hm hg pos)
      (diskHull_compact hm hg) (interior_subset (diskHull_interior (hm.trans hg) pos))

#print axioms paper_rate_is_exterior
end ICML.Paper
