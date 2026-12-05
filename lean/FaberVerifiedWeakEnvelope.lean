import FaberEnvelope
import FaberSegment

noncomputable section
namespace QuadraticRate
open Polynomial
theorem similarity_from_segment_weak {μ L δ r : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0≤δ)
    (hr : 0<r) (hr1 : r<1) (F : ℕ→ℝ[X]) (degree : ∀ j, (F j).natDegree≤j)
    (op : ∀ j, ConvexFaberBound (diskHull μ L δ) (F j))
    (low : ∀ j, (r^j)⁻¹-3 ≤ |(F j).eval 0|) :
    Real.sqrt (L/μ) ≤ (1+r)/(1-r) := by
  let a := Real.sqrt μ
  let d := Real.sqrt L
  let q := (d-a)/(d+a)
  have ha : 0<a := Real.sqrt_pos.mpr hm
  have had : a<d := Real.sqrt_lt_sqrt hm.le hL
  have hp : 0<d+a := by linarith
  have hq : 0<q := div_pos (sub_pos.mpr had) hp
  have hq1 : q<1 := (div_lt_one hp).mpr (by linarith)
  have hqr : q≤r := by
    by_contra! h'
    obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (5:ℝ) ((one_lt_div hr).mpr h')
    have h := ICML.GreenTransfer.segment_evaluation hm hL j ((F j).map Complex.ofRealHom)
      (natDegree_map_le.trans (degree j)) (M:=2) <| by
        intro t ht
        rw [eval_map, show (t:ℂ)=Complex.ofRealHom t from rfl, eval₂_at_apply]
        simpa using scalar_faber_bound hm hL hd (op j) ht
    rw [show (0:ℂ)=Complex.ofRealHom 0 from rfl, eval_map,eval₂_at_apply] at h
    change ‖(((F j).eval 0:ℝ):ℂ)‖ ≤ (q^j)⁻¹*2 at h
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    have b := mul_le_mul_of_nonneg_right ((low j).trans h) (pow_pos hq j).le
    have e : ((q^j)⁻¹*2)*q^j=2 := by field_simp
    rw [e,sub_mul,← div_eq_inv_mul,← div_pow] at b
    have qj : q^j≤1 := pow_le_one₀ hq.le hq1.le
    have rr := mul_le_mul_of_nonneg_left qj (by norm_num : (0:ℝ)≤3)
    linarith
  have cmp := (div_le_iff₀ hp).mp hqr
  rw [Real.sqrt_div (hm.le.trans hL.le)]
  apply (div_le_div_iff₀ ha (sub_pos.mpr hr1)).mpr
  change d*(1-r) ≤ (1+r)*a
  linarith only [cmp]


structure WeakFaberInputs (μ L δ r : ℝ) where
  F : ℕ → ℝ[X]
  degree : ∀ j, (F j).natDegree ≤ j
  energy : ∀ j, EnergyFaber (F j) μ L δ
  near_lower : ∀ j, (r^j)⁻¹-3 ≤ |(F j).eval 0|
  similarity : Real.sqrt (L/μ) ≤ (1+r)/(1-r)
  large_scale : 2/3 < r → ∃ s : ℝ, 0<s ∧ s/(μ*(1-δ)) ≤ 325/36 ∧
    ∀ j, |(F j).eval 0| ≤ (r^j)⁻¹+3 ∧ ((r^j)⁻¹)^3-3 ≤ |(F j).eval (-s)|

private theorem weak_inverse {x a : ℝ} (hx : 0<x) (hx1 : x≤5/48) (hb : x⁻¹-3≤a) :
    0<a ∧ a⁻¹≤16/11*x := by
  have bs := mul_le_mul_of_nonneg_right hb hx.le
  rw [sub_mul,inv_mul_cancel₀ hx.ne'] at bs
  have hax : (11/16:ℝ)≤a*x := by linarith
  have apos := pos_of_mul_pos_left ((by norm_num : (0:ℝ)<11/16).trans_le hax) hx.le
  refine ⟨apos,?_⟩
  apply le_of_mul_le_mul_left (a:=a) _ apos
  rw [mul_inv_cancel₀ apos.ne']; linarith only [hax]

private theorem weak_ratio {f u t : ℝ} (ht : 5/2≤t) (hu : |u| ≤t+3) (hf : t^3-3≤ |f|) :
    |u| < |f| ∧ (1+2 / |f|)≤(21/10) * |1-u/f| := by
  have cube := mul_nonneg (show 0≤t-5/2 by linarith) (sq_nonneg (t-5/2))
  have more : 0≤(t-5/2)^2 := sq_nonneg _
  have gap : |u| < |f| := by nlinarith
  have pos := (abs_nonneg u).trans_lt gap
  have den : |f| * |1-u/f| = |f-u| := by rw [← abs_mul]; congr 1; field_simp [abs_pos.mp pos]
  have tri := abs_sub_abs_le_abs_sub f u
  rw [← den] at tri
  refine ⟨gap,?_⟩
  apply le_of_mul_le_mul_right (a:=|f|) _ pos
  rw [add_mul,div_mul_cancel₀ _ pos.ne',one_mul]
  nlinarith only [hf,hu,cube,more,ht,tri]

/-- Uniform envelope obtained using the three-times-modulus exterior remainder. -/
theorem weak_faber_envelope {μ L δ r : ℝ} (hm : 0<μ) (hg : μ<L) (hd : δ<1)
    (hr : 0<r) (hr1 : r<1) (H : WeakFaberInputs μ L δ r) (T : ℕ) :
    FixedPolynomialCap T μ L δ (24*r^T) := by
  by_cases anchor : 1≤24*r^T
  · exact cap_mono (cap_anchor T μ L δ) anchor
  have smallT : r^T < 1/24 := by linarith
  rcases le_or_gt r (2/3) with small | large
  · obtain ⟨nz,inv⟩ := weak_inverse (pow_pos hr T) (by linarith : r^T ≤ 5/48) (H.near_lower T)
    apply cap_mono (small_candidate hm (hm.trans hg).le T (H.F T) (H.degree T) (H.energy T) (abs_pos.mp nz))
    have sim : Real.sqrt (L/μ) ≤ 5 := H.similarity.trans ((div_le_iff₀ (sub_pos.mpr hr1)).mpr (by linarith))
    rw [div_eq_mul_inv]
    have cap := mul_le_mul (show 2*Real.sqrt (L/μ)≤10 by linarith) inv (inv_nonneg.mpr nz.le) (by norm_num)
    nlinarith only [cap,pow_pos hr T]
  · obtain ⟨s,hs,scale,ext⟩ := H.large_scale large
    obtain ⟨k,lo,hi⟩ := faber_cutoff hr hr1
    have kT : k≤T := by
      by_contra! ht
      have hp := pow_le_pow_of_le_one hr.le hr1.le ht.le
      linarith
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le kT
    have prod : r^n ≤ (5/2)*r^(k+n) := by
      have q := mul_le_mul_of_nonneg_right lo (pow_nonneg hr.le n)
      rw [one_mul] at q; simpa only [pow_add,mul_assoc] using q
    obtain ⟨nz,inv⟩ := weak_inverse (pow_pos hr n) (by linarith : r^n ≤ 5/48) (H.near_lower n)
    let f := (H.F (k+1)).eval (-s)
    let u := (H.F (k+1)).eval 0
    obtain ⟨gap,rat⟩ := weak_ratio hi (ext (k+1)).1 (ext (k+1)).2
    change |u| < |f| at gap
    change 1+2 / |f| ≤(21/10) * |1-u/f| at rat
    have base := large_candidate hm hd hs (k+1) n (H.F (k+1)) (H.F n) (H.degree _) (H.degree _)
      (H.energy _) (H.energy _) gap (abs_pos.mp nz)
    apply cap_mono base
    have f0 := abs_pos.mp ((abs_nonneg u).trans_lt gap)
    have den : 1-u/f ≠0 := fun eq =>
      gap.ne (congrArg abs ((div_eq_one_iff_eq f0).mp (show u/f=1 by linarith)))
    have normScale := faber_scale hs (mul_pos hm (sub_pos.mpr hd)) scale
    have rt : Real.sqrt 325≤93/5 := by
      nlinarith only [Real.sq_sqrt (show (0:ℝ)≤325 by norm_num),sq_nonneg (Real.sqrt 325-93/5)]
    have sc : 2*Real.sqrt (s/(4*(μ*(1-δ))))≤31/10 := by linarith
    have ratio := (div_le_iff₀ (abs_pos.mpr den)).mpr rat
    change Real.sqrt (s/(4*μ*(1-δ))) * (2*(1+2 / |f|)) /
      (|1-u/f| * |(H.F n).eval 0|) ≤ _
    calc
      _ = 2*Real.sqrt (s/(4*(μ*(1-δ))))*((1+2 / |f|) / |1-u/f|) * |(H.F n).eval 0|⁻¹ := by
        rw [mul_assoc 4 μ (1-δ)]; ring
      _ ≤ (31/10)*(21/10)*(16/11*r^n) := by
        apply mul_le_mul _ inv (inv_nonneg.mpr nz.le) (by norm_num)
        exact mul_le_mul sc ratio (div_nonneg (by positivity) (abs_nonneg _)) (by norm_num)
      _ ≤ 24*r^(k+n) := by nlinarith only [prod,pow_pos hr (k+n)]

#print axioms weak_faber_envelope
end QuadraticRate
