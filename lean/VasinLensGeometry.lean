import FaberVerifiedRate

/-! An inscribed Vasin-type lens with right endpoint L and left endpoint
μ(1−δ). Stopping at the center of the right endpoint disk simplifies the
uniform cap calculation and loses at most a factor two in the aspect ratio. -/
open scoped ComplexConjugate
open Real Set Metric
namespace QuadraticRate.Lens
noncomputable section

private theorem in_disk {z : ℂ} {δ t : ℝ} (dp : 0≤δ*t)
    (h : (z.re-t)^2+z.im^2≤(δ*t)^2) : z∈errorDisk δ t := by
  change ‖z-(t:ℂ)‖≤δ*t
  apply (sq_le_sq₀ (norm_nonneg _) dp).mp
  rw [Complex.sq_norm]
  simpa only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.ofReal_im,
    Complex.ofReal_re,sub_zero,←sq] using h

theorem lens_coordinates_mem {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ) (hu : δ<1)
    (z : ℂ) (hleft : μ*(1-δ)≤z.re) (hright : z.re≤L)
    (circle : z.im^2≤(z.re-μ*(1-δ))*(L-z.re))
    (cone : (1-δ^2)*z.im^2≤δ^2*(z.re-μ*(1-δ))^2) : z∈diskHull μ L δ := by
  let x := z.re
  let y := z.im
  let a := μ*(1-δ)
  let D := 1-δ^2
  have Dpos : 0<D := by dsimp [D]; nlinarith [mul_pos (sub_pos.mpr hu) (show 0<1+δ by linarith)]
  have apos : 0<a := mul_pos hm (sub_pos.mpr hu)
  by_cases lo : x≤μ*D
  · apply single_disk_subset μ L δ μ hm hg ⟨le_rfl,hg.le⟩
    apply in_disk (mul_nonneg hd hm.le)
    have t0 : 0≤x-a := sub_nonneg.mpr hleft
    have leftCap : x-a≤2*δ*μ*D := by
      have rem : 0≤δ*μ*(1-δ)*(1+2*δ) := mul_nonneg (mul_nonneg (mul_nonneg hd hm.le) (sub_nonneg.mpr hu.le)) (by linarith)
      dsimp only [a,D] at lo ⊢
      nlinarith only [lo,rem]
    have hh := mul_nonneg t0 (sub_nonneg.mpr leftCap)
    have c : D*y^2≤δ^2*(x-a)^2 := cone
    apply (le_of_mul_le_mul_left (a:=D) _ Dpos)
    change D*((x-μ)^2+y^2)≤D*(δ*μ)^2
    dsimp only [a,D] at c hh ⊢
    nlinarith only [c,hh]
  · by_cases hi : L*D≤x
    · apply single_disk_subset μ L δ L hm hg ⟨hg.le,le_rfl⟩
      apply in_disk (mul_nonneg hd (hm.trans hg).le)
      have right : 0≤L-x := sub_nonneg.mpr hright
      have q := mul_nonneg apos.le right
      have q' := mul_nonneg (hm.trans hg).le (sub_nonneg.mpr hi)
      change y^2≤(x-a)*(L-x) at circle
      change (x-L)^2+y^2≤_
      dsimp only [D] at q'
      nlinarith only [circle,q,q']
    · let t := x/D
      have ht : t∈Icc μ L := ⟨(le_div_iff₀ Dpos).mpr (le_of_lt (lt_of_not_ge lo)),
        (div_le_iff₀ Dpos).mpr (le_of_lt (lt_of_not_ge hi))⟩
      apply single_disk_subset μ L δ t hm hg ht
      apply in_disk (mul_nonneg hd (hm.le.trans ht.1))
      have eqn : t*D=x := div_mul_cancel₀ _ Dpos.ne'
      have ld : (x-a)^2≤x^2 := by
        exact pow_le_pow_left₀ (sub_nonneg.mpr hleft) (sub_le_self x apos.le) 2
      have c : D*y^2≤δ^2*(x-a)^2 := cone
      have c' := c.trans (mul_le_mul_of_nonneg_left ld (sq_nonneg δ))
      rw [← eqn] at c'
      change (x-t)^2+y^2≤(δ*t)^2
      rw [←eqn]
      apply (le_of_mul_le_mul_left (a:=D) _ Dpos)
      dsimp only [D] at c' ⊢
      nlinarith only [c']

/-- If the Möbius coordinate lies in the wedge of half-angle arcsin δ,
the point itself lies in the required disk hull. -/
theorem lens_wedge_mem {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ) (hu : δ<1)
    (z : ℂ) (hz : z≠(L:ℂ)) (angle : |((z-(μ*(1-δ):ℝ))/((L:ℂ)-z)).arg|≤arcsin δ) :
    z∈diskHull μ L δ := by
  let a := μ*(1-δ)
  let θ := arcsin δ
  let ω := (z-(a:ℂ))/((L:ℂ)-z)
  let x := z.re
  let y := z.im
  let d := Complex.normSq ((L:ℂ)-z)
  have dp : 0<d := Complex.normSq_pos.mpr (sub_ne_zero.mpr (Ne.symm hz))
  have aL : a<L := by dsimp [a]; nlinarith [mul_nonneg hm.le hd]
  have cpos : 0<cos θ := Real.cos_pos_of_mem_Ioo
    ⟨by linarith [show 0≤θ from arcsin_nonneg.mpr hd,Real.pi_pos],
      Real.arcsin_lt_pi_div_two.mpr hu⟩
  have sv : Real.sin θ=δ := Real.sin_arcsin (by linarith) hu.le
  have aPos : 0≤θ := arcsin_nonneg.mpr hd
  have cones : 0≤ω.re ∧ cos θ*|ω.im|≤δ*ω.re := by
    have cosle : cos θ ≤ cos ω.arg := by
      rw [←Real.cos_abs ω.arg]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.arcsin_le_pi_div_two δ,Real.pi_pos] : θ≤π) angle
    have sl : |sin ω.arg|≤sin θ := by
      have se : |sin ω.arg|=sin |ω.arg| := by
        rcases le_or_gt 0 ω.arg with q|q
        · rw [abs_of_nonneg q,abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi q (Complex.arg_le_pi _))]
        · have non := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr q.le)
            (by linarith [Complex.neg_pi_lt_arg ω])
          rw [abs_of_neg q,Real.sin_neg,abs_of_nonpos (by linarith [Real.sin_neg ω.arg])]
      rw [se]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg ω.arg,Real.pi_pos])
        (Real.arcsin_le_pi_div_two _) angle
    have lhs := mul_le_mul_of_nonneg_left sl (norm_nonneg ω)
    have rhs := mul_le_mul_of_nonneg_left cosle (norm_nonneg ω)
    rw [Complex.norm_mul_cos_arg] at rhs
    have ab : |ω.im|=‖ω‖*|sin ω.arg| := by
      rw [←Complex.norm_mul_sin_arg ω,abs_mul,abs_of_nonneg (norm_nonneg _)]
    rw [←ab] at lhs
    refine ⟨(mul_nonneg (norm_nonneg _) cpos.le).trans rhs,?_⟩
    rw [sv] at lhs
    nlinarith only [mul_le_mul_of_nonneg_left lhs cpos.le,mul_le_mul_of_nonneg_left rhs hd]
  have re : ω.re*d=(x-a)*(L-x)-y^2 := by
    simp only [ω,d,Complex.div_re,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      zero_sub,sub_zero,x,y]
    field_simp [show Complex.normSq ((L:ℂ)-z)≠0 from dp.ne']; ring
  have im : ω.im*d=(L-a)*y := by
    simp only [ω,d,Complex.div_im,Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,
      zero_sub,sub_zero,y]
    field_simp [show Complex.normSq ((L:ℂ)-z)≠0 from dp.ne']; ring
  have qr := mul_nonneg cones.1 dp.le
  change 0≤ω.re*d at qr
  rw [re] at qr
  have prod : 0≤(x-a)*(L-x) := by nlinarith [sq_nonneg y]
  have left : a≤x := by
    by_contra! nx
    exact (not_lt_of_ge prod) (mul_neg_of_neg_of_pos (sub_neg.mpr nx) (sub_pos.mpr (nx.trans aL)))
  have right : x≤L := by
    by_contra! nx
    exact (not_lt_of_ge prod) (mul_neg_of_pos_of_neg (sub_pos.mpr (aL.trans nx)) (sub_neg.mpr nx))
  apply lens_coordinates_mem hm hg hd hu z left right (by linarith) 
  have h := mul_le_mul_of_nonneg_right cones.2 dp.le
  rw [mul_assoc,mul_assoc, re,←abs_of_nonneg dp.le,←abs_mul,im,abs_mul,abs_of_pos (sub_pos.mpr aL)] at h
  have q := mul_nonneg (sub_nonneg.mpr left) (sub_nonneg.mpr left)
  have reduce : cos θ*|y| ≤ δ*(x-a) := by
    apply le_of_mul_le_mul_right (a:=L-a) _ (sub_pos.mpr aL)
    nlinarith only [h,mul_nonneg hd q,mul_nonneg hd (sq_nonneg y)]
  have pow := pow_le_pow_left₀ (mul_nonneg cpos.le (abs_nonneg _)) reduce 2
  have ident := Real.sin_sq_add_cos_sq θ
  rw [sv] at ident
  rw [mul_pow,mul_pow,sq_abs,show (cos θ)^2=1-δ^2 by linarith] at pow
  exact pow

end
end QuadraticRate.Lens
