import VasinLensGeometry
import PlateauSharp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

open Set Metric Filter Real
open scoped Topology
namespace QuadraticRate.Lens
open QuadraticRate.ExteriorChart ICML.PlateauSharp
noncomputable section

private theorem abs_arg_neg {z : ℂ} (hz : z≠0) : |(-z).arg|=π-|z.arg| := by
  apply Real.injOn_cos ⟨abs_nonneg _,Complex.abs_arg_le_pi _⟩
    ⟨sub_nonneg.mpr (Complex.abs_arg_le_pi _),sub_le_self _ (abs_nonneg _)⟩
  rw [Real.cos_abs,Real.cos_pi_sub,Real.cos_abs,Complex.cos_arg (neg_ne_zero.mpr hz),Complex.cos_arg hz]
  simp [neg_div]

private theorem cpow_positive {q : ℂ} {p b : ℝ} (qn : q≠0) (hp : 0<p)
    (ha : |q.arg|<b) (half : p*b=π/2) : 0<(q^(p:ℂ)).re := by
  rw [Complex.cpow_def_of_ne_zero qn,Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  simp only [Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add,Complex.log_im]
  have hh := mul_lt_mul_of_pos_left ha hp
  rw [half] at hh
  have ab := abs_lt.mp (show |q.arg*p|<π/2 by rw [abs_mul,abs_of_pos hp,mul_comm]; exact hh)
  exact Real.cos_pos_of_mem_Ioo ab

private theorem cayley_in_disk (v : ℂ) (hv : 0<v.re) : ‖(1-v)/(1+v)‖<1 := by
  have non : 1+v≠0 := by
    intro e
    have h := congrArg Complex.re e
    simp at h
    linarith
  rw [norm_div,div_lt_one (norm_pos_iff.mpr non)]
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,
    Complex.one_re,Complex.one_im,zero_add,zero_sub]
  nlinarith

/-- Uniform lower bound for the exact exterior conformal factor of the true
disk hull. The ratio inside the power is μ(1−δ)/L; its reciprocal differs
from the manuscript's K by at most a factor two. -/
theorem greenRate_lens_lower {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) (hu : δ<1) :
    let x := (μ*(1-δ)/L)^(exponent δ)
    (1-x)/(1+x) ≤ greenRate hm hg hd := by
  let a := μ*(1-δ)
  let θ := Real.arcsin δ
  let p := exponent δ
  let A := endpointChart hm hg hd
  let q := fun w => 1+((L-a:ℝ):ℂ)*A.g w
  let v := fun w => (q w)^(p:ℂ)
  let f := fun w => (1-v w)/(1+v w)
  have av : 0<a := mul_pos hm (sub_pos.mpr hu)
  have aL : a<L := by dsimp only [a]; nlinarith [mul_pos hm hd]
  have Lp := hm.trans hg
  have bl : 0<π-θ := by dsimp only [θ]; linarith [Real.arcsin_le_pi_div_two δ,Real.pi_pos]
  have pp : 0<p := by dsimp only [p]; rw [exponent_eq_corner]; exact div_pos Real.pi_pos (by linarith)
  have half : p*(π-θ)=π/2 := by
    dsimp only [p,θ]
    rw [exponent_eq_corner]
    field_simp [show π-arcsin δ≠0 from bl.ne']
  have edge : (a:ℂ)∈diskHull μ L δ := by
    apply single_disk_subset μ L δ μ hm hg ⟨le_rfl,hg.le⟩
    change ‖(a:ℂ)-(μ:ℂ)‖≤δ*μ
    rw [←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    dsimp only [a]
    rw [abs_of_nonpos (by nlinarith [mul_pos hm hd] : μ*(1-δ)-μ≤0)]
    linarith
  have reg (w : ℂ) (hw : w∈ball (0:ℂ) 1) : q w≠0 ∧ |(q w).arg|<π-θ := by
    by_cases g0 : A.g w=0
    · simp [q,g0,bl]
    · let z := (L:ℂ)+(A.g w)⁻¹
      have out : z ∉ diskHull μ L δ := (A.bij_g.mapsTo hw).resolve_left g0
      have zL : z≠(L:ℂ) := by simpa [z] using inv_ne_zero g0
      have fac : q w=(z-(a:ℂ))/(z-(L:ℂ)) := by
        dsimp only [q,z]
        push_cast
        field_simp [g0]; ring
      have nz : q w≠0 := by
        rw [fac]
        apply div_ne_zero _ (sub_ne_zero.mpr zL)
        exact sub_ne_zero.mpr (fun eq => out (eq ▸ edge))
      refine ⟨nz,?_⟩
      by_contra! angled
      have qneg : (z-(a:ℂ))/((L:ℂ)-z)= -q w := by rw [fac,←neg_sub z (L:ℂ),div_neg]
      apply out (lens_wedge_mem hm hg hd.le hu z zL ?_)
      rw [show μ*(1-δ)=a from rfl,qneg,abs_arg_neg nz]
      change _ ≤ θ
      linarith
  have vp (w : ℂ) (hw : w∈ball (0:ℂ) 1) : 0<(v w).re :=
    cpow_positive (reg w hw).1 pp (reg w hw).2 half
  have dq : DifferentiableOn ℂ q (ball 0 1) := (differentiableOn_const (c:=(1:ℂ))).add
    ((differentiableOn_const (c:=((L-a:ℝ):ℂ))).mul A.diff_g)
  have dv : DifferentiableOn ℂ v (ball 0 1) := by
    intro w hw
    apply (dq w hw).cpow_const
    refine Complex.mem_slitPlane_iff_arg.mpr ⟨?_,(reg w hw).1⟩
    have th : 0≤θ := Real.arcsin_nonneg.mpr hd.le
    have le := le_abs_self (q w).arg
    linarith [(reg w hw).2]
  have df : DifferentiableOn ℂ f (ball 0 1) :=
    ((differentiableOn_const (c:=(1:ℂ))).sub dv).div ((differentiableOn_const (c:=(1:ℂ))).add dv) (fun w hw e => by
      have he := congrArg Complex.re e
      simp at he
      linarith [vp w hw])
  have f0 : f 0=0 := by simp [f,v,q,A.g_zero]
  let u := A.reciprocal 0
  have outside := zero_outside_diskHull hm hg hu
  have mu := A.reciprocal_mem outside
  have gu : A.g u= (0-(L:ℂ))⁻¹ := A.inverse.1 (Or.inr (by simpa using outside))
  have qu : q u=((a/L:ℝ):ℂ) := by
    dsimp only [q]; rw [gu]
    push_cast
    field_simp [show (L:ℂ)≠0 by exact_mod_cast Lp.ne']; ring
  have x0 : 0≤a/L := div_nonneg av.le Lp.le
  have vu : v u=(((a/L)^p:ℝ):ℂ) := by rw [show v u=(q u)^(p:ℂ) from rfl,qu,←Complex.ofReal_cpow x0]
  have sch := Complex.norm_le_norm_of_mapsTo_ball_self df (fun w hw => mem_ball_zero_iff.mpr (cayley_in_disk _ (vp w hw))) f0
    (mem_ball_zero_iff.mp mu)
  have expr : f u = (((1-(a/L)^p)/(1+(a/L)^p):ℝ):ℂ) := by
    dsimp only [f]; rw [vu]; push_cast; rfl
  rw [expr,Complex.norm_real,Real.norm_eq_abs] at sch
  exact (le_abs_self _).trans sch

end
end QuadraticRate.Lens
