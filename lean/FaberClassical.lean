import FaberEnvelope
import FaberSegment

namespace QuadraticRate
open Polynomial Set Metric
noncomputable section

/-- Coordinates on the negative real inverse-map ray. For the exterior map Φ
one takes h(t)=a-Φ⁻¹(-1/t) and P(w)=wf'(w)/f(w), f(w)=1/(Φ⁻¹(1/w)-a). -/
structure FaberRay (Φ : ℂ→ℂ) (a r : ℝ) where
  s : ℝ
  shift_pos : 0<s
  far_radius : ‖Φ (-(s:ℂ))‖ = (r⁻¹)^3
  P : ℂ → ℂ
  h : ℝ → ℝ
  d : ℝ → ℝ
  holomorphic : DifferentiableOn ℂ P (ball 0 1)
  positive_real : ∀ z∈ball (0:ℂ) 1, 0<(P z).re
  normalization : P 0=1
  derivative : ∀ t∈Icc (r^3) r, HasDerivAt h (d t) t
  logarithmic : ∀ t∈Icc (r^3) r, -t*d t=(P (-(t:ℂ))).re*h t
  height_nonnegative : ∀ t∈Icc (r^3) r, 0≤h t
  far_value : h (r^3)=a+s
  near_value : h r=a

/-- Inputs from convex exterior conformal mapping and classical Faber theory.
The operator hypothesis applies to arbitrary C by numerical-range inclusion.
The function Φ is used only on the exterior. -/
structure ClassicalFaber (μ L δ r : ℝ) where
  Φ : ℂ → ℂ
  radius : ‖Φ 0‖=r⁻¹
  F : ℕ → ℝ[X]
  degree : ∀ j, (F j).natDegree≤j
  operator : ∀ j, ConvexFaberBound (diskHull μ L δ) (F j)
  remainder : ∀ j z, z∉diskHull μ L δ →
    ‖((F j).map Complex.ofRealHom).eval z - (Φ z)^j‖ ≤ ‖Φ z‖⁻¹
  ray : 2/3<r → FaberRay Φ (μ*(1-δ)) r

theorem diskHull_right_half_plane {μ L δ : ℝ} (hL : μ≤L) (hd : δ≤1) :
    diskHull μ L δ ⊆ {z | μ*(1-δ)≤z.re} := by
  apply convexHull_min _ (convex_halfSpace_ge Complex.reLm.isLinear _)
  have disk (t : ℝ) (ht : μ≤t) : errorDisk δ t ⊆ {z | μ*(1-δ)≤z.re} := by
    intro z hz
    have m := Complex.re_le_norm ((t:ℂ)-z)
    rw [norm_sub_rev] at m
    change ‖z-(t:ℂ)‖ ≤ δ*t at hz
    simp only [Complex.sub_re,Complex.ofReal_re] at m
    exact (mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hd)).trans (by linarith)
  exact union_subset (disk _ le_rfl) (disk _ hL)

private theorem real_remainder {p : ℝ[X]} {q : ℂ} {t k : ℝ} {n : ℕ}
    (h : ‖(p.map Complex.ofRealHom).eval (t:ℂ)-q^n‖≤k) :
    ‖q‖^n-k≤|p.eval t| ∧ |p.eval t|≤‖q‖^n+k := by
  rw [show (t:ℂ)=Complex.ofRealHom t from rfl,eval_map,eval₂_at_apply] at h
  let v := Complex.ofRealHom (p.eval t)
  have h1 := (norm_sub_norm_le v (q^n)).trans h
  have h2 := (norm_sub_norm_le (q^n) v).trans (by simpa only [norm_sub_rev (q^n) v] using h)
  have nv : ‖v‖=|p.eval t| := by change ‖((p.eval t:ℝ):ℂ)‖= _; rw [Complex.norm_real,Real.norm_eq_abs]
  rw [norm_pow,nv] at h1 h2
  constructor <;> linarith

/-- Compile the exterior-function hypotheses into real uniform polynomial data.
The curvature-ratio comparison and the constant 325/36 are both derived here. -/
def ClassicalFaber.inputs {μ L δ r : ℝ} (H : ClassicalFaber μ L δ r)
    (hm : 0<μ) (hL : μ<L) (hd0 : 0≤δ) (hd : δ<1) (hr : 0<r) (hr1 : r<1) :
    FaberInputs μ L δ r := by
  have positive := mul_pos hm (sub_pos.mpr hd)
  have outside (t : ℝ) (ht : t≤0) : (t:ℂ)∉diskHull μ L δ := by
    intro ins
    have b := diskHull_right_half_plane hL.le hd.le ins
    exact (not_le_of_gt (ht.trans_lt positive)) b
  have near (j : ℕ) : (r^j)⁻¹-r≤|(H.F j).eval 0| ∧ |(H.F j).eval 0|≤(r^j)⁻¹+r := by
    have v := real_remainder (q:=H.Φ 0) (t:=0) (H.remainder j 0 (outside 0 le_rfl))
    simpa only [H.radius, inv_pow,inv_inv] using v
  refine ⟨H.F,H.degree,fun j => energyFaber_of_convex hm hL hd0 (H.operator j),
    fun j => (near j).1, fun _ => similarity_from_segment hm hL hd0 hr hr1 H.F H.degree
      H.operator (fun j => (near j).1),?_⟩
  intro large
  let R := H.ray large
  have sc := ray_scale_bound R.P R.h R.d R.holomorphic R.positive_real R.normalization
    positive large.le hr1 R.derivative R.logarithmic R.height_nonnegative R.far_value R.near_value
  refine ⟨R.s,R.shift_pos,sc,?_⟩
  intro j
  refine ⟨(near j).2.trans (by linarith),?_⟩
  have far := H.remainder j (-(R.s:ℂ)) (by exact_mod_cast outside (-R.s) (neg_nonpos.mpr R.shift_pos.le))
  have far' := real_remainder (p:=H.F j) (q:=H.Φ (-(R.s:ℂ))) (t:=-R.s) (by simpa using far)
  rw [R.far_radius] at far'
  have r3 : r^3≤1 := pow_le_one₀ hr.le hr1.le
  have eq : ((r⁻¹)^3)^j=((r^j)⁻¹)^3 := by rw [←inv_pow,←pow_mul,←pow_mul,Nat.mul_comm]
  have fold : ((r⁻¹)^3)⁻¹ = r^3 := by simp
  rw [eq,fold] at far'
  linarith only [far'.1,r3]

/-- Conditional Theorem 2 upper bound in distance units for the actual deterministic games. -/
theorem classical_faber_game_distance {μ L δ r : ℝ} (H : ClassicalFaber μ L δ r)
    (hm : 0<μ) (hL : μ<L) (hd0 : 0<δ) (hd : δ<1) (hr : 0<r) (hr1 : r<1) (T : ℕ) :
    Real.sqrt (sInf (FiniteHorizon.Dynamic.fixedGuarantees T μ L δ)) ≤ 14*r^T ∧
    Real.sqrt (sInf (FiniteHorizon.Dynamic.changingGuarantees T μ L δ)) ≤ 14*r^T ∧
    Real.sqrt (sSup (FiniteHorizon.Dynamic.primalValues T μ L δ)) ≤ 14*r^T := by
  obtain ⟨f,g,p⟩ := faber_game_envelope hm hL hd0 hd hr hr1 (H.inputs hm hL hd0.le hd hr hr1) T
  have takeRoot {x : ℝ} (h : x ≤ (14*r^T)^2) : Real.sqrt x ≤ 14*r^T := by
    simpa [Real.sqrt_sq (show 0≤14*r^T by positivity)] using Real.sqrt_le_sqrt h
  exact ⟨takeRoot f,takeRoot g,takeRoot p⟩

end
end QuadraticRate
