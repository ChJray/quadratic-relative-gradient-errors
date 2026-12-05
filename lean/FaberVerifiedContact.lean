import FaberVerifiedRate
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Complex Function Polynomial
open scoped ComplexConjugate InnerProductSpace

theorem disk_support_quadratic {w : ℂ} (hr : w.re≤0) (hb : ‖w‖≤1/8) :
    ‖1+w+w^2‖ ≤ 1 := by
  have a : -(1/8:ℝ) ≤ w.re := by have := Complex.re_le_norm (-w); simp only [Complex.neg_re,norm_neg] at this; linarith
  have q : normSq w≤1 := by
    rw [normSq_eq_norm_sq]
    nlinarith [sq_nonneg (‖w‖-(1/8:ℝ)),norm_nonneg w]
  have Q := normSq_nonneg w
  have eq : normSq (1+w+w^2) = 1+2*w.re+4*w.re^2 -normSq w+2*w.re*normSq w+(normSq w)^2 := by
    simp [Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two]; ring
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [←normSq_eq_norm_sq,eq]
  nlinarith only [mul_nonpos_of_nonpos_of_nonneg hr (by linarith : 0≤w.re+1/8),
    mul_nonpos_of_nonpos_of_nonneg hr Q,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr q) Q,hr]

/-- Physical exterior point of a nonzero disk parameter. -/
def DiskChart.physical {K : Set ℂ} {a : ℂ} (A : DiskChart K a) (w : ℂ) : ℂ := a+(A.g w)⁻¹

theorem DiskChart.g_ne {K : Set ℂ} {a : ℂ} (A : DiskChart K a) {w : ℂ} (hw : w∈ball (0:ℂ) 1)
    (hn : w≠0) : A.g w≠0 := fun h => hn (A.bij_g.injOn hw (mem_ball_self zero_lt_one) (h.trans A.g_zero.symm))

theorem DiskChart.physical_out {K : Set ℂ} {a : ℂ} (A : DiskChart K a) {w : ℂ} (hw : w∈ball (0:ℂ) 1)
    (hn : w≠0) : A.physical w∉K := (A.bij_g.mapsTo hw).resolve_left (A.g_ne hw hn)

theorem DiskChart.reciprocal_physical {K : Set ℂ} {a : ℂ} (A : DiskChart K a) {w : ℂ}
    (hw : w∈ball (0:ℂ) 1) : A.reciprocal (A.physical w)=w := by
  simpa only [physical,reciprocal,add_sub_cancel_left,inv_inv] using A.inverse.2 hw

/-- A supporting quadratic polynomial bounds distance to a compact convex
body by the exterior disk radial defect, uniformly in the approach angle. -/
theorem DiskChart.contact_distance {K : Set ℂ} {a : ℂ} (A : DiskChart K a)
    (hK : IsCompact K) (hc : Convex ℝ K) (ha : a∈K) :
    ∃ C : ℝ, 0<C ∧ ∀ w : ℂ, w∈ball (0:ℂ) 1 → 1/2≤‖w‖ →
      ∃ c∈K, ‖A.physical w-c‖ ≤ C*(1-‖w‖) := by
  let R := 8*(diam K+1)
  have hR : 0<R := by dsimp [R]; positivity
  refine ⟨8*R,by positivity,?_⟩
  intro w hw half
  have wh : 0<‖w‖ := by linarith
  have w1 := mem_ball_zero_iff.mp hw
  let z := A.physical w
  have out : z∉K := A.physical_out hw (norm_pos_iff.mp wh)
  obtain ⟨c,cin,nearest⟩ := exists_norm_eq_iInf_of_complete_convex ⟨a,ha⟩ hK.isComplete hc z
  let D := ‖z-c‖
  have dpos : 0<D := norm_pos_iff.mpr (sub_ne_zero.mpr (fun he => out (he ▸ cin)))
  let v := conj (z-c)/(D:ℂ)
  have vn : ‖v‖=1 := by rw [show ‖v‖=‖conj (z-c)‖/‖(D:ℂ)‖ from norm_div ..,Complex.norm_conj,Complex.norm_of_nonneg dpos.le,div_self dpos.ne']
  let X₁ : ℂ[X] := (X-Polynomial.C c)*Polynomial.C (v/(R:ℂ))
  let P : ℂ[X] := 1+X₁+X₁^2
  have degree : P.natDegree≤2 := by
    have deg : X₁.natDegree≤1 := (natDegree_mul_C_le ..).trans (by rw [natDegree_X_sub_C])
    exact (natDegree_add_le ..).trans (max_le ((natDegree_add_le ..).trans (max_le (by simp) (deg.trans (by decide))))
      (by rw [natDegree_pow]; omega))
  have ev (y : ℂ) : X₁.eval y=(y-c)*v/(R:ℂ) := by simp [X₁,div_eq_mul_inv,mul_assoc]
  have inrange (y : ℂ) (hy : y∈K) : ‖P.eval y‖≤1 := by
    simp only [P,eval_add,eval_one,eval_pow,ev]
    apply disk_support_quadratic
    · have minus := (norm_eq_iInf_iff_real_inner_le_zero hc cin).mp nearest y hy
      rw [Complex.inner] at minus
      have rearr : (y-c)*v/(R:ℂ) = ((y-c)*conj (z-c))/(D*R:ℝ) := by simp only [v,div_eq_mul_inv,Complex.ofReal_mul,mul_inv_rev]; ring
      rw [rearr,Complex.div_ofReal_re]
      exact div_nonpos_of_nonpos_of_nonneg minus (mul_nonneg dpos.le hR.le)
    · rw [norm_div,norm_mul,vn,mul_one,Complex.norm_of_nonneg hR.le]
      apply (div_le_iff₀ hR).mpr
      have dd := dist_le_diam_of_mem hK.isBounded hy cin
      rw [dist_eq_norm] at dd
      dsimp [R]; linarith
  have bw := A.bernsteinWalsh hK ha out P 2 degree inrange
  have elt : X₁.eval z=((D/R:ℝ):ℂ) := by
    rw [ev]
    have e : (z-c)*v=(D:ℂ) := by
      rw [show (z-c)*v=((z-c)*conj (z-c))/(D:ℂ) by simp [v,mul_div_assoc],
        mul_comm (z-c) (conj (z-c)),←Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq]
      change ((D^2:ℝ):ℂ)/(D:ℂ)=(D:ℂ)
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr dpos.ne']
    rw [e,Complex.ofReal_div]
  have pz : ‖P.eval z‖=1+D/R+(D/R)^2 := by
    simp only [P,eval_add,eval_one,eval_pow,elt,←Complex.ofReal_one,←Complex.ofReal_add,←Complex.ofReal_pow]
    exact Complex.norm_of_nonneg (by positivity)
  rw [pz,A.reciprocal_physical hw] at bw
  have d : D / R * ‖w‖ ^ 2 ≤ 1-‖w‖^2 := by
    nlinarith only [bw,mul_nonneg (sq_nonneg ‖w‖) (sq_nonneg (D/R))]
  have cmp : D / R /4 ≤ D / R*‖w‖^2 := by
    have b : (1/4:ℝ)≤‖w‖^2 := by nlinarith [mul_nonneg (by linarith : 0≤‖w‖-1/2) (by linarith : 0≤‖w‖+1/2)]
    nlinarith [mul_le_mul_of_nonneg_left b (div_nonneg dpos.le hR.le)]
  have dd : D/R≤8*(1-‖w‖) := by nlinarith [cmp.trans d,sq_nonneg (1-‖w‖)]
  refine ⟨c,cin,?_⟩
  have t := (div_le_iff₀ hR).mp dd
  linarith

end QuadraticRate.ExteriorChart
