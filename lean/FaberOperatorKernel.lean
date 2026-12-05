import FaberOperatorMean
import FaberVerifiedPolynomial
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Complex Polynomial
open scoped InnerProductSpace ComplexConjugate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {K : Set ℂ} {a : ℂ}

def DiskChart.operatorDen (A : DiskChart K a) (C : E→L[ℂ]E) (w : ℂ) : E→L[ℂ]E :=
  1-A.g w • (C-a • 1)

def DiskChart.operatorKernel (A : DiskChart K a) (C : E→L[ℂ]E) (w : ℂ) : E→L[ℂ]E :=
  A.logDerivative w • Ring.inverse (A.operatorDen C w)

theorem DiskChart.operatorDen_diff (A : DiskChart K a) (C : E→L[ℂ]E) :
    DifferentiableOn ℂ (A.operatorDen C) (ball 0 1) :=
  (differentiableOn_const _).sub (A.diff_g.smul (differentiableOn_const _))

private theorem num (C : E→L[ℂ]E) (hr : ∀ v, ‖v‖=1 → ⟪v,C v⟫_ℂ∈K) {y : E} (hy : y≠0) :
    ∃ b∈K, ⟪y,C y⟫_ℂ = (‖y‖:ℂ)^2*b := by
  let t : ℂ := (‖y‖:ℂ)⁻¹
  let v := t • y
  have hn := norm_pos_iff.mpr hy
  have ht : ‖v‖=1 := by simp [v,t,norm_smul,hn.ne']
  refine ⟨_,hr v ht,?_⟩
  have H : (‖y‖:ℂ)≠0 := by exact_mod_cast hn.ne'
  change _ = _*⟪t • y,C (t • y)⟫_ℂ
  rw [map_smul,inner_smul_left,inner_smul_right]
  simp only [t,map_inv₀,Complex.conj_ofReal]
  field_simp

private theorem den_inner (A : DiskChart K a) (C : E→L[ℂ]E) (w : ℂ) {y : E} {b : ℂ}
    (hb : ⟪y,C y⟫_ℂ=(‖y‖:ℂ)^2*b) :
    ⟪y,A.operatorDen C w y⟫_ℂ = (‖y‖:ℂ)^2*(1-(b-a)*A.g w) := by
  simp only [DiskChart.operatorDen,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.smul_apply,inner_sub_right,inner_smul_right,hb,inner_self_eq_norm_sq_to_K]
  change (‖y‖:ℂ)^2 - A.g w*((‖y‖:ℂ)^2*b-a*(‖y‖:ℂ)^2) = _
  ring

theorem DiskChart.kernel_pos (A : DiskChart K a) (hK : IsCompact K) (hk : Convex ℝ K)
    (ha : a∈K) {b w : ℂ} (hb : b∈K) (hw : w∈ball (0:ℂ) 1) :
    0<(A.kernel b w).re := by
  rw [A.kernel_eq_recenter hK ha hb hw]
  exact (A.recenter hK ha hb).logDerivative_pos hK hk hb hw

variable [FiniteDimensional ℂ E]
theorem DiskChart.operatorDen_unit (A : DiskChart K a) (hK : IsCompact K) (hk : Convex ℝ K)
    (ha : a∈K) (C : E→L[ℂ]E) (hr : ∀ v, ‖v‖=1 → ⟪v,C v⟫_ℂ∈K)
    {w : ℂ} (hw : w∈ball (0:ℂ) 1) : IsUnit (A.operatorDen C w) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  have h : Function.Injective (A.operatorDen C w) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro y hy
    by_contra hn
    obtain ⟨b,hb,eq⟩ := num C hr hn
    have q := den_inner A C w eq
    rw [hy,inner_zero_right] at q
    have cy : (‖y‖:ℂ)≠0 := by exact_mod_cast (norm_pos_iff.mpr hn).ne'
    have z := (mul_eq_zero.mp q.symm).resolve_left (pow_ne_zero _ cy)
    have pos := A.kernel_pos hK hk ha hb hw
    simp [DiskChart.kernel,z] at pos
  exact ⟨h,(LinearMap.injective_iff_surjective (f:=(A.operatorDen C w).toLinearMap)).mp h⟩

theorem DiskChart.operatorKernel_diff (A : DiskChart K a) (hK : IsCompact K) (hk : Convex ℝ K)
    (ha : a∈K) (C : E→L[ℂ]E) (hr : ∀ v, ‖v‖=1 → ⟪v,C v⟫_ℂ∈K) :
    DifferentiableOn ℂ (A.operatorKernel C) (ball 0 1) := by
  intro w hw
  exact (A.logDerivative_diff w hw).smul ((A.operatorDen_diff C w hw).inverse
    (A.operatorDen_unit hK hk ha C hr hw))

theorem DiskChart.operatorKernel_zero (A : DiskChart K a) (C : E→L[ℂ]E) :
    A.operatorKernel C 0=1 := by simp [DiskChart.operatorKernel,DiskChart.operatorDen,A.g_zero,A.logDerivative_zero]

theorem DiskChart.operatorKernel_positive (A : DiskChart K a) (hK : IsCompact K) (hk : Convex ℝ K)
    (ha : a∈K) (C : E→L[ℂ]E) (hr : ∀ v, ‖v‖=1 → ⟪v,C v⟫_ℂ∈K)
    {w : ℂ} (hw : w∈ball (0:ℂ) 1) (v : E) :
    0 ≤ (⟪v,A.operatorKernel C w v⟫_ℂ).re := by
  let D := A.operatorDen C w
  let y := Ring.inverse D v
  have unit := A.operatorDen_unit hK hk ha C hr hw
  have e : D y = v := congrArg (fun P : E→L[ℂ]E => P v) (Ring.mul_inverse_cancel D unit)
  change 0≤(⟪v,A.logDerivative w • y⟫_ℂ).re
  by_cases hy : y=0
  · simp [hy]
  obtain ⟨b,hb,eq⟩ := num C hr hy
  let d := 1-(b-a)*A.g w
  have den : ⟪y,D y⟫_ℂ=(‖y‖:ℂ)^2*d := den_inner A C w eq
  have pos := A.kernel_pos hK hk ha hb hw
  change 0<(A.logDerivative w / d).re at pos
  have nd : d≠0 := fun h => by simp [h] at pos
  have re_pos : 0 < (A.logDerivative w * conj d).re := by
    rw [Complex.div_re] at pos
    rw [Complex.mul_re,Complex.conj_re,Complex.conj_im]
    have dn := Complex.normSq_pos.mpr nd
    field_simp [dn.ne'] at pos
    nlinarith
  rw [←e,inner_smul_right,←inner_conj_symm,den,map_mul,map_pow,Complex.conj_ofReal]
  rw [show A.logDerivative w*((‖y‖:ℂ)^2*conj d) = (‖y‖^2:ℝ)*(A.logDerivative w*conj d) by push_cast; ring,
    Complex.re_ofReal_mul]
  exact mul_nonneg (sq_nonneg _) re_pos.le

end QuadraticRate.ExteriorChart
