import PlateauQuadrature
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! A scalar Bernstein--Walsh estimate at 0 gives a single *normal* real
fixed-affine lower-bound instance for the same full-span Krylov game. -/
noncomputable section
namespace ICML.PlateauNormal
open scoped BigOperators Polynomial ComplexConjugate
open Polynomial ICML.PlateauQuadrature

theorem evaluation_atoms {D : Type} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    (z : D → ℂ) (hz : Continuous z) (T : ℕ) (K : ℝ) (hK : 0 < K)
    (hEval : ∀ P : ℂ[X], P.natDegree ≤ T → ∀ M : ℝ, 0 < M →
      (∀ a, ‖P.eval (z a)‖ ≤ M) → ‖P.eval 0‖ ≤ K*M) :
    ∃ (I : Type) (_ : Fintype I) (a : I → D) (t : I → ℂ),
      ∑ i, t i = 1 ∧ (∀ j, 0 < j → j ≤ T → ∑ i, t i * z (a i)^j = 0) ∧
      ∑ i, ‖t i‖ ≤ K := by
  have hc : Continuous (fun a => moments T (z a)) := by
    apply continuous_pi
    intro j
    exact hz.pow _
  obtain ⟨I, fi, a, t, h, c⟩ := ICML.PlateauHull.finite_atomic
    (fun a => moments T (z a)) (fun _ => 1) (fun _ => zero_lt_one) hc continuous_const
    (moments T 0) K hK (by
      intro f M hm ha
      have h := hEval (polynomial T f) (polynomial_degree T f) M hm (by simpa [polynomial_eval] using ha)
      simpa only [polynomial_eval] using h)
  have hmom (j : Fin (T+1)) := congrFun h j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, moments] at hmom
  refine ⟨I,fi,a,t,by simpa using hmom 0,?_,by simpa using c⟩
  intro j hj hT
  simpa only [zero_pow hj.ne'] using hmom ⟨j,Nat.lt_succ_of_le hT⟩

variable {I : Type} [Fintype I]
abbrev V (I : Type) := EuclideanSpace ℂ I

def diagonal (z : I → ℂ) : V I →ₗ[ℝ] V I where
  toFun x := WithLp.toLp 2 (fun i => z i * x i)
  map_add' x y := by ext i; exact mul_add .. 
  map_smul' r x := by ext i; change z i * (r • x i) = r • (z i * x i); rw [Complex.real_smul,Complex.real_smul]; ring

@[simp] theorem diagonal_apply (z : I → ℂ) (x : V I) (i : I) : diagonal z x i = z i * x i := rfl

theorem diag_adjoint (z : I → ℂ) :
    (diagonal z).adjoint = diagonal (fun i => conj (z i)) := by
  symm
  apply (LinearMap.eq_adjoint_iff ..).mpr
  intro x y
  simp only [PiLp.inner_apply, diagonal_apply, Complex.inner, map_mul, starRingEnd_apply, star_star]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  ring

theorem diag_normal (z : I → ℂ) : IsStarNormal (diagonal z) := by
  constructor
  change (diagonal z).adjoint * diagonal z = diagonal z * (diagonal z).adjoint
  rw [diag_adjoint]
  ext x i
  change conj (z i)*(z i*x i) = z i*(conj (z i)*x i)
  ring

theorem diag_symmetric (lam : I → ℝ) : (diagonal (fun i => (lam i:ℂ))).IsSymmetric := by
  intro x y
  rw [← LinearMap.adjoint_inner_left, diag_adjoint]
  simp

theorem diag_curvature {m L : ℝ} (lam : I → ℝ) (lo : ∀ i, m ≤ lam i) (hi : ∀ i, lam i ≤ L)
    (x : V I) :
    m*‖x‖^2 ≤ inner ℝ x (diagonal (fun i => (lam i:ℂ)) x) ∧
      inner ℝ x (diagonal (fun i => (lam i:ℂ)) x) ≤ L*‖x‖^2 := by
  simp only [PiLp.inner_apply,diagonal_apply,← Complex.real_smul,inner_smul_right,
    real_inner_self_eq_norm_sq,EuclideanSpace.norm_sq_eq,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (lo i) (sq_nonneg _)),
    Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hi i) (sq_nonneg _))⟩

theorem diag_budget {δ : ℝ} (hd : 0 ≤ δ) (e : I → ℂ) (he : ∀ i, ‖e i‖ ≤ δ) (x : V I) :
    ‖diagonal e x‖ ≤ δ*‖x‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).mp
  simp only [mul_pow, EuclideanSpace.norm_sq_eq, diagonal_apply, norm_mul, Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (he i) 2) (sq_nonneg _))

theorem diag_power (z : I → ℂ) (j : ℕ) (x : V I) (i : I) : (diagonal z ^ j) x i = z i^j*x i := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ',Module.End.mul_apply,diagonal_apply,ih,pow_succ']; ring

def start (t : I → ℂ) : V I := WithLp.toLp 2 (fun i => (Real.sqrt ‖t i‖ : ℂ))
def co (t : I → ℂ) (i : I) := t i / (Real.sqrt ‖t i‖:ℂ)
def probe (t : I → ℂ) : V I →ₗ[ℝ] ℂ where
  toFun x := ∑ i, co t i * x i
  map_add' x y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    change (∑ i, co t i * (r • x i)) = r • ∑ i, co t i*x i
    simp only [Complex.real_smul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _; ring

omit [Fintype I] in
theorem co_start (t : I → ℂ) (i : I) : co t i * start t i = t i := by
  by_cases h : t i = 0
  · simp [co, start, h]
  · exact div_mul_cancel₀ _ (by exact_mod_cast (Real.sqrt_pos.mpr (norm_pos_iff.mpr h)).ne')

omit [Fintype I] in
theorem co_sq (t : I → ℂ) (i : I) : ‖co t i‖^2 = ‖t i‖ := by
  by_cases h : t i = 0
  · simp [co,h]
  · have hn := norm_pos_iff.mpr h
    rw [co,norm_div,Complex.norm_of_nonneg (Real.sqrt_nonneg _),div_pow,Real.sq_sqrt hn.le]
    field_simp

theorem start_norm (t : I → ℂ) : ‖start t‖^2 = ∑ i, ‖t i‖ := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  change ‖(Real.sqrt ‖t i‖ : ℂ)‖^2 = _
  rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]

theorem probe_estimate (t : I → ℂ) (x : V I) : ‖probe t x‖^2 ≤ (∑ i, ‖t i‖)*‖x‖^2 := by
  have h := ICML.PlateauBudget.weighted_row_bound (co t) (fun i => x i) (fun _ => 1) (fun _ => zero_lt_one)
  simpa only [probe,LinearMap.coe_mk,AddHom.coe_mk,co_sq,div_one,one_mul,EuclideanSpace.norm_sq_eq] using h

theorem probe_moment (z t : I → ℂ) (j : ℕ) :
    probe t ((diagonal z^j) (start t)) = ∑ i, t i * z i^j := by
  change ∑ i, co t i * ((diagonal z^j) (start t) i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [diag_power, ← co_start t i]
  ring

/-- For one diagonal, normal fixed instance, every historical span readout
retains at least the evaluation-functional fraction of the initial norm. -/
theorem normal_span_lower (z t : I → ℂ) (T : ℕ) (K : ℝ) (hK : 0 < K)
    (total : ∑ i, t i = 1) (atoms : ∀ j, 0 < j → j ≤ T → ∑ i, t i * z i^j = 0)
    (cost : ∑ i, ‖t i‖ ≤ K) :
    0 < ‖start t‖ ∧ ∀ (q d : ℕ → V I),
      (∀ j < T, q j ∈ ICML.Plateau.replies d j) →
      (∀ j < T, d j = diagonal z (start t + q j)) →
      ∀ out ∈ ICML.Plateau.replies d T, K⁻¹^2*‖start t‖^2 ≤ ‖start t+out‖^2 := by
  have unity : probe t (start t) = 1 := by simpa [total] using probe_moment z t 0
  have Sone : 1 ≤ ∑ i, ‖t i‖ := by
    simpa only [total,norm_one] using norm_sum_le Finset.univ t
  refine ⟨by have H := start_norm t; nlinarith [norm_nonneg (start t)],?_⟩
  intro q d hq hd out hout
  have orth : ICML.Plateau.krylov (diagonal z) (start t) T ≤ LinearMap.ker (probe t) := by
    apply Submodule.span_le.mpr
    rintro x ⟨j,hj,hjT,rfl⟩
    exact (probe_moment z t j).trans (atoms j hj hjT)
  have pzero : probe t out = 0 := orth (ICML.Plateau.adaptive_replies_le_krylov _ _ q d T hq hd hout)
  have H := probe_estimate t (start t+out)
  rw [map_add,unity,pzero,add_zero,norm_one,one_pow] at H
  have hs := H.trans (mul_le_mul_of_nonneg_right cost (sq_nonneg _))
  rw [start_norm, inv_pow, ← div_eq_inv_mul, div_le_iff₀ (sq_pos_of_pos hK)]
  nlinarith only [cost, mul_le_mul_of_nonneg_left hs hK.le]

end ICML.PlateauNormal
