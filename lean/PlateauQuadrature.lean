import PlateauHull
import PlateauReal
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Analysis.Calculus.Deriv.Polynomial

noncomputable section
namespace ICML.PlateauQuadrature
open scoped BigOperators Polynomial
open Polynomial ICML.PlateauCertificate ICML.PlateauReal

def moments (T : ℕ) (z : ℂ) (j : Fin (T+1)) : ℂ := z^j.val

def polynomial (T : ℕ) (f : (Fin (T+1) → ℂ) →L[ℂ] ℂ) : ℂ[X] :=
  ∑ i : Fin (T+1), monomial i.val (f (Pi.single i 1))

theorem polynomial_degree (T : ℕ) (f : (Fin (T+1) → ℂ) →L[ℂ] ℂ) :
    (polynomial T f).natDegree ≤ T := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact (natDegree_monomial_le _).trans (Nat.le_of_lt_succ i.isLt)

theorem polynomial_eval (T : ℕ) (f : (Fin (T+1) → ℂ) →L[ℂ] ℂ) (z : ℂ) :
    (polynomial T f).eval z = f (moments T z) := by
  have hx : (∑ i : Fin (T+1), (z^i.val) • (Pi.single i 1 : Fin (T+1) → ℂ)) = moments T z := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, moments, mul_ite]
  rw [← hx, map_sum]
  simp only [polynomial, eval_finset_sum, eval_monomial, map_smul, smul_eq_mul, mul_comm]

/-- Finite complex weighted quadrature for every coordinate of the difference
between evaluation at the origin and at the lower curvature. -/
theorem extract_atoms {D : Type} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    (z : D → ℂ) (w : D → ℝ) (hz : Continuous z) (hw : Continuous w) (wp : ∀ x, 0 < w x)
    (m ε : ℝ) (he : 0 < ε) (T : ℕ)
    (small : ∀ P : ℂ[X], P.natDegree ≤ T →
      (∀ x, w x * ‖P.eval (z x)‖ ≤ 1) → ‖P.eval 0 - P.eval (m:ℂ)‖ ≤ ε) :
    ∃ (I : Type) (_ : Fintype I) (a : I → D) (t : I → ℂ),
      (∑ i, t i = 0) ∧ (∀ j, 0 < j → j ≤ T → (m:ℂ)^j + ∑ i, t i * z (a i)^j = 0) ∧
      ∑ i, ‖t i‖ / w (a i) ≤ ε := by
  let y := moments T 0 - moments T (m:ℂ)
  have hc : Continuous (fun x => moments T (z x)) := by
    apply continuous_pi
    intro j
    exact hz.pow _
  have ctl (f : (Fin (T+1) → ℂ) →L[ℂ] ℂ) (M : ℝ) (hM : 0 < M)
      (bound : ∀ x, w x * ‖f (moments T (z x))‖ ≤ M) : ‖f y‖ ≤ ε*M := by
    let g := ((M:ℂ)⁻¹) • f
    have scale (x) : ‖g x‖ = ‖f x‖ / M := by
      simp [g, div_eq_inv_mul, hM.le]
    have hs := small (polynomial T g) (polynomial_degree T g) (by
      intro x
      rw [polynomial_eval, scale, ← mul_div_assoc]
      exact (div_le_one hM).mpr (bound x))
    rw [polynomial_eval, polynomial_eval, ← map_sub] at hs
    change ‖g y‖ ≤ ε at hs
    rwa [scale, div_le_iff₀ hM] at hs
  obtain ⟨I, fi, a, t, H, cost⟩ := ICML.PlateauHull.finite_atomic
    (fun x => moments T (z x)) w wp hc hw y ε he ctl
  have coord (j : Fin (T+1)) := congrFun H j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, y, Pi.sub_apply, moments] at coord
  refine ⟨I,fi,a,t,?_,?_,cost⟩
  · simpa using coord (0 : Fin (T+1))
  · intro j hj hjT
    have hj' := coord ⟨j, Nat.lt_succ_of_le hjT⟩
    simp only [zero_pow hj.ne', zero_sub] at hj'
    rw [hj']
    ring

/-- A weighted scalar evaluation inequality alone gives the simultaneous
real affine witness; the spectrum and the budget are read from the same nodes. -/
theorem witness_of_weighted_difference {D : Type} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    (z : D → ℂ) (w lam : D → ℝ) (hz : Continuous z) (hw : Continuous w)
    (wp : ∀ x, 0 < w x) (wu : ∀ x, w x ≤ 1)
    (m δ ε : ℝ) (hm : 0 < m) (hm1 : m ≤ 1) (hδ : 0 < δ) (he : 0 < ε) (T : ℕ)
    (lo : ∀ x, m ≤ lam x) (hi : ∀ x, lam x ≤ 1)
    (near : ∀ x, ‖z x - m‖ ≤ 2 * lam x)
    (margin : ∀ x, δ^2/2*w x ≤ δ^2 - ‖diagError lam z x‖^2)
    (eHalf : ε ≤ 1/2) (eBudget : 64*ε < δ^2)
    (small : ∀ P : ℂ[X], P.natDegree ≤ T →
      (∀ x, w x * ‖P.eval (z x)‖ ≤ 1) → ‖P.eval 0 - P.eval (m:ℂ)‖ ≤ ε) :
    ∃ (I : Type) (_ : Fintype I), HasFixedPlateau I m δ T := by
  obtain ⟨I, fi, a, t, h0, hatoms, hcost⟩ := extract_atoms z w hz hw wp m ε he T small
  have hp (i : I) : 0 < δ^2 - ‖diagError lam z (a i)‖^2 :=
    (mul_pos (half_pos (sq_pos_of_pos hδ)) (wp _)).trans_le (margin _)
  refine ⟨I,fi,real_witness m δ 2 (lam ∘ a) (z ∘ a) t T hm hm1 hδ
    (fun i => lo _) (fun i => hi _) (fun i => near _) hp ?_ h0 hatoms ?_⟩
  · refine le_trans ?_ (hcost.trans eHalf)
    apply Finset.sum_le_sum
    intro i _
    apply (le_div_iff₀ (wp _)).mpr
    exact mul_le_of_le_one_right (norm_nonneg _) (wu _)
  · have b (i : I) : ‖t i‖ / (δ^2 - ‖diagError lam z (a i)‖^2) ≤
        (2/δ^2) * (‖t i‖ / w (a i)) := by
      calc
        _ ≤ ‖t i‖ / (δ^2/2*w (a i)) :=
          div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos (half_pos (sq_pos_of_pos hδ)) (wp _)) (margin _)
        _ = _ := by ring
    have hsum := (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => b i)).trans
      (show (∑ i, (2/δ^2) * (‖t i‖ / w (a i))) ≤ (2/δ^2)*ε by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left hcost (by positivity))
    change 8*(2:ℝ)^2*(∑ i, ‖t i‖ / (δ^2 - ‖diagError lam z (a i)‖^2)) < 1
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hsum (by norm_num))
    field_simp
    linarith

end ICML.PlateauQuadrature
