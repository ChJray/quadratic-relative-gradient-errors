import GradedCoordinates
import PrimalBasisChange
import FreeRandomEqualMain

/-! The admissible graded-basis SDP of Theorem 1 has exactly the monomial
SDP's feasible objective values, with explicit polynomial multiplication and
evaluation at zero in the supplied coordinates. -/
noncomputable section
open scoped BigOperators Matrix
namespace FiniteHorizon.Dynamic
open Polynomial
variable {T : ℕ} (p : Fin (T+1)→ℝ[X]) (h0 : p 0=1) (hd : ∀ j,(p j).natDegree=j.val)

def gradedEvaluation : (Fin (T+1)→ℝ) →ₗ[ℝ] ℝ :=
  ∑ j,(p j).eval 0 • LinearMap.proj j

theorem gradedEvaluation_apply (a : Fin (T+1)→ℝ) :
    gradedEvaluation p a=∑ j,a j*(p j).eval 0 := by
  simp only [gradedEvaluation,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,smul_eq_mul,mul_comm]

/-- Three independent moment variables in the given polynomial basis. -/
def gradedPrimal (G K H : Matrix (Fin (T+1)) (Fin (T+1)) ℝ) : PrimalData (Fin (T+1)) (Fin T) :=
  ⟨G,K,H,monoS T,gradedM p h0 hd,gradedEvaluation p,Pi.single 0 1⟩

theorem gradedPrimal_eq_rebased (G K H : Matrix (Fin (T+1)) (Fin (T+1)) ℝ) :
    gradedPrimal p h0 hd G K H=rebasedPrimal T (gradedU p h0 hd) (gradedV p h0 hd) G K H := by
  let U := gradedU p h0 hd
  let W := gradedV p h0 hd
  have source : monoS T=U.symm.toLinearMap.comp ((monoS T).comp W.toLinearMap) := by
    apply LinearMap.ext
    intro a
    exact (U.eq_symm_apply.mpr (gradedU_monoS p h0 hd a))
  have zero : Pi.single 0 1=U.symm (Pi.single 0 1) := U.eq_symm_apply.mpr (gradedU_anchor p h0 hd)
  have ev : gradedEvaluation p=(LinearMap.proj 0).comp U.toLinearMap := by
    apply LinearMap.ext
    intro a
    exact (gradedEvaluation_apply p a).trans (gradedU_eval0 p h0 hd a).symm
  change PrimalData.mk G K H (monoS T) _ (gradedEvaluation p) (Pi.single 0 1) =
    PrimalData.mk G K H _ _ _ _
  congr 1

/-- Equality holds for every feasible objective, including possibly singular
Gram matrices, all horizons, and all curvature and noise parameters. -/
theorem graded_primal_values_eq (μ L δ : ℝ) :
    {h | ∃ G K H,(gradedPrimal p h0 hd G K H).Feasible μ L δ h} = primalValues T μ L δ := by
  simp_rw [gradedPrimal_eq_rebased]
  exact rebased_primal_values_eq T _ _ μ L δ

#print axioms graded_primal_values_eq
#print axioms gradedM_polynomial
end FiniteHorizon.Dynamic

namespace ICML.Paper
open FiniteHorizon.Dynamic Polynomial

/-- Theorem 1 with the actual moment matrices, evaluation functional and
multiplication map from an arbitrary normalized degree-graded basis. -/
theorem graded_finite_horizon (T : ℕ) (p : Fin (T+1)→ℝ[X]) (h0 : p 0=1)
    (hd : ∀ j,(p j).natDegree=j.val) {μ L δ : ℝ} (hm : 0<μ) (hg : μ≤L)
    (he : 0≤δ) (hu : δ≤1) :
    ∃ h : ℝ, IsGreatest {r | ∃ G K H,(gradedPrimal p h0 hd G K H).Feasible μ L δ r} h ∧
      sInf (freeFixedGuarantees T μ L δ)=h ∧ sInf (freeChangingGuarantees T μ L δ)=h ∧
      sInf (fixedGuarantees T μ L δ)=h ∧ sInf (changingGuarantees T μ L δ)=h ∧
      sInf (conditionalSpanGuarantees T μ L δ)=h ∧ sInf (seededSpanGuarantees T μ L δ)=h ∧
      sInf (randomFreeFixed T μ L δ)=h ∧ sInf (randomFreeChanging T μ L δ)=h ∧
      sInf (randomFreeConditional T μ L δ)=h ∧
      ∀ target prob : ℝ, 0≤target → 0<prob → randomFreeSuccess T μ L δ target prob → h≤target := by
  rw [graded_primal_values_eq]
  exact finite_horizon_all_curvatures T hm hg he hu

#print axioms graded_finite_horizon
end ICML.Paper
