import ResolventBound
import Rate
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace QuadraticRate
open Polynomial
open scoped InnerProductSpace
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem apply_intertwined (J : V ≃ₗ[ℝ] V) (B C : Module.End ℝ V)
    (h : ∀ x, C (J x) = J (B x)) (p : ℝ[X]) (x : V) :
    J ((aeval B p) x) = (aeval C p) (J x) := by
  have pow (n : ℕ) (v : V) : J ((B^n) v) = (C^n) (J v) := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ',pow_succ',Module.End.mul_apply,Module.End.mul_apply,← h,ih]
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | monomial n r => simp only [aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply, map_smul, pow]

/-- An exact polynomial resolvent cancellation converts a bound on the energy
operator g(C) to a Euclidean bound on the fixed-report polynomial p(B). -/
theorem polynomial_resolvent_filter (A E : Module.End ℝ V) {μ δ s : ℝ}
    (hm : 0<μ) (hd : δ<1) (hs : 0<s) (hA : A.IsSymmetric)
    (hlow : ∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ) (hE : ∀ x, ‖E x‖ ≤ δ*‖x‖) :
    ∃ (J : V ≃ₗ[ℝ] V) (C : Module.End ℝ V),
      J.toLinearMap.IsSymmetric ∧ (∀ x, J (J x) = A x) ∧ (∀ x, C (J x) = J (A x + E (A x))) ∧
      ∀ (p g : ℝ[X]) (k : ℝ), 0 ≤ k → (X + Polynomial.C s)*p = Polynomial.C s*g →
      (∀ u, ‖(aeval C g) u‖ ≤ k*‖u‖) →
        ∀ x, ‖(aeval ((LinearMap.id+E).comp A) p) x‖^2 ≤
          (s/(4*μ*(1-δ)))*k^2*‖x‖^2 := by
  obtain ⟨J,R,C,hJ,jsq,sim,shifted,_,bound⟩ := scaled_resolvent A E hm hd hs hA hlow hE
  refine ⟨J,C,hJ,jsq,sim,?_⟩
  intro p g k hk rel hg x
  let B := (LinearMap.id+E).comp A
  have hsim : ∀ v, C (J v) = J (B v) := sim
  have eq := congrArg (fun f : ℝ[X] => (aeval C f) (R (J x)))
    ((mul_comm p (X + Polynomial.C s)).trans rel)
  change (aeval C (p*(X+Polynomial.C s))) (R (J x)) =
    (aeval C (Polynomial.C s*g)) (R (J x)) at eq
  simp only [map_mul,map_add,aeval_X,aeval_C,Module.End.mul_apply,LinearMap.add_apply,
    Module.algebraMap_end_apply,shifted] at eq
  have eq' : (aeval B p) x = J.symm ((aeval C g) (s • R (J x))) := by
    apply J.injective
    rw [J.apply_symm_apply, apply_intertwined J B C hsim, map_smul, eq]
  change ‖(aeval B p) x‖^2 ≤ _
  rw [eq']
  exact bound _ k hg hk x

end
end QuadraticRate
