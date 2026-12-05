import DynamicGames
import Mathlib.Algebra.Polynomial.AlgebraMap

/-! A legal oracle implementation of *any* fixed residual polynomial. Asking
at the anchor plus the last report makes consecutive report differences
equal to the monomial Krylov vectors, even for nonsymmetric affine reports. -/
noncomputable section
namespace ICML.PolynomialPolicy
open ICML.FirstImprovement ICML.Plateau FiniteHorizon.Dynamic Polynomial
open scoped BigOperators InnerProductSpace
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private def previous : (n : ℕ) → (Fin n → V) → V
  | 0, _ => 0
  | n+1, hist => hist (Fin.last n)

private def lag (d : ℕ → V) : ℕ → V
  | 0 => 0
  | n+1 => d n

omit [InnerProductSpace ℝ V] in
private theorem previous_eq (d : ℕ→V) (n : ℕ) :
    previous n (fun i => d i.val) = lag d n := by cases n <;> rfl

private theorem lag_mem (d : ℕ→V) (n : ℕ) : lag d n ∈ replies d n := by
  cases n with
  | zero => exact (replies d 0).zero_mem
  | succ n => exact Submodule.subset_span ⟨n,Nat.lt_succ_self n,rfl⟩

private def policy (T : ℕ) (P : ℝ[X]) : Rule V T where
  ask := previous
  finish h := ∑ i : Fin T, P.coeff (i.val+1) •
    (h i - previous i.val (fun k => h ⟨k.val,k.isLt.trans i.isLt⟩))
  ask_mem n d := previous_eq d n ▸ lag_mem d n
  finish_mem d := by
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply Submodule.sub_mem
    · exact Submodule.subset_span ⟨i.val,i.isLt,rfl⟩
    · change previous i.val (fun k => d k.val) ∈ replies d T
      rw [previous_eq]
      have hsub : replies d i.val ≤ replies d T := by
        apply Submodule.span_mono
        rintro _ ⟨j,hj,rfl⟩
        exact ⟨j,hj.trans i.isLt,rfl⟩
      exact hsub (lag_mem d i.val)

private theorem differences (B : Module.End ℝ V) (v : V) (d : ℕ→V) (T : ℕ)
    (ans : ∀ j<T, d j=B (v+lag d j)) (j : ℕ) (hj : j<T) :
    d j-lag d j = (B^(j+1)) v := by
  induction j with
  | zero => simpa [lag] using ans 0 hj
  | succ j ih =>
    have hp := ans j (by omega)
    have hs := ans (j+1) hj
    change d (j+1)-d j = _
    calc
      d (j+1)-d j = B (v+d j)-B (v+lag d j) := congrArg₂ (·-·) hs hp
      _ = B (d j-lag d j) := by simp [map_add,map_sub]
      _ = (B^(j+1+1)) v := by rw [ih (by omega), pow_succ' B (j+1)]; rfl

private theorem readout (P : ℝ[X]) (T : ℕ) (hdeg : P.natDegree≤T) (hP : P.eval 0=1)
    (B : Module.End ℝ V) (v : V) (d : ℕ→V) (ans : ∀ j<T, d j=B (v+lag d j)) :
    v + (policy T P).finish (fun i => d i.val) = (aeval B P) v := by
  have h0 : P.coeff 0=1 := by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hP
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le hdeg),Finset.sum_range_succ',LinearMap.add_apply,
    LinearMap.sum_apply,LinearMap.smul_apply,h0,one_smul,pow_zero,Module.End.one_apply,add_comm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  change (∑ i : Fin T, P.coeff (i.val+1) • (d i.val-previous i.val (fun k => d k.val))) = _
  apply Finset.sum_congr rfl
  intro i _
  change P.coeff (i.val+1) • (d i.val-previous i.val (fun k => d k.val)) = _
  rw [previous_eq,differences B v d T ans i.val i.isLt,LinearMap.smul_apply]

/-- Every pointwise fixed-operator polynomial bound yields the same guarantee
for legal finite-dimensional fixed-oracle query policies. -/
theorem fixed_polynomial_guarantee {T : ℕ} {μ L δ k : ℝ} (P : ℝ[X])
    (hdeg : P.natDegree≤T) (hP : P.eval 0=1)
    (bound : ∀ (U : Type) [NormedAddCommGroup U] [InnerProductSpace ℝ U] [FiniteDimensional ℝ U]
      (A E : Module.End ℝ U), A.IsSymmetric →
      (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) →
      (∀ x, ‖E x‖ ≤ δ*‖x‖) → ∀ v, ‖(aeval ((LinearMap.id+E).comp A) P) v‖ ≤ k*‖v‖) :
    k^2 ∈ fixedGuarantees T μ L δ := by
  intro U _ _ _
  refine ⟨policy T P,?_⟩
  intro A E v d hA hq hE ans
  let B := (LinearMap.id+E).comp A
  have ht (j) (hj:j<T) : d j = B (v+lag d j) := by
    have hx := ans j hj
    change d j=(A+E.comp A) (v+previous j (fun i => d i.val)) at hx
    rw [previous_eq] at hx
    exact hx
  rw [readout P T hdeg hP B v d ht,←mul_pow]
  have h := bound U A E hA hq hE v
  exact (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).mpr h

/-- At zero tolerance, every changing transcript is exactly a fixed transcript. -/
theorem exact_guarantees_eq (T : ℕ) (μ L : ℝ) :
    fixedGuarantees T μ L 0 = changingGuarantees T μ L 0 := by
  apply Set.Subset.antisymm _ (changing_subset_fixed T μ L 0 le_rfl)
  intro k hk U _ _ _
  obtain ⟨a,hu⟩ := hk U
  refine ⟨a,?_⟩
  intro A v d hA hc he
  apply hu A 0 v d hA hc (by simp)
  intro j hj
  have h := he j hj
  simp only [zero_pow (by decide : 2≠0),zero_mul] at h
  have h' := le_antisymm h (sq_nonneg _)
  simpa using sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h'))

theorem value_upper_of_fixed {T : ℕ} {μ L δ k : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0<δ)
    (h : k ∈ fixedGuarantees T μ L δ) :
    sInf (fixedGuarantees T μ L δ)≤k ∧ sInf (changingGuarantees T μ L δ)≤k ∧
      sSup (primalValues T μ L δ)≤k := by
  obtain ⟨f,g⟩ := deterministic_span_minimax T hm hL hd
  have u := f.1 h
  obtain ⟨hf,hg⟩ := deterministic_span_values T hm hL hd
  exact ⟨hf.le.trans u,hg.le.trans u,u⟩
end ICML.PolynomialPolicy
