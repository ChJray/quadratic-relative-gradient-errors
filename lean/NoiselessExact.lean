import NoiselessRate
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Order.Interval.Finset.Fin
import FreeRandomEqualMain

/-! Sharp finite-horizon noiseless minimax values. The Lagrange evaluation
weights at the Chebyshev extrema furnish the matching fixed diagonal oracle. -/
noncomputable section
namespace ICML.NoiselessExact
open Polynomial Polynomial.Chebyshev Real ICML.PlateauNormal ICML.PlateauNormalGame
open FiniteHorizon.Dynamic
open scoped BigOperators

private def node (μ L : ℝ) (n : ℕ) (i : Fin (n+1)) :=
  (L+μ-(L-μ)*cos (i.val*π/n))/2

private theorem node_limits {μ L : ℝ} (hg : μ<L) (n : ℕ) (i : Fin (n+1)) :
    μ ≤ node μ L n i ∧ node μ L n i ≤ L := by
  dsimp only [node]
  have b := mul_le_mul_of_nonneg_left (cos_le_one ((i.val:ℝ)*π/n)) (sub_nonneg.mpr hg.le)
  have a := mul_le_mul_of_nonneg_left (neg_one_le_cos ((i.val:ℝ)*π/n)) (sub_nonneg.mpr hg.le)
  constructor <;> linarith

private theorem node_mono {μ L : ℝ} (hg : μ<L) (n : ℕ) : StrictMono (node μ L n) := by
  intro i j hij
  have np : 0<n := by have := j.isLt; have := i.isLt; change i.val<j.val at hij; omega
  have npos : 0<(n:ℝ) := by exact_mod_cast np
  have interval (k : Fin (n+1)) : (k.val:ℝ)*π/n∈Set.Icc (0:ℝ) π := by
    refine ⟨by positivity,(div_le_iff₀ npos).mpr ?_⟩
    rw [mul_comm π]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_lt_succ k.isLt) pi_pos.le
  have ij : (i.val:ℝ)<(j.val:ℝ) := by exact_mod_cast hij
  have angle := strictAntiOn_cos (interval i) (interval j) (div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_right ij pi_pos) npos)
  dsimp only [node]
  linarith [mul_lt_mul_of_pos_left angle (sub_pos.mpr hg)]

private def weight {n : ℕ} (x : Fin (n+1)→ℝ) (i : Fin (n+1)) :=
  (Lagrange.basis Finset.univ x i).eval 0

private theorem interpolation {n : ℕ} {x : Fin (n+1)→ℝ} (mono : StrictMono x)
    (P : ℝ[X]) (hP : P.natDegree≤n) : P.eval 0 = ∑ i, weight x i * P.eval (x i) := by
  have deg : P.degree < ((Finset.univ : Finset (Fin (n+1))).card : WithBot ℕ) := by
    simp only [Finset.card_univ,Fintype.card_fin]
    exact P.degree_le_natDegree.trans_lt (by exact_mod_cast Nat.lt_succ_of_le hP)
  have h := congrArg (Polynomial.eval 0) (Lagrange.eq_interpolate mono.injective.injOn deg)
  simpa only [Lagrange.interpolate_apply,eval_finset_sum,eval_mul,eval_C,weight,mul_comm] using h

/-- Extrapolating to the left of increasing positive nodes gives precisely
one negative Lagrange factor per node with index smaller than i. -/
private theorem weight_sign {n : ℕ} {x : Fin (n+1)→ℝ} (mono : StrictMono x)
    (pos : ∀ i, 0<x i) (i : Fin (n+1)) :
    |weight x i|=(-1:ℝ)^i.val * weight x i := by
  classical
  let S := (Finset.univ : Finset (Fin (n+1))).erase i
  let f := fun j => (x i-x j)⁻¹*(-x j)
  have w : weight x i = ∏ j∈S, f j := by
    simp [weight,Lagrange.basis,eval_prod,Lagrange.basisDivisor,S,f]
  have sign (j) (hj : j∈S) : |f j|=(if j < i then (-1:ℝ) else 1)*f j := by
    have ne : j≠i := (Finset.mem_erase.mp hj).1
    by_cases h : j < i
    · rw [if_pos h,neg_one_mul,abs_of_neg]
      exact mul_neg_of_pos_of_neg (inv_pos.mpr (sub_pos.mpr (mono h))) (neg_lt_zero.mpr (pos j))
    · rw [if_neg h,one_mul,abs_of_nonneg]
      exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr (sub_nonpos.mpr (mono (lt_of_le_of_ne (le_of_not_gt h) ne.symm)).le)) (neg_nonpos.mpr (pos j).le)
  have jf : S.filter (fun j => j < i) = Finset.Iio i := by
    ext j
    simp only [S,Finset.mem_filter,Finset.mem_erase,Finset.mem_univ,and_true,Finset.mem_Iio]
    exact ⟨And.right,fun h => ⟨h.ne,h⟩⟩
  rw [w,Finset.abs_prod]
  calc
    _ = ∏ j∈S, (if j < i then (-1:ℝ) else 1)*f j := Finset.prod_congr rfl sign
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_ite,Finset.prod_const_one,mul_one,jf,Finset.prod_const,Fin.card_Iio]

private theorem degree_bound (n : ℕ) : (T ℝ (n:ℤ)).natDegree ≤ n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n h₀ h₁ =>
    rw [Nat.cast_add,Nat.cast_ofNat,T_add_two]
    apply (natDegree_sub_le ..).trans
    apply max_le
    · apply natDegree_mul_le.trans
      have h₁' : (T ℝ ((n:ℤ)+1)).natDegree ≤ n+1 := by simpa using h₁
      have h₂ : ((2:ℝ[X])*X).natDegree ≤ 1 := by
        change (C (2:ℝ)*X).natDegree ≤ 1
        simpa only [natDegree_C,natDegree_X,zero_add] using
          (natDegree_mul_le (p:=C (2:ℝ)) (q:=X))
      omega
    · omega

private theorem outside {q : ℝ} (hq : 0 < q) (n : ℕ) :
    (T ℝ (n:ℤ)).eval ((q+q⁻¹)/2) = (q^n+(q^n)⁻¹)/2 := by
  have cosh_eq : Real.cosh (Real.log q) = (q+q⁻¹)/2 := by
    rw [Real.cosh_eq,Real.exp_neg,Real.exp_log hq]
  rw [← cosh_eq,T_real_cosh,Real.cosh_eq,Real.exp_neg]
  simp only [Int.cast_natCast,Real.exp_nat_mul,Real.exp_log hq]

private theorem node_weights_cost {μ L : ℝ} (hm : 0<μ) (hg : μ<L) (n : ℕ) :
    let r := (Real.sqrt L-Real.sqrt μ)/(Real.sqrt L+Real.sqrt μ)
    ∑ i, |weight (node μ L n) i| = (r^n+(r^n)⁻¹)/2 := by
  intro r
  let x := node μ L n
  let a := sqrt μ
  let b := sqrt L
  have ap : 0<a := sqrt_pos.mpr hm
  have ab : a<b := sqrt_lt_sqrt hm.le hg
  have bs : 0<b+a := by linarith
  have ba : 0<b-a := sub_pos.mpr ab
  have hμ : a^2=μ := sq_sqrt hm.le
  have hL : b^2=L := sq_sqrt (hm.le.trans hg.le)
  have hdiff := sub_pos.mpr hg
  have hr : 0<r := div_pos ba bs
  let l : ℝ[X] := C ((L-μ)⁻¹)*(C (L+μ)-C 2*X)
  have leval (y : ℝ) : l.eval y=(L+μ-2*y)/(L-μ) := by simp [l,div_eq_inv_mul]
  have lnode (i) : l.eval (x i)=cos (i.val*π/n) := by
    rw [leval]; dsimp only [x,node]; field_simp; ring
  have lzero : l.eval 0=(r+r⁻¹)/2 := by
    rw [leval,←hL,←hμ]
    have dd : b^2-a^2≠0 := by rw [hL,hμ]; exact hdiff.ne'
    change (b^2+a^2-2*0)/(b^2-a^2)=((b-a)/(b+a)+((b-a)/(b+a))⁻¹)/2
    field_simp [bs.ne',ba.ne',dd]; ring
  let P := (T ℝ (n:ℤ)).comp l
  have ldeg : l.natDegree≤1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact (natDegree_sub_le ..).trans (max_le (by simp) (natDegree_mul_le.trans (by simp)))
  have Pdeg : P.natDegree≤n := natDegree_comp_le.trans
    ((Nat.mul_le_mul (degree_bound n) ldeg).trans (by simp))
  have peval (i) : P.eval (x i)=(-1:ℝ)^i.val := by
    change ((T ℝ (n:ℤ)).comp l).eval (x i)=_
    rw [eval_comp,lnode,T_real_cos,Int.cast_natCast]
    have v : (n:ℝ)*(i.val*π/n)=i.val*π := by
      by_cases zn : n=0
      · have zi : i.val=0 := by have := i.isLt; omega
        simp [zn,zi]
      · field_simp
    rw [v]
    simpa using Real.cos_nat_mul_pi_sub 0 i.val
  have interp := interpolation (node_mono hg n) P Pdeg
  change P.eval 0=∑ i,weight x i*P.eval (x i) at interp
  have pzero : P.eval 0=(r^n+(r^n)⁻¹)/2 := by
    change ((T ℝ (n:ℤ)).comp l).eval 0=_
    rw [eval_comp,lzero,outside hr]
  rw [←pzero,interp]
  apply Finset.sum_congr rfl
  intro i _
  rw [peval,weight_sign (node_mono hg n) (fun j => hm.trans_le (node_limits hg n j).1)]
  exact mul_comm _ _

/-- The signed Lagrange evaluation formula gives a finite normal hard
instance at the exact alternating-polynomial constant. -/
theorem sharp_witness {μ L : ℝ} (hm : 0<μ) (hg : μ<L) (n : ℕ) :
    let r := (sqrt L-sqrt μ)/(sqrt L+sqrt μ)
    NormalLower (Fin (n+1)) μ L 0 ((r^n+(r^n)⁻¹)/2) n := by
  intro r
  let x := node μ L n
  let w := weight x
  let z := fun i => (x i:ℂ)
  let t := fun i => (w i:ℂ)
  have p : 0<r := div_pos (sub_pos.mpr (sqrt_lt_sqrt hm.le hg)) (by positivity)
  have total : ∑ i,t i=1 := by
    have h := interpolation (node_mono hg n) (1:ℝ[X]) (by simp)
    simp only [eval_one,mul_one] at h
    dsimp only [t,w,x]
    exact_mod_cast h.symm
  have atoms (j : ℕ) (hj : 0<j) (hjT : j≤n) : ∑ i,t i*z i^j=0 := by
    have h := interpolation (node_mono hg n) (X^j) (by simpa using hjT)
    simp only [eval_pow,eval_X,zero_pow hj.ne'] at h
    dsimp only [t,z,w,x]
    exact_mod_cast h.symm
  have cost : ∑ i, ‖t i‖ ≤ (r^n+(r^n)⁻¹)/2 := by
    simpa [t,w,x,Real.norm_eq_abs] using (node_weights_cost hm hg n).le
  obtain ⟨hv,hard⟩ := normal_span_lower z t n _ (by positivity) total atoms cost
  exact ⟨diagonal z,0,diagonal z,start t,diag_symmetric x,diag_normal z,
    diag_curvature x (fun i => (node_limits hg n i).1) (fun i => (node_limits hg n i).2),
    by simp,by simp,hv,hard⟩

/-- The optimal squared finite-budget guarantee is actually achieved by the
Chebyshev policy in the noiseless fixed and changing span games. -/
theorem sharp_noiseless_span {μ L : ℝ} (hm : 0<μ) (hg : μ<L) (n : ℕ) :
    let r := (sqrt L-sqrt μ)/(sqrt L+sqrt μ)
    let k := 2*r^n/(1+r^(2*n))
    IsLeast (fixedGuarantees n μ L 0) (k^2) ∧ IsLeast (changingGuarantees n μ L 0) (k^2) := by
  intro r k
  have hr : 0<r := div_pos (sub_pos.mpr (sqrt_lt_sqrt hm.le hg)) (by positivity)
  have pp : 0<r^n := pow_pos hr _
  have eq : ((r^n+(r^n)⁻¹)/2)⁻¹=k := by
    dsimp only [k]
    rw [Nat.mul_comm 2 n,pow_mul]
    field_simp
    ring
  have lo := lower_game_of_normal (show (0:ℝ)≤0 from le_rfl) (sharp_witness hm hg n)
  change (∀ a∈fixedGuarantees n μ L 0, ((r^n+(r^n)⁻¹)/2)⁻¹^2≤a) ∧
    (∀ a∈changingGuarantees n μ L 0, ((r^n+(r^n)⁻¹)/2)⁻¹^2≤a) at lo
  rw [eq] at lo
  have up := ICML.PlateauChebyshev.sharp_upper hm hg n
  exact ⟨⟨up.1,lo.1⟩,⟨up.2,lo.2⟩⟩

end ICML.NoiselessExact

namespace ICML.Paper
open FiniteHorizon.Dynamic Real

/-- Noiseless finite-horizon values for the SDP and all nine original
games, including equal curvature and zero budget. -/
theorem noiseless_finite_horizon (T : ℕ) {μ L : ℝ} (hm : 0<μ) (hg : μ≤L) :
    let r := (sqrt L-sqrt μ)/(sqrt L+sqrt μ)
    let k := 2*r^T/(1+r^(2*T))
    IsGreatest (primalValues T μ L 0) (k^2) ∧
      sInf (freeFixedGuarantees T μ L 0)=k^2 ∧ sInf (freeChangingGuarantees T μ L 0)=k^2 ∧
      sInf (fixedGuarantees T μ L 0)=k^2 ∧ sInf (changingGuarantees T μ L 0)=k^2 ∧
      sInf (conditionalSpanGuarantees T μ L 0)=k^2 ∧ sInf (seededSpanGuarantees T μ L 0)=k^2 ∧
      sInf (randomFreeFixed T μ L 0)=k^2 ∧ sInf (randomFreeChanging T μ L 0)=k^2 ∧
      sInf (randomFreeConditional T μ L 0)=k^2 ∧
      ∀ target prob : ℝ, 0≤target → 0<prob → randomFreeSuccess T μ L 0 target prob → k^2≤target := by
  intro r k
  obtain ⟨h,maxh,a,b,c,d,e,f,g,i,j,m⟩ := finite_horizon_all_curvatures T hm hg (δ:=0) le_rfl zero_le_one
  have opt : h=k^2 := by
    rcases hg.eq_or_lt with rfl | strict
    · have he := (equal_curvature_games T hm (δ:=0) le_rfl zero_le_one).2.2.2.2.1
      rw [d] at he
      rw [he]
      cases T <;> norm_num [k,r]
    · exact d.symm.trans (ICML.NoiselessExact.sharp_noiseless_span hm strict T).2.csInf_eq
  rw [←opt]
  exact ⟨maxh,a,b,c,d,e,f,g,i,j,m⟩

/-- The unsquared minimax distance in the normalization of the manuscript. -/
theorem noiseless_exact_distance (T : ℕ) {μ L : ℝ} (hm : 0<μ) (hg : μ≤L) :
    let r := (sqrt L-sqrt μ)/(sqrt L+sqrt μ)
    sqrt (sInf (changingGuarantees T μ L 0))=2*r^T/(1+r^(2*T)) := by
  intro r
  have hr : 0≤r := div_nonneg (sub_nonneg.mpr (sqrt_le_sqrt hg)) (by positivity)
  have val := (noiseless_finite_horizon T hm hg).2.2.2.2.1
  change sInf (changingGuarantees T μ L 0)=(2*r^T/(1+r^(2*T)))^2 at val
  rw [val,sqrt_sq (by positivity)]

#print axioms noiseless_finite_horizon
#print axioms noiseless_exact_distance
end ICML.Paper
