import FaberRange
import Mathlib.Data.Complex.BigOperators

open scoped InnerProductSpace BigOperators ComplexConjugate
open Polynomial
namespace QuadraticRate.Complexification
noncomputable section
variable {n : ℕ}
abbrev RSpace (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev CSpace (n : ℕ) := EuclideanSpace ℂ (Fin n)

def realPart (z : CSpace n) : RSpace n := WithLp.toLp 2 (fun i => (z i).re)
def imagPart (z : CSpace n) : RSpace n := WithLp.toLp 2 (fun i => (z i).im)
def combine (x y : RSpace n) : CSpace n := WithLp.toLp 2 (fun i => ⟨x i,y i⟩)

theorem complex_inner (z w : CSpace n) :
    ⟪z,w⟫_ℂ = ⟨⟪realPart z,realPart w⟫_ℝ+⟪imagPart z,imagPart w⟫_ℝ,
      ⟪realPart z,imagPart w⟫_ℝ-⟪imagPart z,realPart w⟫_ℝ⟩ := by
  simp only [PiLp.inner_apply]
  apply Complex.ext
  · rw [Complex.re_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      change ((w i)*conj (z i)).re=(w i).re*(z i).re+(w i).im*(z i).im
      simp [Complex.mul_re]
  · rw [Complex.im_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      change ((w i)*conj (z i)).im=(w i).im*(z i).re-(w i).re*(z i).im
      simp [Complex.mul_im]; ring

theorem complex_norm_sq (z : CSpace n) : ‖z‖^2=‖realPart z‖^2+‖imagPart z‖^2 := by
  have h := congrArg Complex.re (complex_inner z z)
  change RCLike.re ⟪z,z⟫_ℂ=⟪realPart z,realPart z⟫_ℝ+⟪imagPart z,imagPart z⟫_ℝ at h
  simpa only [inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] using h

def complexifyLinear (B : Module.End ℝ (RSpace n)) : Module.End ℂ (CSpace n) where
  toFun z := combine (B (realPart z)) (B (imagPart z))
  map_add' z w := by
    rw [show realPart (z+w)=realPart z+realPart w from rfl,
      show imagPart (z+w)=imagPart z+imagPart w from rfl,map_add,map_add]
    rfl
  map_smul' a z := by
    have re : realPart (a•z)=a.re • realPart z-a.im • imagPart z := rfl
    have im : imagPart (a•z)=a.re • imagPart z+a.im • realPart z := by
      ext i
      change (a*(z i)).im=a.re*(z i).im+a.im*(z i).re
      rw [Complex.mul_im]
    rw [re,im,map_sub,map_add,map_smul,map_smul,map_smul,map_smul]
    ext i
    rfl

def complexify (B : Module.End ℝ (RSpace n)) : CSpace n →L[ℂ] CSpace n :=
  LinearMap.toContinuousLinearMap (complexifyLinear B)

theorem complexify_numerical (B : Module.End ℝ (RSpace n)) (z : CSpace n) :
    ⟪z,complexify B z⟫_ℂ=pairValue B (realPart z) (imagPart z) := complex_inner _ _

def embed : RSpace n →ₗ[ℝ] CSpace n where
  toFun x := combine x 0
  map_add' x y := by
    ext i
    change ((x i+y i : ℝ):ℂ)=(x i:ℂ)+(y i:ℂ)
    exact Complex.ofReal_add ..
  map_smul' a x := by
    ext i
    change ((a*x i : ℝ):ℂ)=(a:ℂ)*(x i:ℂ)
    exact Complex.ofReal_mul ..

theorem embed_isometric (x : RSpace n) : ‖embed x‖=‖x‖ := by
  have h := complex_norm_sq (embed x)
  have im : imagPart (embed x)=0 := rfl
  have re : realPart (embed x)=x := rfl
  rw [im,re,norm_zero,zero_pow (by decide : 2≠0),add_zero] at h
  nlinarith only [h,norm_nonneg (embed x),norm_nonneg x]

theorem complexify_embed (B : Module.End ℝ (RSpace n)) (x : RSpace n) :
    complexify B (embed x)=embed (B x) := by
  change combine (B x) (B 0)=combine (B x) 0
  rw [map_zero]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {Z : Type} [NormedAddCommGroup Z] [InnerProductSpace ℂ Z]
/-- Polynomial evaluation commutes with a real embedding that intertwines the
real operator and a complex operator. -/
theorem polynomial_intertwines (j : V→ₗ[ℝ] Z) (C : Module.End ℝ V) (A : Z→L[ℂ]Z)
    (hj : ∀ x, A (j x)=j (C x)) (P : ℝ[X]) (x : V) :
    (aeval A (P.map (algebraMap ℝ ℂ))) (j x)=j ((aeval C P) x) := by
  induction P using Polynomial.induction_on generalizing x with
  | C a =>
    rw [Polynomial.map_C,aeval_C,aeval_C]
    change (a:ℂ) • j x = j (a • x)
    rw [map_smul]
    exact Complex.coe_smul a _
  | add P Q ih ih' =>
    simp only [Polynomial.map_add,map_add,ContinuousLinearMap.add_apply,LinearMap.add_apply]
    rw [ih,ih']
  | monomial n a ih =>
    rw [pow_succ,←mul_assoc,Polynomial.map_mul,Polynomial.map_X,map_mul,map_mul,aeval_X,aeval_X]
    change (aeval A ((Polynomial.C a * X^n).map (algebraMap ℝ ℂ))) (A (j x))=j ((aeval C (Polynomial.C a * X^n)) (C x))
    rw [hj]
    exact ih _

/-- An operator inequality on finite complex Hilbert spaces transfers to the
actual finite real-space Faber bound used in the upper algorithm. -/
theorem convexFaberBound_of_complex (K : Set ℂ) (F : ℝ[X])
    (HB : ∀ (Z : Type) [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
      (A : Z→L[ℂ]Z), (∀ z, ‖z‖=1 → ⟪z,A z⟫_ℂ∈K) →
        ‖aeval A (F.map (algebraMap ℝ ℂ))‖ ≤ 2) : ConvexFaberBound K F := by
  intro E _ _ _ C range x
  let n := Module.finrank ℝ E
  let U := (stdOrthonormalBasis ℝ E).repr
  let B : Module.End ℝ (RSpace n) := U.toLinearEquiv.toLinearMap.comp
    (C.comp U.symm.toLinearEquiv.toLinearMap)
  let A := complexify B
  let j := embed.comp U.toLinearEquiv.toLinearMap
  have cj (x : E) : A (j x)=j (C x) := by
    change complexify B (embed (U x)) = embed (U (C x))
    rw [complexify_embed]
    change embed (U (C (U.symm (U x))))=_
    rw [U.symm_apply_apply]
  have iso (x : E) : ‖j x‖=‖x‖ := (embed_isometric (U x)).trans (U.norm_map x)
  have innerB (u v : RSpace n) : ⟪u,B v⟫_ℝ=⟪U.symm u,C (U.symm v)⟫_ℝ := by
    apply (U.symm.inner_map_map u (B v)).symm.trans
    rw [show U.symm (B v)=C (U.symm v) from U.symm_apply_apply _]
  have inK (z : CSpace n) (hz : ‖z‖=1) : ⟪z,A z⟫_ℂ∈K := by
    rw [show ⟪z,A z⟫_ℂ=pairValue B (realPart z) (imagPart z) from complexify_numerical B z]
    have unit := complex_norm_sq z
    rw [hz,one_pow] at unit
    have h := range (U.symm (realPart z)) (U.symm (imagPart z)) (by simpa only [U.symm.norm_map] using unit.symm)
    simpa only [pairValue,innerB] using h
  have bound := HB (CSpace n) A inK
  have h := (aeval A (F.map (algebraMap ℝ ℂ))).le_opNorm (j x)
  rw [polynomial_intertwines j C A cj,iso,iso] at h
  exact h.trans (mul_le_mul_of_nonneg_right bound (norm_nonneg _))

end
end QuadraticRate.Complexification
