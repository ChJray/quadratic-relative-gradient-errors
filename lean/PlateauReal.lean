import Plateau
import PlateauCertificate
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Realification in a genuine finite-dimensional real inner product space. -/
noncomputable section
namespace ICML.PlateauReal
open scoped BigOperators
open ICML.PlateauShear ICML.PlateauCertificate
variable {ι : Type*} [Fintype ι]

abbrev Space (ι : Type*) := EuclideanSpace ℂ (Option ι)

/-- Splitting off the anchor is only a coordinate representation. -/
def pack : Block ι ≃ₗ[ℂ] Space ι where
  toFun x := WithLp.toLp 2 (fun j => j.elim x.1 x.2)
  invFun X := (X none, fun i => X (some i))
  left_inv _ := rfl
  right_inv X := by ext j; cases j <;> rfl
  map_add' x y := by ext j; cases j <;> rfl
  map_smul' r x := by ext j; cases j <;> rfl

theorem norm_pack (x : Block ι) : ‖pack x‖^2 = ‖x.1‖^2 + ∑ i, ‖x.2 i‖^2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_option]
  rfl

theorem inner_start (a : ℝ) (u : ι → ℝ) (x : Block ι) :
    inner ℝ (pack (start a u)) (pack x) = (probe a u x).re := by
  rw [PiLp.inner_apply, Fintype.sum_option]
  simp [pack, Complex.inner, start, probe, Complex.mul_re, mul_comm]

/-- A linear map with only one possible off-diagonal row. -/
def triangular (a : ℂ) (b c : ι → ℂ) : Block ι →ₗ[ℂ] Block ι where
  toFun x := (a*x.1 + row c x.2, fun i => b i * x.2 i)
  map_add' x y := by
    apply Prod.ext
    · dsimp [row]
      simp only [mul_add, Finset.sum_add_distrib]
      ring
    · funext i
      exact mul_add _ _ _
  map_smul' r x := by
    apply Prod.ext
    · change a*(r*x.1) + ∑ i, c i*(r*x.2 i) = r * (a*x.1 + ∑ i, c i*x.2 i)
      simp only [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · apply Finset.sum_congr rfl
        intro i _
        ring
    · funext i
      change b i*(r*x.2 i) = r*(b i*x.2 i)
      ring

def shearMap (c : ι → ℂ) : Block ι →ₗ[ℂ] Block ι := triangular 1 1 c
def diagMap (a : ℂ) (b : ι → ℂ) : Block ι →ₗ[ℂ] Block ι := triangular a b 0

@[simp] theorem shearMap_apply (c : ι → ℂ) (x : Block ι) : shearMap c x = shear c x := by
  simp [shearMap, triangular, shear]
@[simp] theorem diagMap_apply (a : ℂ) (b : ι → ℂ) (x : Block ι) : diagMap a b x = diagonal a b x := by
  simp [diagMap, triangular, diagonal, row]

def operatorMap (m : ℂ) (z c : ι → ℂ) : Block ι →ₗ[ℂ] Block ι :=
  (shearMap c).comp ((diagMap m z).comp (shearMap (-c)))
@[simp] theorem operatorMap_apply (m : ℂ) (z c : ι → ℂ) (x : Block ι) :
    operatorMap m z c x = operator m z c x := by simp [operatorMap, operator]

def realMap (f : Block ι →ₗ[ℂ] Block ι) : Space ι →ₗ[ℝ] Space ι :=
  (pack.toLinearMap.comp (f.comp pack.symm.toLinearMap)).restrictScalars ℝ

@[simp] theorem realMap_pack (f : Block ι →ₗ[ℂ] Block ι) (x : Block ι) :
    realMap f (pack x) = pack (f x) := by simp [realMap]

theorem realMap_power (f : Block ι →ₗ[ℂ] Block ι) (x : Block ι) (j : ℕ) :
    (realMap f ^ j) (pack x) = pack (f^[j] x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply, ih, realMap_pack, Function.iterate_succ_apply']

def hessian (m : ℝ) (lam : ι → ℝ) : Space ι →ₗ[ℝ] Space ι :=
  realMap (diagMap m (fun i => (lam i : ℂ)))

theorem hessian_coord (m : ℝ) (lam : ι → ℝ) (X : Space ι) (j : Option ι) :
    hessian m lam X j = j.elim m lam • X j := by
  cases j <;> simp [hessian, realMap, pack, diagonal, Complex.real_smul]

theorem hessian_symmetric (m : ℝ) (lam : ι → ℝ) (X Y : Space ι) :
    inner ℝ X (hessian m lam Y) = inner ℝ (hessian m lam X) Y := by
  simp only [PiLp.inner_apply, hessian_coord, inner_smul_right, real_inner_smul_left]

theorem hessian_bounds (m : ℝ) (lam : ι → ℝ) (hm : m ≤ 1)
    (lo : ∀ i, m ≤ lam i) (hi : ∀ i, lam i ≤ 1) (X : Space ι) :
    m * ‖X‖^2 ≤ inner ℝ X (hessian m lam X) ∧
      inner ℝ X (hessian m lam X) ≤ ‖X‖^2 := by
  simp only [PiLp.inner_apply, hessian_coord, inner_smul_right, real_inner_self_eq_norm_sq,
    EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  constructor
  · apply Finset.sum_le_sum
    intro j _
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    cases j with
    | none => exact le_rfl
    | some i => exact lo i
  · apply Finset.sum_le_sum
    intro j _
    apply mul_le_of_le_one_left (sq_nonneg _)
    cases j with
    | none => exact hm
    | some i => exact hi i

/-- One real finite-dimensional lower-bound instance for all adaptive span methods. -/
def HasFixedPlateau (ι : Type*) [Fintype ι] (m δ : ℝ) (T : ℕ) : Prop :=
    ∃ (A E B : Space ι →ₗ[ℝ] Space ι) (v : Space ι) (ρ : ℝ),
      ‖v‖ = 1 ∧ (∀ X Y, inner ℝ X (A Y) = inner ℝ (A X) Y) ∧
      (∀ X, m*‖X‖^2 ≤ inner ℝ X (A X) ∧ inner ℝ X (A X) ≤ ‖X‖^2) ∧
      (∀ X, B X = A X + E (A X)) ∧ 0 ≤ ρ ∧ ρ < δ^2 ∧ (∀ X, ‖E X‖^2 ≤ ρ*‖X‖^2) ∧
      (∀ j, 0 < j → j ≤ T → inner ℝ v ((B^j) v) = 0) ∧
      ∀ (q d : ℕ → Space ι), (∀ i < T, q i ∈ ICML.Plateau.replies d i) →
        (∀ i < T, d i = B (v + q i)) → ∀ out ∈ ICML.Plateau.replies d T, 1 ≤ ‖v + out‖

/-- A scalar certificate produces one fixed real finite-dimensional quadratic
and oracle. Every adaptive span transcript on that same oracle stagnates. -/
theorem real_witness
    (m δ C : ℝ) (lam : ι → ℝ) (z t : ι → ℂ) (T : ℕ)
    (hm : 0 < m) (hm1 : m ≤ 1) (hδ : 0 < δ)
    (lo : ∀ i, m ≤ lam i) (hi : ∀ i, lam i ≤ 1)
    (near : ∀ i, ‖z i - m‖ ≤ C * lam i)
    (margin : ∀ i, 0 < δ^2 - ‖diagError lam z i‖^2)
    (small : ∑ i, ‖t i‖ ≤ 1/2) (mass : ∑ i, t i = 0)
    (atoms : ∀ j, 0 < j → j ≤ T → (m:ℂ)^j + ∑ i, t i * z i^j = 0)
    (variation : 8*C^2 * (∑ i, ‖t i‖ / (δ^2 - ‖diagError lam z i‖^2)) < 1) :
    HasFixedPlateau ι m δ T := by
  have pos (i : ι) := lt_of_lt_of_le hm (lo i)
  obtain ⟨mom, ρ, hρ, hρδ, eb⟩ :=
    finite_atom_witness m δ C lam z t T hδ pos near margin small mass atoms variation
  let A := hessian m lam
  let e := triangular (0:ℂ) (diagError lam z) (topError m lam z t)
  let E := realMap e
  let b := operatorMap (m:ℂ) z (coupling t)
  let B := realMap b
  let u := start (anchor t) (atomVec t)
  let v := pack u
  have unit : ‖v‖ = 1 := by
    have hi := norm_pack u
    simp only [u, start, Complex.norm_real, Real.norm_eq_abs, sq_abs] at hi
    rw [atom_normal t (by linarith)] at hi
    nlinarith [norm_nonneg v, show ‖v‖^2 = 1 from hi]
  have realMom (j : ℕ) (hj : 0 < j) (hjT : j ≤ T) : inner ℝ v ((B^j) v) = 0 := by
    change inner ℝ (pack u) ((realMap b ^ j) (pack u)) = 0
    rw [realMap_power]
    change (inner ℝ (pack (start (anchor t) (atomVec t)))
      (pack ((operatorMap (m:ℂ) z (coupling t))^[j] u))) = 0
    rw [inner_start]
    have hf : (operatorMap (m:ℂ) z (coupling t) : Block ι → Block ι) =
      operator (m:ℂ) z (coupling t) := funext (fun x => operatorMap_apply _ _ _ x)
    rw [hf, mom j hj hjT]
    rfl
  refine ⟨A,E,B,v,ρ,unit,hessian_symmetric m lam,hessian_bounds m lam hm1 lo hi,
    ?_,hρ,hρδ,?_,realMom,?_⟩
  · intro X
    obtain ⟨x,rfl⟩ := pack.surjective X
    dsimp only [B, A, E, b, hessian]
    rw [realMap_pack, realMap_pack, realMap_pack, ← map_add, operatorMap_apply, diagMap_apply]
    apply congrArg pack
    simpa [e, triangular] using relative_factorization m lam z t pos x
  · intro X
    obtain ⟨x,rfl⟩ := pack.surjective X
    change ‖realMap e (pack x)‖^2 ≤ ρ * ‖pack x‖^2
    rw [realMap_pack, norm_pack, norm_pack]
    simpa [e, triangular] using eb x.1 x.2
  · intro q d hq hd out hout
    simpa only [unit] using ICML.Plateau.adaptive_span_distance B v q d T hq hd realMom hout

end ICML.PlateauReal
