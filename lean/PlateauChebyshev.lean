import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import DynamicSpectral
import PolynomialPolicy

/-! The normalized Chebyshev residual on [μ,L], including the legal finite
horizon guarantee at zero relative error. -/
noncomputable section
namespace ICML.PlateauChebyshev
open Polynomial Polynomial.Chebyshev FiniteHorizon.Dynamic
open scoped InnerProductSpace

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

/-- The exact uniform Chebyshev upper factor; in particular it is at most
twice the T-th power of the classical interval contraction factor. -/
theorem scalar_residual {μ L : ℝ} (hm : 0<μ) (hg : μ<L) (n : ℕ) :
    let r := (Real.sqrt L-Real.sqrt μ)/(Real.sqrt L+Real.sqrt μ)
    ∃ P : ℝ[X], P.natDegree ≤ n ∧ P.eval 0 = 1 ∧
      ∀ x, μ≤x → x≤L → |P.eval x| ≤ 2*r^n/(1+r^(2*n)) := by
  let d := Real.sqrt L
  let a := Real.sqrt μ
  let r := (d-a)/(d+a)
  change ∃ P : ℝ[X], P.natDegree ≤ n ∧ P.eval 0 = 1 ∧
    ∀ x, μ≤x → x≤L → |P.eval x| ≤ 2*r^n/(1+r^(2*n))
  have ha : 0<a := Real.sqrt_pos.mpr hm
  have hda : a<d := Real.sqrt_lt_sqrt hm.le hg
  have hs : 0<d+a := by linarith
  have hsub : 0<d-a := sub_pos.mpr hda
  have hr : 0<r := div_pos hsub hs
  have hμ : a^2=μ := Real.sq_sqrt hm.le
  have hL : d^2=L := Real.sq_sqrt (hm.le.trans hg.le)
  have hd : 0<L-μ := sub_pos.mpr hg
  let l : ℝ[X] := C ((L-μ)⁻¹)*(C (L+μ)-C 2*X)
  have l_eval (x : ℝ) : l.eval x=(L+μ-2*x)/(L-μ) := by simp [l,div_eq_inv_mul]
  have l_deg : l.natDegree≤1 := by
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    apply (natDegree_sub_le ..).trans
    apply max_le
    · simp
    · exact natDegree_mul_le.trans (by simp)
  have l_zero : l.eval 0 = (r+r⁻¹)/2 := by
    rw [l_eval,←hL,←hμ]
    have dd : d^2-a^2 ≠ 0 := by rw [hL,hμ]; exact hd.ne'
    dsimp [r]
    field_simp [hs.ne',hsub.ne',dd]
    ring
  let den := (r^n+(r^n)⁻¹)/2
  have den_pos : 0<den := by dsimp [den]; positivity
  let P := C den⁻¹*((T ℝ (n:ℤ)).comp l)
  have dege : P.natDegree ≤ n := by
    apply natDegree_mul_le.trans
    rw [natDegree_C,zero_add]
    exact natDegree_comp_le.trans ((Nat.mul_le_mul (degree_bound n) l_deg).trans (by simp))
  have peval (x : ℝ) : P.eval x = ((T ℝ (n:ℤ)).eval (l.eval x))/den := by
    simp [P,eval_comp,div_eq_inv_mul]
  refine ⟨P,dege,?_,?_⟩
  · rw [peval,l_zero,outside hr,div_self den_pos.ne']
  · intro x hx hy
    have lower : -1≤l.eval x := by rw [l_eval, le_div_iff₀ hd]; linarith
    have upper : l.eval x≤1 := by rw [l_eval, div_le_iff₀ hd]; linarith
    have b : |(T ℝ (n:ℤ)).eval (l.eval x)| ≤ 1 := by
      rw [← Real.cos_arccos lower upper,T_real_cos]
      exact abs_le.mpr ⟨Real.neg_one_le_cos _,Real.cos_le_one _⟩
    rw [peval,abs_div,abs_of_pos den_pos]
    have de : 1/den = 2*r^n/(1+r^(2*n)) := by
      rw [Nat.mul_comm 2 n,pow_mul]
      dsimp [den]
      have pp : 0<r^n := pow_pos hr _
      field_simp
      ring
    exact (div_le_div_of_nonneg_right b den_pos.le).trans_eq de

/-- Transform a pointwise polynomial estimate on the curvature interval to
an operator estimate in every finite-dimensional real inner-product space. -/
theorem selfadjoint_residual {U : Type} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] (A : Module.End ℝ U) (hA : A.IsSymmetric)
    {μ L k : ℝ} (hq : ∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2)
    (P : ℝ[X]) (hk : 0≤k) (hP : ∀ x, μ≤x → x≤L → |P.eval x|≤k)
    (v : U) : ‖(aeval A P) v‖ ≤ k*‖v‖ := by
  let n := Module.finrank ℝ U
  let b := hA.eigenvectorBasis (n:=n) rfl
  let lam := hA.eigenvalues (n:=n) rfl
  let g := fun i : Fin n => innerₗ U (b i)
  have heig : ∀ i, A (b i) = lam i • b i := hA.apply_eigenvectorBasis rfl
  have eig_bounds (i : Fin n) : μ≤lam i ∧ lam i≤L := by
    have q := hq (b i)
    rw [heig,real_inner_smul_right,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one] at q
    simpa using q
  have hdiag (i : Fin n) (x : U) : g i (A x) = lam i*g i x := by
    change ⟪b i,A x⟫_ℝ=lam i*⟪b i,x⟫_ℝ
    rw [←hA,heig,real_inner_smul_left]
  have hp (i : Fin n) (n : ℕ) : g i ((A^n) v) = (lam i)^n*g i v := by
    induction n with
    | zero => simp
    | succ n hn => rw [pow_succ' A,Module.End.mul_apply,hdiag,hn,pow_succ]; ring
  have poly (i : Fin n) : g i ((aeval A P) v) = P.eval (lam i)*g i v := by
    rw [aeval_eq_sum_range' (Nat.lt_succ_self P.natDegree),LinearMap.sum_apply,
      map_sum,eval_eq_sum_range' (Nat.lt_succ_self P.natDegree),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [LinearMap.smul_apply,map_smul,hp]
    change _*(_*_) = _*_*_
    ring
  have parse (x : U) : (∑ i, (g i x)^2) = ‖x‖^2 := b.sum_sq_inner_right x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hk (norm_nonneg _))).mp
  rw [mul_pow,←parse v,Finset.mul_sum,←parse]
  apply Finset.sum_le_sum
  intro i _
  rw [poly,mul_pow]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [sq_abs] using
    (sq_le_sq₀ (abs_nonneg _) hk).mpr (hP _ (eig_bounds i).1 (eig_bounds i).2)

/-- Both exact-report games admit the Chebyshev rule with the sharper finite
horizon factor. -/
theorem sharp_upper {μ L : ℝ} (hm : 0<μ) (hg : μ<L) (n : ℕ) :
    let r := (Real.sqrt L-Real.sqrt μ)/(Real.sqrt L+Real.sqrt μ)
    let k := 2*r^n/(1+r^(2*n))
    k^2 ∈ fixedGuarantees n μ L 0 ∧ k^2 ∈ changingGuarantees n μ L 0 := by
  let r := (Real.sqrt L-Real.sqrt μ)/(Real.sqrt L+Real.sqrt μ)
  let k := 2*r^n/(1+r^(2*n))
  change k^2 ∈ fixedGuarantees n μ L 0 ∧ k^2 ∈ changingGuarantees n μ L 0
  have hr : 0<r := div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hm.le hg))
    (add_pos (Real.sqrt_pos.mpr (hm.trans hg)) (Real.sqrt_pos.mpr hm))
  have hk : 0≤k := by dsimp [k]; positivity
  obtain ⟨P,deg,unit,scalar⟩ := scalar_residual hm hg n
  have fixed : k^2 ∈ fixedGuarantees n μ L 0 := by
    apply ICML.PolynomialPolicy.fixed_polynomial_guarantee P deg unit
    intro U _ _ _ A E hA hq err v
    have E0 : E=0 := by
      ext x
      exact norm_eq_zero.mp (le_antisymm (by simpa using err x) (norm_nonneg _))
    simpa [E0] using selfadjoint_residual A hA hq P hk scalar v
  exact ⟨fixed,ICML.PolynomialPolicy.exact_guarantees_eq n μ L ▸ fixed⟩

end ICML.PlateauChebyshev
