import ResolventFilter
import ResolventHull
import ResolventRay
import Mathlib.Algebra.Polynomial.Degree.Operations

namespace QuadraticRate
open Polynomial
open scoped InnerProductSpace
noncomputable section

/-- The coefficients of the normalized polynomial precede all instance quantifiers. -/
def FixedPolynomialCap (T : ℕ) (μ L δ c : ℝ) : Prop :=
  ∃ p : ℝ[X], p.eval 0 = 1 ∧ p.natDegree ≤ T ∧
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      (A E : Module.End ℝ V), A.IsSymmetric →
      (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) →
      (∀ x, ‖E x‖ ≤ δ*‖x‖) → ∀ v,
        ‖(aeval ((LinearMap.id+E).comp A) p) v‖ ≤ c*‖v‖

theorem cap_mono {T : ℕ} {μ L δ c b : ℝ} (h : FixedPolynomialCap T μ L δ c) (hb : c≤b) :
    FixedPolynomialCap T μ L δ b := by
  obtain ⟨p,p0,pd,hp⟩ := h
  exact ⟨p,p0,pd, fun V _ _ _ A E s m e x => (hp V A E s m e x).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg x))⟩

theorem cap_anchor (T : ℕ) (μ L δ : ℝ) : FixedPolynomialCap T μ L δ 1 := by
  refine ⟨1, by simp, by simp, ?_⟩
  intros; simp

theorem cap_min {T : ℕ} {μ L δ c : ℝ} (h : FixedPolynomialCap T μ L δ c) :
    FixedPolynomialCap T μ L δ (min 1 c) := by
  rcases le_total 1 c with h1|h1
  · simpa [min_eq_left h1] using cap_anchor T μ L δ
  · simpa [min_eq_right h1] using h

/-- Operator input from the classical convex-domain Faber theorem, in its real
energy-matrix specialization. Only its factor-two bound is posited. -/
def EnergyFaber (F : ℝ[X]) (μ L δ : ℝ) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (A E : Module.End ℝ V) (J : V ≃ₗ[ℝ] V) (C : Module.End ℝ V),
    A.IsSymmetric → (∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2) →
    (∀ x, ‖E x‖ ≤ δ*‖x‖) → J.toLinearMap.IsSymmetric → (∀ x, J (J x) = A x) →
    (∀ x, C (J x) = J (A x + E (A x))) → ∀ x, ‖(aeval C F) x‖ ≤ 2*‖x‖

theorem large_candidate {μ L δ s : ℝ} (hm : 0<μ) (hd : δ<1) (hs : 0<s)
    (m n : ℕ) (F H : ℝ[X]) (df : F.natDegree ≤ m) (dh : H.natDegree ≤ n)
    (hF : EnergyFaber F μ L δ) (hH : EnergyFaber H μ L δ)
    (hgap : |F.eval 0| < |F.eval (-s)|) (hn0 : H.eval 0 ≠ 0) :
    FixedPolynomialCap (m-1+n) μ L δ
      (Real.sqrt (s/(4*μ*(1-δ))) * (2*(1+2/|F.eval (-s)|)) /
       (|1-F.eval 0/F.eval (-s)| * |H.eval 0|)) := by
  let f := F.eval (-s)
  have hf : f ≠ 0 := abs_pos.mp ((abs_nonneg _).trans_lt hgap)
  obtain ⟨Q,hQ⟩ := filter_exists F s hf
  have qe : Q.eval 0 = 1-F.eval 0/f := by
    have a := congrArg (fun p : ℝ[X] => p.eval 0) hQ
    simp only [eval_mul,eval_add,eval_X,eval_C,zero_add,eval_sub,eval_one] at a
    have := mul_left_cancel₀ hs.ne' a
    simpa [f,div_eq_inv_mul] using this
  have q0 : Q.eval 0 ≠ 0 := by
    rw [qe]; intro h
    have v : F.eval 0/f=1 := by linarith
    have he := (div_eq_one_iff_eq hf).mp v
    exact (ne_of_lt hgap) (congrArg abs he)
  have Qnz : Q≠0 := by rintro rfl; simp at q0
  have dg : Q.natDegree ≤ m-1 := by
    have hj := congrArg natDegree hQ
    rw [natDegree_mul (X_add_C_ne_zero s) Qnz, natDegree_X_add_C] at hj
    have hbound : (Polynomial.C s * (1 - Polynomial.C (F.eval (-s))⁻¹ * F)).natDegree ≤ m := by
      apply (natDegree_C_mul_le s _).trans
      apply (natDegree_sub_le _ _).trans
      apply max_le
      · simp
      · exact (natDegree_C_mul_le _ _).trans df
    omega
  let p := Q*H
  let g := (1-Polynomial.C f⁻¹*F)*H
  have rel : (X+Polynomial.C s)*p = Polynomial.C s*g := by
    dsimp only [p,g,f]; rw [← mul_assoc, hQ, mul_assoc]
  have p0 : p.eval 0≠0 := by simpa [p] using mul_ne_zero q0 hn0
  refine ⟨Polynomial.C (p.eval 0)⁻¹*p, by simp [p0], ?_,?_⟩
  · exact (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans (Nat.add_le_add dg dh))
  intro V _ _ _ A E sa sp err x
  obtain ⟨J,C,hJ,jsq,sim,bound⟩ := polynomial_resolvent_filter A E hm hd hs sa (fun u => (sp u).1) err
  have hfaber := hF V A E J C sa sp err hJ jsq sim
  have hother := hH V A E J C sa sp err hJ jsq sim
  let k := 2*(1+2/|f|)
  have hk : 0≤k := by dsimp [k]; positivity
  have hg (y : V) : ‖(aeval C g) y‖ ≤ k*‖y‖ := by
    let v := (aeval C H) y
    change ‖(aeval C ((1-Polynomial.C f⁻¹*F)*H)) y‖ ≤ _
    simp only [map_mul, map_sub,map_one,Module.End.mul_apply,LinearMap.sub_apply,
      Module.End.one_apply,aeval_C,Module.algebraMap_end_apply]
    change ‖v - f⁻¹ • (aeval C F) v‖ ≤ _
    have htri := norm_sub_le v (f⁻¹ • (aeval C F) v)
    rw [norm_smul,Real.norm_eq_abs,abs_inv] at htri
    have hmul := mul_le_mul_of_nonneg_left (hfaber v) (inv_nonneg.mpr (abs_nonneg f))
    have hv := hother y
    change ‖v‖ ≤ _ at hv
    have hcomb := mul_le_mul_of_nonneg_left hv (show 0≤1+2/|f| by positivity)
    dsimp [k]; simp only [div_eq_mul_inv] at hcomb ⊢
    linarith only [htri,hmul,hcomb]
  have hbase := bound p g k hk rel hg x
  let t := s/(4*μ*(1-δ))
  have ht : 0≤t := div_nonneg hs.le (mul_nonneg (by positivity) (sub_nonneg.mpr hd.le))
  have hnorm : ‖(aeval ((LinearMap.id+E).comp A) p) x‖ ≤ Real.sqrt t*k*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    simpa only [mul_pow,Real.sq_sqrt ht,t] using hbase
  rw [map_mul,aeval_C,Module.End.mul_apply,Module.algebraMap_end_apply,norm_smul,
    Real.norm_eq_abs,abs_inv]
  have hnorm' := mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (abs_nonneg (p.eval 0)))
  simpa only [p,eval_mul,abs_mul,qe,t,k,f,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using hnorm'

/-- The unfiltered candidate uses the ordinary energy similarity only. -/
theorem small_candidate {μ L δ : ℝ} (hm : 0<μ) (hL : 0≤L)
    (T : ℕ) (F : ℝ[X]) (df : F.natDegree ≤ T)
    (hF : EnergyFaber F μ L δ) (hf : F.eval 0≠0) :
    FixedPolynomialCap T μ L δ (2*Real.sqrt (L/μ)/|F.eval 0|) := by
  refine ⟨Polynomial.C (F.eval 0)⁻¹*F, by simp [hf], (natDegree_C_mul_le _ _).trans df, ?_⟩
  intro V _ _ _ A E sa sp err x
  obtain ⟨J,hJ,jsq,low⟩ := energy_coordinates A μ hm sa (fun u => (sp u).1)
  let B := (LinearMap.id+E).comp A
  let C := J.toLinearMap.comp ((LinearMap.id+E).comp J.toLinearMap)
  have sim (u : V) : C (J u)=J (A u+E (A u)) := by
    change J (J (J u)+E (J (J u)))=_
    rw [jsq]
  have Fcap := hF V A E J C sa sp err hJ jsq sim (J x)
  have hu : ‖J x‖^2 ≤ L*‖x‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪J.toLinearMap x,J x⟫_ℝ ≤ _
    rw [hJ x (J x)]
    change ⟪x,J (J x)⟫_ℝ ≤ _
    rw [jsq]
    exact (sp x).2
  have le := low ((aeval B F) x)
  rw [apply_intertwined J B C sim F x] at le
  have hsq := le.trans (pow_le_pow_left₀ (norm_nonneg _) Fcap 2)
  have hs : 0≤L/μ := div_nonneg hL hm.le
  have hnorm : ‖(aeval B F) x‖ ≤ 2*Real.sqrt (L/μ)*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    simp only [mul_pow,Real.sq_sqrt hs]
    apply le_of_mul_le_mul_left (a := μ) _ hm
    calc
      _ ≤ 4*‖J x‖^2 := by nlinarith only [hsq]
      _ ≤ 4*(L*‖x‖^2) := by linarith only [hu]
      _ = _ := by field_simp; ring
  rw [map_mul,aeval_C,Module.End.mul_apply,Module.algebraMap_end_apply,norm_smul,
    Real.norm_eq_abs,abs_inv]
  simpa only [B,div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm] using
    mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr (abs_nonneg (F.eval 0)))

end
end QuadraticRate
