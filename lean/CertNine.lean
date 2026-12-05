import CertPrimal256
import CertSpan

namespace ICML.Cert.K256
open FiniteHorizon.Dynamic ICML.Cert.Primal ICML.Plateau
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
private def unitCol (n j : ℕ) (i : Fin n) : ℝ := if i.val=j then 1 else 0

private theorem cols (j : ℕ) (hj : j<9) :
    primal256.S (unitCol 9 j)=unitCol 10 j ∧
    primal256.M (unitCol 9 j)=unitCol 10 (j+1) ∧
    primal256.b (unitCol 10 (j+1))=0 := by
  refine ⟨?_,?_,?_⟩
  · funext i
    refine Fin.lastCases ?_ (fun k => ?_) i
    · change Fin.snoc (α:=fun _ : Fin 10 => ℝ) (unitCol 9 j) 0 (Fin.last 9)=_
      rw [Fin.snoc_last]
      simp [unitCol,show 9≠j by omega]
    · change Fin.snoc (α:=fun _ : Fin 10 => ℝ) (unitCol 9 j) 0 k.castSucc=_
      simp [unitCol]
  · funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · change Fin.cons (α:=fun _ : Fin 10 => ℝ) 0 (unitCol 9 j) 0=_
      simp [unitCol]
    · change Fin.cons (α:=fun _ : Fin 10 => ℝ) 0 (unitCol 9 j) k.succ=_
      simp [unitCol]
  · change (if (0:ℕ)=j+1 then (1:ℝ) else 0)=0
    simp

/-- A single fixed, admissible real quadratic of dimension 20 obstructs all
nine-query history-dependent span methods. Returning the anchor attains 1. -/
theorem nine_calls_stagnate :
    let V := EuclideanSpace ℝ (Fin 10 ⊕ Fin 10)
    ∃ (A E : Module.End ℝ V) (v : V),
      (∀ x y, inner ℝ (A x) y=inner ℝ x (A y)) ∧
      (∀ x, (1/256:ℝ)*‖x‖^2 ≤ inner ℝ x (A x) ∧ inner ℝ x (A x)≤‖x‖^2) ∧
      (∀ x, ‖E x‖≤(1/2:ℝ)*‖x‖) ∧ ‖v‖=1 ∧
      ∀ T ≤ 9, ∀ (q d : ℕ → V), (∀ i<T, q i ∈ replies d i) →
        (∀ i<T, d i=(A+E.comp A) (v+q i)) →
        IsLeast {b : ℝ | ∃ x ∈ replies d T, b=‖v+x‖} 1 := by
  have he : unitCol 10 0=primal256.e₀ := by
    funext i
    change (if i.val=0 then (1:ℝ) else 0)= (Pi.single (0:Fin 10) (1:ℝ) : Fin 10 → ℝ) i
    rw [Pi.single_apply]
    by_cases h : i=0
    · simp [h]
    · have h' : i.val≠0 := fun e => h (Fin.ext e)
      simp [h, h']
  obtain ⟨A,E,v,sa,sp,er,hv,hp⟩ := fixed_polynomial_obstruction
    primal256 (1/256) 1 (1/2) 1 9 (unitCol 10) (unitCol 9)
    (by norm_num) (by norm_num) feasible_nine he (by simp [primal256]) cols
  have hv1 : ‖v‖=1 := by nlinarith [norm_nonneg v]
  refine ⟨A,E,v,sa,by simpa only [one_mul] using sp,er,hv1,?_⟩
  intro T hT q d hq hd
  constructor
  · exact ⟨0,(replies d T).zero_mem,by simp [hv1]⟩
  · rintro b ⟨x,hx,rfl⟩
    have hmem := krylov_mono (A+E.comp A) v hT
      (adaptive_replies_le_krylov (A+E.comp A) v q d T hq hd hx)
    obtain ⟨c,eq⟩ := coefficients_of_krylov _ _ _ hmem
    have h : (1:ℝ) ≤ ‖v+x‖^2 := eq ▸ hp c
    nlinarith [norm_nonneg (v+x)]
end
end ICML.Cert.K256
