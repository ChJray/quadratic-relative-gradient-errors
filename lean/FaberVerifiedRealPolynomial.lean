import FaberVerifiedReality
import FaberVerifiedPolynomial

open scoped ComplexConjugate Topology
open Set Metric Filter Complex Function Polynomial
namespace QuadraticRate.ExteriorChart
noncomputable section

private def ConjDisk (f : ℂ→ℂ) : Prop :=
  ∀ w∈ball (0:ℂ) 1, conj (f (conj w))=f w

private theorem deriv_real_disk {f : ℂ→ℂ} (r : ConjDisk f)
    (d : DifferentiableOn ℂ f (ball 0 1)) : ConjDisk (deriv f) := by
  intro w hw
  have hc : conj w∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (by simpa using mem_ball_zero_iff.mp hw)
  have df := ((d.differentiableAt (isOpen_ball.mem_nhds hc)).hasDerivAt).conj_conj
  rw [RCLike.conj_conj] at df
  have eqn : f =ᶠ[𝓝 w] conj ∘ f ∘ conj := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    exact (r z hz).symm
  exact (df.congr_of_eventuallyEq eqn).deriv.symm

private theorem dslope_real_disk {f : ℂ→ℂ} (r : ConjDisk f)
    (d : DifferentiableOn ℂ f (ball 0 1)) : ConjDisk (dslope f 0) := by
  intro w hw
  have at0 := r 0 (mem_ball_self zero_lt_one)
  simp only [map_zero] at at0
  by_cases eqn : w=0
  · subst w
    have h := deriv_real_disk r d 0 (mem_ball_self zero_lt_one)
    simpa only [map_zero,dslope_same] using h
  · have ne : conj w≠0 := by simpa using eqn
    simp only [dslope_of_ne _ eqn,dslope_of_ne _ ne,slope_def_module,sub_zero,
      smul_eq_mul,map_mul,map_inv₀,map_sub,Complex.conj_conj,r w hw,at0]

private theorem taylor_coeff_real {f : ℂ→ℂ} (r : ConjDisk f)
    (d : DifferentiableOn ℂ f (ball 0 1)) (n : ℕ) :
    ((scalarCoeff f n).re:ℂ)=scalarCoeff f n := by
  have props (n : ℕ) : let g := (swap dslope 0)^[n] f
    ConjDisk g ∧ DifferentiableOn ℂ g (ball 0 1) := by
    induction n with
    | zero => exact ⟨r,d⟩
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨dslope_real_disk ih.1 ih.2,(Complex.differentiableOn_dslope
        (ball_mem_nhds _ zero_lt_one)).mpr ih.2⟩
  have h := (props n).1 0 (mem_ball_self zero_lt_one)
  simp only [map_zero] at h
  change conj (scalarCoeff f n)=scalarCoeff f n at h
  exact Complex.ext (by simp) (by have im := congrArg Complex.im h; simp at im ⊢; linarith)

/-- A real, marked exterior chart produces genuine real-coefficient Faber
polynomials, with exact equality after extension of the coefficient field. -/
theorem DiskChart.real_faberPolynomial {K : Set ℂ} {a : ℝ} (A : DiskChart K a)
    (hK : IsCompact K) (hs : MapsTo conj K K) (ha : (a:ℂ)∈K) (hz : (0:ℂ)∉K)
    {r : ℝ} (mark : A.reciprocal 0= -(r:ℂ)) (n : ℕ) :
    ∃ F : ℝ[X], F.natDegree≤n ∧ F.map (algebraMap ℝ ℂ)=A.faberPolynomial n := by
  let b (j : ℕ) := scalarCoeff (fun w => A.logDerivative w*A.g w^j) n
  have gR : ConjDisk A.g := fun _ hw => A.conj_g hK hs ha hz mark hw
  have logR : ConjDisk A.logDerivative := by
    intro w hw
    simp only [DiskChart.logDerivative,map_div₀,deriv_real_disk gR A.diff_g w hw,
      dslope_real_disk gR A.diff_g w hw]
  have rb (j : ℕ) : ((b j).re:ℂ)=b j := by
    exact taylor_coeff_real (fun w hw => by simp [map_mul,map_pow,logR w hw,gR w hw])
      (A.logDerivative_diff.mul (A.diff_g.pow j)) n
  let F := ∑ j ∈ Finset.range (n+1), Polynomial.C (b j).re * (X-Polynomial.C a)^j
  refine ⟨F,?_,?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro j hj
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow,natDegree_X_sub_C,mul_one]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  · simp only [F,DiskChart.faberPolynomial,Polynomial.map_sum,Polynomial.map_mul,
      Polynomial.map_pow,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    exact Finset.sum_congr rfl (fun j _ => congrArg (fun z : ℂ => Polynomial.C z*(X-Polynomial.C (a:ℂ))^j) (rb j))

end
end QuadraticRate.ExteriorChart
