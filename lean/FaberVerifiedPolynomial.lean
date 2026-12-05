import FaberVerifiedCoefficients
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Complex Function Polynomial

/-- Taylor coefficient of the holomorphic germ, computed by iterated divided differences. -/
def scalarCoeff (f : ℂ → ℂ) (n : ℕ) : ℂ := (swap dslope 0)^[n] f 0

theorem scalarCoeff_eq {f : ℂ → ℂ} {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt f p 0) (n : ℕ) : scalarCoeff f n = p.coeff n := by
  have h := (hp.has_fpower_series_iterate_dslope_fslope n).coeff_zero 1
  change ((FormalMultilinearSeries.fslope^[n] p).coeff 0) = scalarCoeff f n at h
  simpa only [FormalMultilinearSeries.coeff_iterate_fslope,zero_add,add_zero] using h.symm

theorem coeff_congr {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (h : f =ᶠ[𝓝 0] g) (n : ℕ) :
    scalarCoeff f n = scalarCoeff g n := by
  obtain ⟨p,hp⟩ := hf
  rw [scalarCoeff_eq hp,scalarCoeff_eq (hp.congr h)]

theorem coeff_add {f g : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (n : ℕ) :
    scalarCoeff (fun w => f w+g w) n = scalarCoeff f n + scalarCoeff g n := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  change scalarCoeff (f+g) n = _
  rw [scalarCoeff_eq (hp.add hq),scalarCoeff_eq hp,scalarCoeff_eq hq]; rfl

theorem coeff_mul_const {f : ℂ→ℂ} (hf : AnalyticAt ℂ f 0) (c : ℂ) (n : ℕ) :
    scalarCoeff (fun w => f w*c) n = scalarCoeff f n*c := by
  obtain ⟨p,hp⟩ := hf
  have e : (fun w => f w*c) = c • f := by ext x; simp [mul_comm]
  rw [e,scalarCoeff_eq (hp.const_smul (c := c)),scalarCoeff_eq hp]; exact mul_comm _ _

theorem coeff_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ}
    (hf : ∀ j∈s, AnalyticAt ℂ (f j) 0) (n : ℕ) :
    scalarCoeff (fun w => ∑ j ∈ s, f j w) n = ∑ j ∈ s, scalarCoeff (f j) n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := coeff_add (f:=fun _ : ℂ => 0) (g:=fun _ =>0) analyticAt_const analyticAt_const n
    simp only [add_zero] at h; exact (add_left_cancel (a:=scalarCoeff (fun _ => 0) n) (by simpa using h.symm)).symm
  | @insert j s hjs ih =>
    have hs := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert hjs]
    rw [coeff_add (hf j (Finset.mem_insert_self ..)) (s.analyticAt_fun_sum hs),ih hs]

theorem coeff_vanish {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (n : ℕ) :
    scalarCoeff (fun w => w^(n+1)*f w) n = 0 := by
  induction n with
  | zero => simp [scalarCoeff]
  | succ n ih =>
    let q := fun w : ℂ => w^(n+1)*f w
    have hq : AnalyticAt ℂ q 0 := (analyticAt_id.pow _).mul hf
    have heq : dslope (fun w : ℂ => w^(n+1+1)*f w) 0 = q := by
      have eq : (fun w : ℂ => w^(n+1+1)*f w) = fun w => w*q w := by
        funext w; simp only [q,pow_succ]; ring
      rw [eq]
      funext w
      by_cases hw : w=0
      · subst w
        simp only [dslope_same]
        simpa using ((hasDerivAt_id (0:ℂ)).mul hq.differentiableAt.hasDerivAt).deriv
      · simp [dslope_of_ne _ hw,slope_def_module, hw]
    change ((swap dslope 0)^[n+1] (fun w : ℂ => w^(n+1+1)*f w)) 0 = 0
    rw [Function.iterate_succ_apply]
    simpa only [swap,heq] using ih

/-- Cauchy generator of the Faber polynomials, in the open disk variable.
Its dependence on z is rational before Taylor expansion. -/
def DiskChart.kernel {K : Set ℂ} {a : ℂ} (A : DiskChart K a) (z w : ℂ) :=
  A.logDerivative w / (1-(z-a)*A.g w)

theorem DiskChart.kernel_analytic {K : Set ℂ} {a : ℂ} (A : DiskChart K a) (z : ℂ) :
    AnalyticAt ℂ (A.kernel z) 0 :=
  (A.logDerivative_diff.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)).div
    (analyticAt_const.sub (analyticAt_const.mul
      (A.diff_g.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)))) (by simp [A.g_zero])

def DiskChart.faberPolynomial {K : Set ℂ} {a : ℂ} (A : DiskChart K a) (n : ℕ) : ℂ[X] :=
  ∑ j ∈ Finset.range (n+1),
    Polynomial.C (scalarCoeff (fun w => A.logDerivative w*A.g w^j) n) * (X-Polynomial.C a)^j

theorem DiskChart.faberPolynomial_degree {K : Set ℂ} {a : ℂ} (A : DiskChart K a) (n : ℕ) :
    (A.faberPolynomial n).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro j hj
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_pow,natDegree_X_sub_C, mul_one]
  exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

/-- The degree-n polynomial is exactly the nth Taylor coefficient at each scalar z. -/
theorem DiskChart.faberPolynomial_eval {K : Set ℂ} {a : ℂ} (A : DiskChart K a) (n : ℕ) (z : ℂ) :
    (A.faberPolynomial n).eval z = scalarCoeff (A.kernel z) n := by
  let N := A.logDerivative
  let G := A.g
  let D := dslope G 0
  have dN := A.logDerivative_diff.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)
  have dG := A.diff_g.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)
  have dD : AnalyticAt ℂ D 0 := by
    obtain ⟨p,hp⟩ := dG
    exact ⟨_,hp.has_fpower_series_dslope_fslope⟩
  have fac (w : ℂ) : G w=w*D w := by
    by_cases hw : w=0
    · simp [hw,G,A.g_zero]
    · simp [D,dslope_of_ne _ hw,slope_def_module, G,A.g_zero,hw]
  let tail (w : ℂ) := N w*(z-a)^(n+1)*D w^(n+1)/(1-(z-a)*G w)
  have hd : AnalyticAt ℂ tail 0 := ((dN.mul analyticAt_const).mul (dD.pow _)).div
    (analyticAt_const.sub (analyticAt_const.mul dG)) (by simp [G,A.g_zero])
  let term (j : ℕ) (w : ℂ) := (N w*G w^j)*(z-a)^j
  have dt (j : ℕ) : AnalyticAt ℂ (term j) 0 := (dN.mul (dG.pow j)).mul analyticAt_const
  have e : A.kernel z =ᶠ[𝓝 0] (fun w => (∑ j ∈ Finset.range (n+1), term j w) + w^(n+1)*tail w) := by
    have hc : ContinuousAt (fun w => 1-(z-a)*G w) 0 :=
      (analyticAt_const.sub (analyticAt_const.mul dG)).continuousAt
    filter_upwards [hc.eventually_ne (by simp [G,A.g_zero] : 1-(z-a)*G 0 ≠ 0)] with w hw
    have hsum := geom_sum_mul_neg ((z-a)*G w) (n+1)
    have eq : ∑ j ∈ Finset.range (n+1), term j w = N w*∑ j ∈ Finset.range (n+1), ((z-a)*G w)^j := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j hj; simp only [term,mul_pow]; ring
    rw [eq]
    change N w/(1-(z-a)*G w) = _
    simp only [tail]
    field_simp [hw]
    rw [fac w] at hsum ⊢
    simp only [mul_pow] at hsum ⊢
    linear_combination -N w*hsum
  have htail : AnalyticAt ℂ (fun w => w^(n+1)*tail w) 0 := (analyticAt_id.pow (n+1)).mul hd
  rw [coeff_congr (A.kernel_analytic z) e, coeff_add (f:=fun w => ∑ j ∈ Finset.range (n+1), term j w)
    (g:=fun w => w^(n+1)*tail w) ((Finset.range (n+1)).analyticAt_fun_sum
    (fun j _ => dt j)) htail,coeff_vanish hd,add_zero,coeff_sum _ (fun j _ => dt j)]
  simp only [DiskChart.faberPolynomial,Polynomial.eval_finset_sum,eval_mul,eval_C,eval_pow,eval_sub,eval_X]
  apply Finset.sum_congr rfl
  intro j _
  exact (coeff_mul_const (dN.mul (dG.pow j)) _ _).symm

/-- Moving the inversion center from a to z identifies the scalar Faber
generator with the logarithmic derivative of a starlike map. -/
theorem DiskChart.kernel_eq_recenter {K : Set ℂ} {a z : ℂ} (A : DiskChart K a)
    (hK : IsCompact K) (ha : a∈K) (hz : z∈K) {w : ℂ} (hw : w∈ball (0:ℂ) 1) :
    A.kernel z w = (A.recenter hK ha hz).logDerivative w := by
  let B := A.recenter hK ha hz
  have b (u : ℂ) : B.g u = A.g u / (1+(a-z)*A.g u) := rfl
  have dn : 1+(a-z)*A.g w ≠ 0 := by
    intro e
    by_cases hg : A.g w=0
    · simp [hg] at e
    have eq : a+(A.g w)⁻¹ = z := by field_simp [hg]; linear_combination e
    exact ((A.bij_g.mapsTo hw).resolve_left hg) (eq ▸ hz)
  have hg := (A.diff_g.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
  have d : deriv B.g w = deriv A.g w / (1+(a-z)*A.g w)^2 := by
    have hd : HasDerivAt B.g
        ((deriv A.g w * (1+(a-z)*A.g w)-A.g w*(0+(a-z)*deriv A.g w))/(1+(a-z)*A.g w)^2) w :=
      hg.div ((hasDerivAt_const w 1).add (hg.const_mul (a-z))) dn
    rw [hd.deriv]; ring
  by_cases h0 : w=0
  · subst w; simp [kernel,DiskChart.logDerivative_zero,A.g_zero]
  have nz : A.g w ≠ 0 := fun e => h0 (A.bij_g.injOn hw (mem_ball_self zero_lt_one) (e.trans A.g_zero.symm))
  change A.kernel z w = B.logDerivative w
  rw [DiskChart.kernel,A.logDerivative_eq h0,B.logDerivative_eq h0,d,b,
    show 1-(z-a)*A.g w=1+(a-z)*A.g w by ring]
  field_simp [dn,nz]

/-- Every actual Faber polynomial constructed from a compact convex body's
normalized conformal chart has uniform scalar norm at most two. -/
theorem DiskChart.faberPolynomial_bound {K : Set ℂ} {a : ℂ} (A : DiskChart K a)
    (hK : IsCompact K) (hk : Convex ℝ K) (ha : a∈K) (n : ℕ) {z : ℂ} (hz : z∈K) :
    ‖(A.faberPolynomial n).eval z‖ ≤ 2 := by
  let B := A.recenter hK ha hz
  have e : A.kernel z =ᶠ[𝓝 0] B.logDerivative :=
    Filter.Eventually.mono (ball_mem_nhds (0:ℂ) zero_lt_one) (fun w hw => A.kernel_eq_recenter hK ha hz hw)
  rw [A.faberPolynomial_eval, coeff_congr (A.kernel_analytic z) e]
  obtain ⟨p,hp⟩ := B.logDerivative_diff.analyticOnNhd isOpen_ball 0 (mem_ball_self zero_lt_one)
  by_cases hn : n=0
  · subst n; simp [scalarCoeff,B.logDerivative_zero]
  · rw [scalarCoeff_eq hp]
    exact B.taylor_bound hK hk hz hp hn

#print axioms DiskChart.faberPolynomial_eval
#print axioms DiskChart.faberPolynomial_bound
end QuadraticRate.ExteriorChart
