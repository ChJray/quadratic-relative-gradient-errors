import FaberBoundaryAtom

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Complex Topology
open scoped ComplexConjugate

/-- Subtract the boundary atom from a positive-real-part function, then
use Carathéodory on the remaining mass. This gives one in place of three. -/
theorem coefficient_boundary_atom {P : ℂ→ℂ} (hP : DifferentiableOn ℂ P (ball 0 1))
    (h0 : P 0=1) {η : ℂ} (hη : ‖η‖=1)
    (atom : ∀ z∈ball (0:ℂ) 1, ((1+conj η*z)/(1-conj η*z)).re≤2*(P z).re) (n : ℕ) :
    ‖scalarCoeff P n - (conj η)^n‖ ≤ 1 := by
  by_cases hn : n=0
  · simp [hn,scalarCoeff,h0]
  let G := fun z : ℂ => (1-conj η*z)⁻¹
  have den (z : ℂ) (hz : z∈ball (0:ℂ) 1) : 1-conj η*z≠0 := by
    intro eq
    have e := congrArg norm (sub_eq_zero.mp eq)
    simp only [norm_one,norm_mul,Complex.norm_conj,hη,one_mul] at e
    exact (mem_ball_zero_iff.mp hz).ne e.symm
  have gd : DifferentiableOn ℂ G (ball 0 1) :=
    ((differentiableOn_const _).sub ((differentiableOn_const _).mul differentiableOn_id)).inv den
  let U := fun z => 1+(P z*2+G z*(-2))
  have hd : DifferentiableOn ℂ U (ball 0 1) := (differentiableOn_const _).add
    ((hP.mul (differentiableOn_const _)).add (gd.mul (differentiableOn_const _)))
  have u0 : U 0=1 := by dsimp [U,G]; rw [h0]; norm_num
  have pos (z : ℂ) (hz : z∈ball (0:ℂ) 1) : 0≤(U z).re := by
    have e : (1+conj η*z)/(1-conj η*z)= G z*2-1 := by
      dsimp [G]; field_simp [den z hz]; ring
    have t := atom _ hz
    rw [e] at t
    simp only [U,Complex.add_re,Complex.sub_re,Complex.mul_re,Complex.re_ofNat,
      Complex.one_re,Complex.im_ofNat,Complex.neg_re,Complex.neg_im,mul_zero,neg_zero,sub_zero] at *
    linarith
  have bp := ball_mem_nhds (0:ℂ) zero_lt_one
  obtain ⟨p,hp⟩ := hd.analyticAt bp
  have H := caratheodory_coefficient hd hp pos hn
  change ‖p.coeff n‖ ≤ 2*(U 0).re at H
  rw [←scalarCoeff_eq hp,u0,Complex.one_re,mul_one] at H
  have c1 : scalarCoeff (fun _ : ℂ => (1:ℂ)) n=0 := by
    rw [scalarCoeff_eq hasFPowerSeriesAt_const]; cases n with
    | zero => contradiction
    | succ n => rfl
  have Pa : AnalyticAt ℂ P 0 := hP.analyticAt bp
  have Ga : AnalyticAt ℂ G 0 := gd.analyticAt bp
  have ua : AnalyticAt ℂ (fun z => P z*2+G z*(-2)) 0 :=
    (Pa.mul analyticAt_const).add (Ga.mul analyticAt_const)
  have eq : scalarCoeff U n=(scalarCoeff P n-(conj η)^n)*2 := by
    rw [show U = (fun z => (1:ℂ)+(P z*2+G z*(-2))) from rfl,coeff_add analyticAt_const ua,c1,zero_add]
    rw [coeff_add (f:=fun z => P z*2) (g:=fun z=>G z*(-2)) (Pa.mul analyticAt_const) (Ga.mul analyticAt_const),
      coeff_mul_const Pa, coeff_mul_const Ga,show scalarCoeff G n=(conj η)^n from coeff_geometric _ _]
    ring
  rw [eq,norm_mul,Complex.norm_ofNat] at H
  linarith

end QuadraticRate.ExteriorChart
