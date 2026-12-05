import CertPhysicalMatrices
import CertReadout
import Mathlib.Tactic.FieldSimp

namespace ICML.Cert.Physical

noncomputable def lin (r : Nat → Int) (v : Fin 11 → ℝ) : ℝ := ∑ i : Fin 11, (r i : ℝ) * v i

noncomputable def Form.value : Form → (Fin 11 → ℝ) → ℝ
  | .term k r s,v => (k:ℝ) * lin r v * lin s v
  | .plus a b,v => a.value v + b.value v
  | .sum10 f,v => ∑ j, (f j).value v

theorem form_eval (f : Form) (v : Fin 11 → ℝ) :
    qform (fun i j => (f.coeff i j : ℝ)) v = f.value v := by
  induction f with
  | term k r s =>
    simp only [Form.coeff, Form.value, lin, qform, Int.cast_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  | plus a b ha hb =>
    simp only [Form.coeff, Form.value, Int.cast_add, ← ha, ← hb, qform, add_mul,
      Finset.sum_add_distrib]
  | sum10 f ih =>
    simp only [Form.coeff, Form.value, Int.cast_sum, ← ih, qform, Finset.sum_mul]
    simp_rw [Finset.sum_comm (f := fun (_ : Fin 11) (_ : Fin 10) => _)]

theorem forms_eval (x : Controller) (z : ℝ) (v : Fin 11 → ℝ) :
    evaluate (coefficients x) z v =
    (forms x).1.value v + z*(forms x).2.1.value v + z^2*(forms x).2.2.value v := by
  have he (f : Form) : asReal (n := 11) (build 11 11 f.coeff) =
      fun i j : Fin 11 => (f.coeff i j : ℝ) := by
    funext i j; simp [asReal]
  simp only [evaluate, coefficients, he, form_eval]

theorem lin_unit (i : Fin 11) (v : Fin 11 → ℝ) : lin (eI i) v = v i := by
  classical
  simp [lin, eI, kr, ← Fin.ext_iff]

/-- The denominator-cleared certificate gives a scalar inequality in actual
    report coordinates, for every real initial scalar and report vector. -/
theorem form_sound (x : Controller) (z : ℝ) (v : Fin 11 → ℝ)
    (hu : 0 < x.den) (hg : 0 < x.gainDen)
    (h : 0 ≤ evaluate (coefficients x) z v) :
    (lin (atI x.out) v / x.den)^2 ≤
      (1 - (x.gainNum:ℝ)/x.gainDen)*(v 0)^2 +
      ∑ j : Fin 10, ((atI x.w j : ℝ)/x.den) *
        ((v j.succ - z*(lin (entry x.query j) v / x.den))^2 -
          (1/2:ℝ)^2*(z*(lin (entry x.query j) v / x.den))^2) := by
  have eunit (j : Fin 10) : lin (eI (j.val+1)) v = v j.succ := lin_unit j.succ v
  have e0 : lin (eI 0) v = v 0 := lin_unit 0 v
  rw [forms_eval] at h
  simp only [forms, Form.value, e0, eunit, Int.cast_mul, Int.cast_ofNat, Int.cast_sub,
    Int.cast_neg, Int.cast_pow] at h
  have hu' : 0 < (x.den:ℝ) := by exact_mod_cast hu
  have hg' : 0 < (x.gainDen:ℝ) := by exact_mod_cast hg
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right (a := 4*(x.den:ℝ)^3*x.gainDen) _ (by positivity)
  convert h using 1
  rw [mul_sub, mul_add, Finset.mul_sum, add_assoc]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  have ed : (x.den:ℝ) ≠ 0 := hu'.ne'
  have eg : (x.gainDen:ℝ) ≠ 0 := hg'.ne'
  have row (j : Fin 10) : 4*(x.den:ℝ)^3*x.gainDen * (((atI x.w j:ℝ)/x.den) *
      ((v j.succ - z*(lin (entry x.query j) v / x.den))^2 -
      (1/2:ℝ)^2*(z*(lin (entry x.query j) v / x.den))^2)) =
      4*(x.gainDen:ℝ)*x.den^2*(atI x.w j)*v j.succ*v j.succ +
      (z*(-4*(x.gainDen:ℝ)*x.den*(atI x.w j)*v j.succ*lin (entry x.query j) v +
      -4*(x.gainDen:ℝ)*x.den*(atI x.w j)*lin (entry x.query j) v*v j.succ) +
      z^2*(3*(x.gainDen:ℝ)*(atI x.w j)*lin (entry x.query j) v*lin (entry x.query j) v)) := by
    field_simp [ed]; ring
  simp_rw [row, Finset.sum_add_distrib]
  have anchor : 4*(x.den:ℝ)^3*x.gainDen*((1-(x.gainNum:ℝ)/x.gainDen)*v 0^2) =
      4*(x.den:ℝ)^3*(x.gainDen-x.gainNum)*v 0*v 0 := by field_simp [eg]
  have terminal : 4*(x.den:ℝ)^3*x.gainDen*(lin (atI x.out) v / x.den)^2 =
      4*(x.gainDen:ℝ)*x.den*lin (atI x.out) v*lin (atI x.out) v := by field_simp [ed]
  rw [anchor,terminal]
  ring

end ICML.Cert.Physical
