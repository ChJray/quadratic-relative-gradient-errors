import CertPhysicalForms
import CertController256
import DynamicPhysical

namespace ICML.Cert.Physical.K256

open FiniteHorizon.Dynamic
open scoped InnerProductSpace

noncomputable def W (j i : Nat) : ℝ := (entry ctrl.query j (i+1) : ℝ) / ctrl.den
noncomputable def outputWeight (i : Nat) : ℝ := (atI ctrl.out (i+1) : ℝ) / ctrl.den
noncomputable def supplyWeight (j : Nat) : ℝ := (atI ctrl.w j : ℝ) / ctrl.den
noncomputable def factor : ℝ := 1 - (ctrl.gainNum:ℝ) / ctrl.gainDen

private theorem linear_row (r : Nat → Int) (v : ℝ) (d : Nat → ℝ)
    (hr : r 0 = ctrl.den) :
    lin r (Fin.cons v (fun i : Fin 10 => d i)) / ctrl.den =
    v + weightedPrefix (fun i => (r (i+1) : ℝ) / ctrl.den) d 10 := by
  unfold lin weightedPrefix
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.val_zero, Fin.cons_succ, Fin.val_succ, hr, add_div, Finset.sum_div,
    smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => (r (i+1):ℝ)*d i / ctrl.den)]
  have hd : (ctrl.den:ℝ) ≠ 0 := by exact_mod_cast (show ctrl.den ≠ 0 by decide)
  rw [mul_div_cancel_left₀ _ hd]
  congr 1
  apply Finset.sum_congr rfl
  intros
  ring

private theorem query_row (j : Fin 10) (v : ℝ) (d : Nat → ℝ) :
    lin (entry ctrl.query j) (Fin.cons v (fun i : Fin 10 => d i)) / ctrl.den =
    v + weightedPrefix (W j) d j := by
  rw [linear_row _ v d (causal.2 j).1]
  congr 1
  unfold W weightedPrefix
  symm
  apply Finset.sum_subset_zero_on_sdiff (Finset.range_mono j.isLt.le)
  ·
    intro i hi
    obtain ⟨hl, hr⟩ := Finset.mem_sdiff.mp hi
    have hh := (causal.2 j).2.2 ⟨i, Finset.mem_range.mp hl⟩
      (Nat.le_of_not_gt (fun hi => hr (Finset.mem_range.mpr hi)))
    change entry ctrl.query j (i+1) = 0 at hh
    change (entry ctrl.query j (i+1):ℝ) / ctrl.den * d i = 0
    rw [hh]
    simp
  · intros; rfl

theorem controller_scalar
    (hspec : ∀ z : ℝ, 1/256 ≤ z → z ≤ 1 → ∀ v : Fin 11 → ℝ, 0 ≤ evaluate (coefficients ctrl) z v) :
    PhysicalScalar 10 (1/256) 1 (1/2) factor W outputWeight supplyWeight := by
  intro z hlo hhi v d
  let a : Fin 11 → ℝ := Fin.cons v (fun i : Fin 10 => d i)
  have h := form_sound ctrl z a (by decide) (by decide) (hspec z hlo hhi a)
  have hout : lin (atI ctrl.out) a / ctrl.den = v + weightedPrefix outputWeight d 10 :=
    linear_row _ v d causal.1
  have hq (j : Fin 10) : lin (entry ctrl.query j) a / ctrl.den =
    v + weightedPrefix (W j) d j := query_row j v d
  simp_rw [hout, hq] at h
  simp only [a, Fin.cons_zero, Fin.cons_succ] at h
  change _ ≤ factor * v ^ 2 + ∑ j ∈ Finset.range 10, supplyWeight j * _
  rw [← Fin.sum_univ_eq_sum_range]
  exact h

theorem supply_nonneg (j : Nat) (hj : j < 10) : 0 ≤ supplyWeight j :=
  div_nonneg (by exact_mod_cast (causal.2 ⟨j,hj⟩).2.1)
    (by exact_mod_cast (show (0:Int) ≤ ctrl.den by decide))

theorem factor_strict : 0 ≤ factor ∧ factor < 1 := by
  change (0:ℝ) ≤ 1 - 24187731413320870884582881863/640000000000000000000000000000000000 ∧
    1 - 24187731413320870884582881863/640000000000000000000000000000000000 < (1:ℝ)
  norm_num

end ICML.Cert.Physical.K256
