import FaberCandidate
import PolynomialPolicy
import PlateauSharp
import DynamicSeeded

/-! An approximation target on a fixed enclosing sector is sufficient for
the upper escape time. Only one test polynomial and one negative evaluation
are needed; the filter, the numerical constant and the actual games follow. -/
noncomputable section
namespace ICML.PlateauEscapeUpper
open QuadraticRate ICML.PlateauSharp ICML.PolynomialPolicy FiniteHorizon.Dynamic Polynomial

theorem strict_improvement_of_one_polynomial {μ δ : ℝ} (hm : 0<μ) (hgap : μ<1)
    (hd : 0<δ) (hd1 : δ<1) (T : ℕ) (F : ℝ[X]) (deg : F.natDegree≤T)
    (bounded : EnergyFaber F μ 1 δ) (at0 : |F.eval 0|≤2)
    (atShift : 8≤|F.eval (-(μ*(1-δ)/16))|) :
    (1/2:ℝ)^2∈fixedGuarantees (T-1) μ 1 δ ∧
    sSup (primalValues (T-1) μ 1 δ)≤(1/2:ℝ)^2 ∧
    (1/2:ℝ)∈seededSpanGuarantees (T-1) μ 1 δ := by
  let s := μ*(1-δ)/16
  let a := F.eval (-s)
  have hs : 0<s := div_pos (mul_pos hm (sub_pos.mpr hd1)) (by norm_num)
  have ha : 8≤|a| := atShift
  have pos : 0 < |a| := by linarith
  have small : |F.eval 0/a|≤1/4 := by
    rw [abs_div,div_le_iff₀ pos]
    linarith only [at0,ha]
  have den : 3/4 ≤ |1-F.eval 0/a| := by
    linarith only [small,le_abs_self (F.eval 0/a),le_abs_self (1-F.eval 0/a)]
  have ratio : 2/|a|≤1/4 := (div_le_iff₀ pos).mpr (by linarith)
  have escale : Real.sqrt (s/(4*μ*(1-δ)))=1/8 := by
    apply (sq_eq_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (div_nonneg hs.le (mul_nonneg (by positivity) (sub_nonneg.mpr hd1.le)))]
    dsimp [s]
    field_simp [hm.ne',(sub_pos.mpr hd1).ne']
    ring
  have oneF : EnergyFaber (1:ℝ[X]) μ 1 δ := by
    intro V _ _ _ A E J C sa curv err js yy sim x
    simpa using (by linarith only [norm_nonneg x] : ‖x‖≤2*‖x‖)
  have cap := large_candidate hm hd1 hs T 0 F 1 deg (by simp) bounded oneF
    (by change |F.eval 0| < |a|; linarith only [at0,ha]) (by simp)
  have better : FixedPolynomialCap (T-1) μ 1 δ (1/2) := by
    apply cap_mono (by simpa only [Nat.add_zero] using cap)
    rw [escale]
    simp only [eval_one,abs_one,mul_one]
    change (1/8*(2*(1+2/|a|)))/|1-F.eval 0/a|≤_
    apply (div_le_iff₀ (by linarith only [den])).mpr
    linarith only [ratio,den]
  obtain ⟨P,unit,degree,pol⟩ := better
  have fix := fixed_polynomial_guarantee P degree unit pol
  have val := (value_upper_of_fixed hm hgap hd fix).2.2
  exact ⟨fix,val,conditional_subset_seeded _ _ _ _
    (conditional_span_above_primal hm hgap hd (by linarith only [val]))⟩

end ICML.PlateauEscapeUpper
