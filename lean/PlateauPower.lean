import PlateauQuadrature
import PlateauCircle

/-! The original sharp lower-bound exponent, conditional only on a scalar
exterior-growth estimate on the paper's graded disks. -/
noncomputable section
namespace ICML.PlateauPower
open scoped BigOperators Polynomial
open Metric Set Polynomial ICML.PlateauReal ICML.PlateauCertificate

abbrev Param (m : ℝ) := Set.Icc m 1 × closedBall (0:ℂ) 1

def curvature {m : ℝ} (a : Param m) : ℝ := a.1.val
def weight {m : ℝ} (s : ℝ) (a : Param m) : ℝ := (m / curvature a)^s
def beta {m : ℝ} (δ s : ℝ) (a : Param m) : ℝ := δ * (1 - weight s a/2)
def node {m : ℝ} (δ s : ℝ) (a : Param m) : ℂ :=
  (curvature a : ℂ) + ((curvature a * beta δ s a : ℝ):ℂ) * a.2.val

theorem weight_pos {m s : ℝ} (hm : 0 < m) (a : Param m) : 0 < weight s a :=
  Real.rpow_pos_of_pos (div_pos hm (hm.trans_le a.1.property.1)) _

theorem weight_le_one {m s : ℝ} (hm : 0 < m) (hs : 0 ≤ s) (a : Param m) : weight s a ≤ 1 :=
  Real.rpow_le_one (div_nonneg hm.le (hm.trans_le a.1.property.1).le)
    ((div_le_one (hm.trans_le a.1.property.1)).mpr a.1.property.1) hs

theorem weight_continuous {m s : ℝ} (hm : 0 < m) :
    Continuous (weight (m:=m) s) := by
  have hcurv : Continuous (curvature (m:=m)) := continuous_subtype_val.comp continuous_fst
  apply (continuous_const.div hcurv (fun a => (hm.trans_le a.1.property.1).ne')).rpow_const
  intro a
  exact Or.inl (div_pos hm (hm.trans_le a.1.property.1)).ne'

theorem node_continuous {m s δ : ℝ} (hm : 0 < m) :
    Continuous (node (m:=m) δ s) := by
  have hcurv : Continuous (curvature (m:=m)) := continuous_subtype_val.comp continuous_fst
  have hw := weight_continuous (s:=s) hm
  unfold node beta
  fun_prop

theorem node_disk {m δ s : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hs : 0 ≤ s) (a : Param m) :
    ‖node δ s a - curvature a‖ ≤ curvature a * beta δ s a := by
  have hl : 0 < curvature a := hm.trans_le a.1.property.1
  have hb : 0 ≤ beta δ s a := mul_nonneg hδ.le (by linarith [weight_le_one hm hs a])
  have hu : ‖a.2.val‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using a.2.property
  rw [node, add_sub_cancel_left, norm_mul, Complex.norm_of_nonneg (mul_nonneg hl.le hb)]
  exact mul_le_of_le_one_right (mul_nonneg hl.le hb) hu

theorem node_near {m δ s : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hd : δ < 1) (hs : 0 ≤ s) (a : Param m) :
    ‖node δ s a - m‖ ≤ 2 * curvature a := by
  have h : m ≤ curvature a := a.1.property.1
  have hb : beta δ s a ≤ 1 := by
    unfold beta
    nlinarith only [hd, mul_pos hδ (weight_pos (s:=s) hm a)]
  calc
    _ ≤ ‖node δ s a - (curvature a:ℂ)‖ + ‖(curvature a:ℂ) - (m:ℂ)‖ := norm_sub_le_norm_sub_add_norm_sub ..
    _ ≤ _ := by
      rw [← Complex.ofReal_sub, Complex.norm_of_nonneg (sub_nonneg.mpr h)]
      linarith [node_disk hm hδ hs a, mul_le_of_le_one_right (hm.trans_le h).le hb]

theorem node_margin {m δ s : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hs : 0 ≤ s) (a : Param m) :
    δ^2/2*weight s a ≤ δ^2 - ‖diagError curvature (node δ s) a‖^2 := by
  have hcurv : 0 < curvature a := hm.trans_le a.1.property.1
  have hdiag : ‖diagError curvature (node δ s) a‖ ≤ beta δ s a := by
    rw [diagError, norm_div, Complex.norm_of_nonneg hcurv.le, div_le_iff₀ hcurv, mul_comm]
    exact node_disk hm hδ hs a
  have h := pow_le_pow_left₀ (norm_nonneg _) hdiag 2
  unfold beta at h
  have w1 := weight_le_one hm hs a
  nlinarith only [h, mul_nonneg (sq_nonneg δ) (mul_nonneg (weight_pos (s:=s) hm a).le
    (show 0 ≤ 2 - weight s a by linarith))]

/-- The outstanding analytical input. The polynomial is normalized by the
curvature weight on all the graded disks. The use of this comparable weight
allows the error margin to be read off at a single node. -/
def CircleGrowth (δ s p : ℝ) : Prop :=
  ∃ A B r₀ m₀ : ℝ, 0 < A ∧ 0 < B ∧ 0 < r₀ ∧ 0 < m₀ ∧
    ∀ (m : ℝ) (T : ℕ) (R : ℝ), 0 < m → m < m₀ → 2 ≤ R → (R+1)*m < r₀ →
      ∀ P : ℂ[X], P.natDegree ≤ T → (∀ a : Param m, weight s a * ‖P.eval (node δ s a)‖ ≤ 1) →
        ∀ z : ℂ, ‖z‖ = R*m → ‖P.eval z‖ ≤ A * R^s * Real.exp (B*T*(R*m)^p)

/-- The full exponent in the span lower bound follows from scalar circle
growth alone. The same instance works for all transcripts, with strict error
slack and finite real dimension. -/
theorem sharp_span_of_circle_growth {δ s p : ℝ} (hd₀ : 0 < δ) (hd₁ : δ < 1)
    (hs₀ : 0 ≤ s) (hs₁ : s < 1) (growth : CircleGrowth δ s p) :
    ∃ c m₁ : ℝ, 0 < c ∧ 0 < m₁ ∧ ∀ (m : ℝ) (T : ℕ), 0 < m → m < m₁ →
      (T:ℝ) ≤ c*m^(-p) → ∃ (I : Type) (_ : Fintype I), HasFixedPlateau I m δ T := by
  obtain ⟨A,B,r₀,m₀,hA,hB,hr,hm₀,hh⟩ := growth
  let ε := δ^2/128
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨R,c,hR,hc,hproof⟩ := ICML.PlateauCircle.radius_and_budget A B s p ε hA hB hs₁ he
  have hp : 0 < R+1 := by linarith
  let m₁ := min 1 (min m₀ (r₀/(R+1)))
  refine ⟨c,m₁,hc,lt_min zero_lt_one (lt_min hm₀ (div_pos hr hp)),?_⟩
  intro m T hm hm₁ hT
  have hm1 : m ≤ 1 := hm₁.le.trans (min_le_left _ _)
  have hm' := hm₁.trans_le (min_le_right _ _)
  have hmold := hm'.trans_le (min_le_left _ _)
  have hlocal := (lt_div_iff₀ hp).mp (hm'.trans_le (min_le_right _ _))
  letI : Nonempty (Param m) := ⟨(⟨m, le_rfl, hm1⟩, ⟨0, by simp⟩)⟩
  apply ICML.PlateauQuadrature.witness_of_weighted_difference (node δ s) (weight s) curvature
    (node_continuous hm) (weight_continuous hm) (weight_pos hm) (weight_le_one hm hs₀)
    m δ ε hm hm1 hd₀ he T (fun a => a.1.property.1) (fun a => a.1.property.2)
    (node_near hm hd₀ hd₁ hs₀) (node_margin hm hd₀ hs₀)
  · dsimp [ε]
    nlinarith [mul_pos hd₀ (sub_pos.mpr hd₁)]
  · dsimp [ε]
    nlinarith [sq_pos_of_pos hd₀]
  · intro P hdeg hnorm
    exact hproof m T hm hT (fun z => P.eval z) P.differentiable
      (hh m T R hm hmold hR (by linarith) P hdeg hnorm)

end ICML.PlateauPower
