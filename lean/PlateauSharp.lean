import PlateauOuterBudget
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-! Assembly of the exact corner exponent from pointwise statements about the
graded disks. The displayed exponent uses the formula in the main theorem. -/
noncomputable section
namespace ICML.PlateauSharp
open Set Real ICML.PlateauPower ICML.PlateauBarrier ICML.PlateauOuterBudget ICML.PlateauJoin

def exponent (δ : ℝ) := (1+2*arccos δ/Real.pi)⁻¹

/-- Exactly the two polar-coordinate facts used by the assembly theorem.
No separating functional, matrix, polynomial, or analytic estimate occurs. -/
def RayFacts (δ θ s G : ℝ) : Prop :=
  ∃ r m₀ K : ℝ, 0 < r ∧ 0 < m₀ ∧ 0 < K ∧
    ∀ m : ℝ, 0 < m → m < m₀ → m ≤ 1 ∧ m+r ≤ 1 ∧
      (∀ z ∈ frontier (exterior δ s m r), θ-|(z-(m:ℂ)).arg| ≤ G*(m/‖z-(m:ℂ)‖)^s) ∧
      (∀ z ∈ frontier (exterior δ s m r), ‖z-(m:ℂ)‖ = r →
        ∃ a : Param m, r ≤ curvature a ∧ curvature a ≤ K*r ∧
          ‖z-node δ s a‖ ≤ 2*r*(max (|(z-(m:ℂ)).arg|-θ) 0 + G*(m/r)^s))

theorem geometry_of_ray_facts {δ θ α s p G : ℝ} (hd : 0 < δ) (hd1 : δ < 1)
    (hs : 0 ≤ s) (hp : 0 < p) (hG : 0 ≤ G) (ha : α = Real.pi-θ)
    (hpa : p*α = Real.pi/2) (hps : p-s = 1/4)
    (geom : RayFacts δ θ s G) : BoundaryGeometry δ s p := by
  obtain ⟨r,m₀,K,hr,h₀,hK,h⟩ := geom
  let C := outerConstant δ p G r
  have hC : 0<C := outerConstant_pos hd hp hr
  refine ⟨max K ((1+2/δ)/(1-δ)),C,2*(p*G+1),r,m₀,hK.trans_le (le_max_left _ _),
    hC,by positivity,hr,h₀,?_⟩
  intro m hm hm₀
  obtain ⟨hm1,hr1,hang,hclose⟩ := h m hm hm₀
  apply join_boundary_at_scale hm hm1 hr1 hd hd1 hs hp hpa hps hG hC.le
  · intro z hz
    have heq : Real.pi - |(z-(m:ℂ)).arg| - α = θ - |(z-(m:ℂ)).arg| := by rw [ha]; ring
    rw [heq]
    exact hang z hz
  · intro z hz hrz
    obtain ⟨a,hl,hl',hc⟩ := hclose z hz hrz
    refine ⟨a, by simpa only [norm_sub_rev (m:ℂ) z, hrz] using hl',?_⟩
    exact outer_dilation hm hd hs hp hr hG ha a z hrz hl hc

theorem exponent_eq_corner {δ : ℝ} :
    exponent δ = Real.pi / (2*(Real.pi-arcsin δ)) := by
  have heq : 1+2*arccos δ/Real.pi = (2*(Real.pi-arcsin δ))/Real.pi := by
    rw [Real.arccos_eq_pi_div_two_sub_arcsin]
    field_simp [Real.pi_ne_zero]
    ring
  rw [exponent, heq, inv_div]

/-- The paper's sharp span lower bound, with the disk angular coverage and
outer-circle clamping statements exposed in RayFacts. -/
theorem sharp_of_ray_facts {δ G : ℝ} (hd : 0 < δ) (hd1 : δ < 1) (hG : 0 ≤ G)
    (geom : RayFacts δ (arcsin δ) (exponent δ-1/4) G) :
    ∃ c m₁ : ℝ, 0 < c ∧ 0 < m₁ ∧ ∀ (m : ℝ) (T : ℕ), 0 < m → m < m₁ →
      (T:ℝ) ≤ c*m^(-exponent δ) → ∃ (I : Type) (_ : Fintype I), ICML.PlateauReal.HasFixedPlateau I m δ T := by
  let α := Real.pi-arcsin δ
  let p := exponent δ
  have hang := Real.arcsin_lt_pi_div_two.mpr hd1
  have hα : 0 < α := by dsimp [α]; linarith [Real.pi_pos]
  have hθ := Real.arcsin_pos.mpr hd
  have hpa : p*α = Real.pi/2 := by
    dsimp [p,α]
    rw [exponent_eq_corner]
    have hn : Real.pi-arcsin δ ≠ 0 := hα.ne'
    field_simp [hn]
  have hp : 0 < p := by dsimp [p]; rw [exponent_eq_corner]; exact div_pos Real.pi_pos (by linarith [hα])
  have hhalf : 1/2 < p := by
    apply lt_of_mul_lt_mul_right (a := α)
    · dsimp [α] at hpa ⊢; linarith
    · exact hα.le
  have pone : p < 1 := by
    apply lt_of_mul_lt_mul_right (a := α)
    · dsimp [α] at hpa ⊢; linarith
    · exact hα.le
  have hps : p-(p-1/4) = 1/4 := by ring
  have hs : 0 ≤ p-1/4 := by linarith
  apply sharp_span_of_boundary hd hd1 hs (by linarith : p-1/4 < 1) (by linarith : p-1/4 ≤ p)
  exact geometry_of_ray_facts hd hd1 hs hp hG rfl hpa hps geom

end ICML.PlateauSharp
