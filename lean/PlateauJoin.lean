import PlateauCosine
import PlateauFrontier
import PlateauBarrierCircle

noncomputable section
namespace ICML.PlateauJoin
open Metric Set ICML.PlateauBarrier ICML.PlateauPower ICML.PlateauFrontier ICML.PlateauCosine

/-- Scalar lower envelope of Re H. The angle is the polar angle of the ray
from the anchor toward z, matching the angular disk geometry. -/
def lowerEnvelope (α p s m C : ℝ) (z : ℂ) : ℝ :=
  C*‖z-(m:ℂ)‖^p*((2/Real.pi)*p*max (α-(Real.pi-|(z-(m:ℂ)).arg|)) 0 + (m/‖z-(m:ℂ)‖)^s)

/-- It suffices to prove translated sector coverage everywhere and a clamping
estimate only on the outer circle. Points on the boundary of the graded set
itself, as well as the branch cut, are handled internally. -/
theorem join_boundary_at_scale
    {δ s p α m r G C K : ℝ} (hm : 0 < m) (hm1 : m ≤ 1) (hR : m+r ≤ 1)
    (hd : 0 < δ) (hd1 : δ < 1) (hs : 0 ≤ s) (hp : 0 < p) (hpa : p*α = Real.pi/2)
    (hps : p-s = 1/4) (hG : 0 ≤ G) (hC : 0 ≤ C)
    (angular : ∀ z ∈ frontier (exterior δ s m r),
      (Real.pi-|(z-(m:ℂ)).arg|)-α ≤ G*(m/‖z-(m:ℂ)‖)^s)
    (outer : ∀ z ∈ frontier (exterior δ s m r), ‖z-(m:ℂ)‖ = r →
      ∃ a : Param m, curvature a ≤ K*‖(m:ℂ)-z‖ ∧
        max 1 (‖z - (curvature a:ℂ)‖ / (curvature a * beta δ s a)) ≤
          Real.exp (lowerEnvelope α p s m C z)) :
    (∀ z ∈ closure (exterior δ s m r), (m:ℂ)-z ∈ Complex.slitPlane) ∧
    (∀ z ∈ frontier (exterior δ s m r), ∃ a : Param m,
      curvature a ≤ max K ((1+2/δ)/(1-δ)) * ‖(m:ℂ)-z‖ ∧
      max 1 (‖z - (curvature a:ℂ)‖ / (curvature a * beta δ s a)) ≤
        Real.exp (barrier m s p C (2*(p*G+1)) z).re) := by
  have cut := fun z hz => exterior_slit hm hd hs hR (z:=z) hz
  refine ⟨cut,?_⟩
  intro z hz
  have hn : (m:ℂ)-z ≠ 0 := Complex.slitPlane_ne_zero (cut z (frontier_subset_closure hz))
  have hzn : z-(m:ℂ) ≠ 0 := by rw [← neg_sub (m:ℂ) z]; exact neg_ne_zero.mpr hn
  have angle : |((m:ℂ)-z).arg| = Real.pi - |(z-(m:ℂ)).arg| := by
    rw [← neg_sub z (m:ℂ), abs_arg_neg _ hzn]
  have hang := angular z hz
  have hLow := barrier_lower hp hpa hps hm hG hC hn (by simpa only [angle, norm_sub_rev (m:ℂ) z] using hang)
  change _ ≤ (barrier m s p C (2*(p*G+1)) z).re at hLow
  rw [angle, norm_sub_rev (m:ℂ) z] at hLow
  have hnon : 0 ≤ lowerEnvelope α p s m C z := by
    unfold lowerEnvelope
    positivity
  rcases outer_or_covered hm hz with h | ⟨a,rfl⟩
  · obtain ⟨a,hk,ha⟩ := outer z hz h
    exact ⟨a, hk.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
      ha.trans (Real.exp_le_exp.mpr hLow)⟩
  · refine ⟨a, (inner_scale hm hm1 hd hd1 hs a (frontier_subset_closure hz)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)), ?_⟩
    rw [dilation_one hm hd hs]
    exact Real.one_le_exp (hnon.trans hLow)

end ICML.PlateauJoin
