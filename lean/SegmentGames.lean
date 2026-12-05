import GreenSegment
import PlateauNormalGame
open ICML.GreenTransfer ICML.PlateauNormalGame FiniteHorizon.Dynamic
open Set
noncomputable section
namespace ICML.SegmentGames
/-- Plain real segment spectra already force the classical geometric factor
at every budget, including when the relative error tolerance is zero. -/
theorem segment_game_lower (T : ℕ) {μ L δ : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0≤δ) :
    let r := (Real.sqrt L-Real.sqrt μ)/(Real.sqrt L+Real.sqrt μ)
    (∀ k∈fixedGuarantees T μ L δ, r^(2*T)≤k) ∧
    (∀ k∈changingGuarantees T μ L δ, r^(2*T)≤k) := by
  intro r
  have hr : 0<r := div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hm.le hL)) (by positivity)
  letI : Nonempty (Icc μ L) := ⟨⟨μ,le_rfl,hL.le⟩⟩
  let z := fun t : Icc μ L => ((t.val:ℝ):ℂ)
  let l := fun t : Icc μ L => t.val
  obtain ⟨I,_,w⟩ := normal_witness_of_evaluation z l (Complex.continuous_ofReal.comp continuous_subtype_val)
    T ((r^T)⁻¹) μ L δ (inv_pos.mpr (pow_pos hr _)) hm hd (fun t => t.property.1)
    (fun t => t.property.2) (fun t => by
      simp only [z,l,sub_self,norm_zero]
      exact mul_nonneg hd (hm.le.trans t.property.1)) (by
        intro P deg M _ hp
        exact segment_evaluation hm hL T P deg (fun x hx => hp ⟨x,hx⟩))
  simpa only [inv_inv,←pow_mul,Nat.mul_comm T 2] using lower_game_of_normal hd w
end ICML.SegmentGames
