import PlateauNormalGame
import GreenTransfer

/-! Disk parameterization of an admissible spectral set produces the actual
normal affine hard instance at the conformal factor, and lower bounds for
the same fixed, changing and SDP games. -/
noncomputable section
namespace ICML.PlateauGreenGame
open Metric Set ICML.PlateauNormalGame FiniteHorizon.Dynamic

theorem normal_lower_of_disk_map {D : Type} [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    (z : D → ℂ) (lam : D → ℝ) (hz : Continuous z) (T : ℕ) (m L δ : ℝ)
    (hm : 0 < m) (hgap : m < L) (hd : 0 < δ)
    (lo : ∀ a, m ≤ lam a) (hi : ∀ a, lam a ≤ L)
    (disks : ∀ a, ‖z a - (lam a : ℂ)‖ ≤ δ*lam a)
    (b : ℂ → ℂ) (hb : DiffContOnCl ℂ b (ball 0 1))
    (boundary : ∀ v : ℂ, ‖v‖=1 → b v/v ∈ range z)
    (w : ℂ) (hn : w≠0) (hin : ‖w‖<1) (hw : b w=0) :
    (∃ (I : Type) (_ : Fintype I), NormalLower I m L δ (‖w‖^T)⁻¹ T) ∧
    ‖w‖^(2*T) ≤ sInf (fixedGuarantees T m L δ) ∧
    ‖w‖^(2*T) ≤ sInf (changingGuarantees T m L δ) ∧
    ‖w‖^(2*T) ≤ sSup (primalValues T m L δ) := by
  have H := rates_of_evaluation z lam hz T (‖w‖^T)⁻¹ m L δ
    (inv_pos.mpr (pow_pos (norm_pos_iff.mpr hn) _)) hm hgap hd lo hi disks (by
      intro P deg M _ hp
      exact ICML.GreenTransfer.evaluation_at_zero b hb boundary w hn hin hw T P deg
        (by
          intro x hx
          obtain ⟨a, ha⟩ := hx
          rw [← ha]
          exact hp a))
  simpa only [inv_inv, ← pow_mul, Nat.mul_comm T 2] using H

end ICML.PlateauGreenGame
