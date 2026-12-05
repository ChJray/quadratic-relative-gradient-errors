import FreeRandomMain
import FaberVerifiedRate

namespace ICML.Paper
open FiniteHorizon.Dynamic QuadraticRate.ExteriorChart
noncomputable section

/-- Conformal-factor lower envelope for unrestricted measurable randomized
queries at every horizon in the positive-error regime. -/
theorem arbitrary_randomized_green_lower {μ L δ : ℝ} (hm : 0<μ) (gap : μ<L) (hd : 0<δ)
    (hu : δ<1) (T : ℕ) :
    let g := greenRate hm gap hd
    g^(2*T) ≤ sInf (randomFreeFixed T μ L δ) ∧
    g^(2*T) ≤ sInf (randomFreeChanging T μ L δ) ∧
    g^(2*T) ≤ sInf (randomFreeConditional T μ L δ) ∧
    ∀ target prob : ℝ, 0≤target → 0<prob → randomFreeSuccess T μ L δ target prob →
      g^(2*T) ≤ target := by
  obtain ⟨h,hp,hf,hc,hr,hs⟩ := randomized_finite_horizon T hm gap hd.le hu.le
  have env := (normal_lower_greenRate hm gap hd hu T).2.2.2
  rw [hp.csSup_eq] at env
  exact ⟨hf.symm ▸ env,hc.symm ▸ env,hr.symm ▸ env,fun t p ht hpos g => env.trans (hs t p ht hpos g)⟩

end
end ICML.Paper
