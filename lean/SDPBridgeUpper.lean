import SDPBridgeAlgorithm
import DynamicMixtures
import SlaterPoint

namespace SDPBridge
open FiniteHorizon.Dynamic
noncomputable section

/-- At every finite horizon and every squared factor strictly above the
value of the manuscript's finite SDP, one predetermined method works on every
finite-dimensional real quadratic and every legal pathwise reporting rule. -/
theorem method_above_primal {T : ℕ} {μ L δ η : ℝ} (hm : 0 < μ) (hL : μ < L) (hd : 0 < δ)
    (hη : sSup (primalValues T μ L δ) < η) : UniformMethod T μ L δ η := by
  let V := sSup (primalValues T μ L δ)
  let C := ∑ i : Fin (T+1), (((1+δ)*L)^i.val)^2
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let ε := (η-V)/(C+1)
  have hden : 0 < C+1 := by linarith
  have he : 0 < ε := div_pos (sub_pos.mpr hη) hden
  have eqn : ε*(C+1) = η-V := div_mul_cancel₀ _ hden.ne'
  apply method_from_mixture_upper μ L δ ε η hL.le he (strictPoint T hm hL hd)
  intro w hw hp hq
  have bound := mixture_objective_upper μ L δ ε hm.le hL hd.le he.le w hw hp hq
  change w.2 ≤ V + ε*C at bound
  linarith only [bound, he, eqn]

end
end SDPBridge
