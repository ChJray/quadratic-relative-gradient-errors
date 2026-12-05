import DynamicRandom
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! Geometric and statistical lemmas for the orientation-randomized lower bound. -/
open scoped BigOperators InnerProductSpace
open MeasureTheory
namespace FiniteHorizon.Dynamic
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {M J : ℕ} {Ω : Type*} [MeasurableSpace Ω]

theorem sum_norm_projection_sq (D : Submodule ℝ V) (b : OrthonormalBasis (Fin M) ℝ V) :
    ∑ i, ‖D.starProjection (b i)‖^2 = Module.finrank ℝ D := by
  let u := stdOrthonormalBasis ℝ D
  calc
    _ = ∑ i, ∑ k, ⟪u k,D.orthogonalProjection (b i)⟫_ℝ^2 := by
      apply Finset.sum_congr rfl
      intro i _
      exact (u.sum_sq_inner_right _).symm
    _ = ∑ k, ∑ i, ⟪(u k : V),b i⟫_ℝ^2 := by
      simp only [Submodule.inner_orthogonalProjection_eq_of_mem_left]
      exact Finset.sum_comm
    _ = ∑ k, ‖(u k : V)‖^2 := by simp only [b.sum_sq_inner_left]
    _ = _ := by
      change ∑ k, ‖u k‖^2 = _
      simp [u.orthonormal.norm_eq_one]

/-- Coordinate-exchangeable row spaces have mean leakage into a fixed basis
coordinate bounded by their number of rows divided by ambient dimension.
Permutation invariance is supplied on the probability space of the rows. -/
theorem exchangeable_rows_mean_projection (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (b : OrthonormalBasis (Fin M) ℝ V) (rows : Ω → Fin J → V) (i : Fin M)
    (D := fun ω => Submodule.span ℝ (Set.range (rows ω)))
    (hi : ∀ k, Integrable (fun ω => ‖(D ω).starProjection (b k)‖^2) ρ)
    (hs : ∀ j, ∃ (U : V ≃ₗᵢ[ℝ] V) (σ : Ω ≃ᵐ Ω), MeasurePreserving σ ρ ρ ∧
      U (b i)=b j ∧ ∀ ω, (D ω).map U.toLinearIsometry.toLinearMap=D (σ ω))
    (hD : ∀ ω, D ω=Submodule.span ℝ (Set.range (rows ω)) := by rfl) :
    (∫ ω, ‖(D ω).starProjection (b i)‖^2 ∂ρ) ≤ (J:ℝ)/M := by
  have hsame (j : Fin M) : (∫ ω, ‖(D ω).starProjection (b i)‖^2 ∂ρ) =
      ∫ ω, ‖(D ω).starProjection (b j)‖^2 ∂ρ := by
    obtain ⟨U,σ,hσ,hu,hd⟩ := hs j
    rw [← hσ.integral_comp' (fun ω => ‖(D ω).starProjection (b j)‖^2)]
    apply integral_congr_ae
    filter_upwards with ω
    rw [← hd, ← hu]
    simpa only [LinearIsometry.norm_map] using
      (congrArg (fun x : V => ‖x‖^2) (U.toLinearIsometry.map_starProjection (D ω) (b i)))
  have ht : (∫ ω, ∑ j, ‖(D ω).starProjection (b j)‖^2 ∂ρ) ≤ (J:ℝ) := by
    have hc : (∫ _ : Ω, (J:ℝ) ∂ρ) = J := by simp
    rw [← hc]
    apply integral_mono (integrable_finset_sum _ (fun j _ => hi j)) (integrable_const _)
    intro ω
    change (∑ j, ‖(D ω).starProjection (b j)‖^2) ≤ (J:ℝ)
    rw [sum_norm_projection_sq (D ω) b, hD]
    have h : Module.finrank ℝ (Submodule.span ℝ (Set.range (rows ω))) ≤ J := by
      simpa only [Fintype.card_fin] using finrank_range_le_card (R:=ℝ) (rows ω)
    exact_mod_cast h
  rw [integral_finset_sum _ (fun j _ => hi j)] at ht
  simp_rw [← hsame] at ht
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at ht
  have hM : 0<(M:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
  exact (le_div_iff₀ hM).mpr (by linarith)

omit [FiniteDimensional ℝ V] in
/-- If the unseen part of the target has a sign-flipping symmetry fixing the
estimator and its visible part, its mean squared norm is an unavoidable loss. -/
theorem reflection_risk_lower (ρ : Measure Ω) (σ : Ω ≃ᵐ Ω) (hs : MeasurePreserving σ ρ ρ)
    (estimate visible hidden : Ω → V)
    (he : ∀ ω, estimate (σ ω)=estimate ω) (hv : ∀ ω, visible (σ ω)=visible ω)
    (hh : ∀ ω, hidden (σ ω) = - hidden ω)
    (hL : Integrable (fun ω => ‖(estimate ω-visible ω)-hidden ω‖^2) ρ)
    (hS : Integrable (fun ω => ‖hidden ω‖^2) ρ) :
    (∫ ω, ‖hidden ω‖^2 ∂ρ) ≤ ∫ ω, ‖(estimate ω-visible ω)-hidden ω‖^2 ∂ρ := by
  let f := fun ω => ‖(estimate ω-visible ω)-hidden ω‖^2
  have hf : Integrable (fun ω => f (σ ω)) ρ := hs.integrable_comp_of_integrable hL
  have hp : (∫ ω, ‖hidden ω‖^2+‖hidden ω‖^2 ∂ρ) ≤ ∫ ω, f ω+f (σ ω) ∂ρ := by
    apply integral_mono (hS.add hS) (hL.add hf)
    intro ω
    change ‖hidden ω‖^2+‖hidden ω‖^2 ≤ _+_
    dsimp only [f]
    rw [he,hv,hh,sub_neg_eq_add,norm_sub_sq_real (estimate ω-visible ω),
      norm_add_sq_real (estimate ω-visible ω)]
    nlinarith [sq_nonneg ‖estimate ω-visible ω‖]
  rw [integral_add hS hS,integral_add hL hf,hs.integral_comp' f] at hp
  linarith

end
end FiniteHorizon.Dynamic
