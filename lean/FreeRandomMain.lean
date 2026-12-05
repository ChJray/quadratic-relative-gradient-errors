import HaarCoupling
import FreeRandomBridge
import FreeRandomPointwise
import PaperMain

/-! Main manuscript entry points for the unrestricted measurable randomized game.
The lower and upper quantities in Lean are squared relative distances. -/
open scoped InnerProductSpace
open MeasureTheory
namespace FiniteHorizon.Dynamic
noncomputable section

theorem all_replica_couplings (T : ℕ) {μ L δ : ℝ} (hd : 0≤δ) :
    HasReplicaCouplings T μ L δ hd :=
  couplings_of_dual_program T hd (fun _ _ _ _ _ _ => ICML.Haar.dual_coupling)

end
end FiniteHorizon.Dynamic

namespace ICML.Paper
open FiniteHorizon.Dynamic

/-- The unrestricted measurable randomized minimax value for each oracle
class is exactly the attained three-moment SDP in the supremum over finite
dimensions. Positive success probability on every fixed instance also requires
a target at least as large as that value. -/
theorem randomized_finite_horizon (T : ℕ) {μ L δ : ℝ} (hm : 0<μ) (gap : μ<L)
    (hd : 0≤δ) (hu : δ≤1) :
    ∃ h : ℝ, IsGreatest (primalValues T μ L δ) h ∧
      sInf (randomFreeFixed T μ L δ)=h ∧ sInf (randomFreeChanging T μ L δ)=h ∧
      sInf (randomFreeConditional T μ L δ)=h ∧
      ∀ target prob : ℝ, 0≤target → 0<prob → randomFreeSuccess T μ L δ target prob → h≤target := by
  let cpl := all_replica_couplings T (μ:=μ) (L:=L) hd
  obtain ⟨h,hg,hf,hr,hp⟩ := randomFree_minimax_from_couplings hm gap hd hu cpl
  have up (ε : ℝ) (he : 0<ε) : h+ε∈randomFreeChanging T μ L δ :=
    randomFreeConditional_subset_changing (randomFreeConditional_upper hm gap hd
      (by rw [hg.csSup_eq]; exact lt_add_of_pos_right h he))
  have lo (r : ℝ) (mem : r∈randomFreeChanging T μ L δ) : h≤r :=
    randomized_fixed_lower_from_couplings gap hd cpl hg.1 (randomFreeChanging_subset_fixed hd mem)
  have glb := minimax_limit lo (fun ε pos => ⟨_,up ε pos,le_rfl⟩)
  exact ⟨h,hg,hf,glb.csInf_eq ⟨_,up 1 zero_lt_one⟩,hr,hp⟩

/-- An arbitrary positive SDP slack fixes one finite ambient dimension.
Every randomized algorithm in that dimension has one unit-displacement hard
instance independent of its realized coins. Clipped loss covers infinite RMS. -/
theorem finite_fixed_randomized_witness {T : ℕ} {μ L δ h ε : ℝ} (gap : μ<L) (hd : 0≤δ)
    (hp : h∈primalValues T μ L δ) (pos : 0<ε) :
    ∃ s M : ℕ, ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (p : MeasurableFreePolicy S (Replica s (Multiplicity M)) T),
      ∃ F : FixedOracle (Replica s (Multiplicity M)) μ L δ, ‖F.v‖^2=1 ∧
        h-ε < ∫ z,min 1 (F.loss (p.rule z)) ∂ν :=
  finite_fixed_witness_from_couplings gap hd (all_replica_couplings T hd) hp pos

/-- The manuscript's positive-confidence obstruction on genuine fixed affine
oracles, including arbitrary Borel queries, arbitrary Borel output and private
coins. One cannot uniformly reach a smaller squared target. -/
theorem finite_randomized_success_floor {T : ℕ} {μ L δ h target prob : ℝ}
    (gap : μ<L) (hd : 0≤δ) (hp : h∈primalValues T μ L δ)
    (ht : 0≤target) (pos : 0<prob) (guar : randomFreeSuccess T μ L δ target prob) : h≤target :=
  randomized_success_lower_from_couplings gap hd (all_replica_couplings T hd) hp ht pos guar

end ICML.Paper
