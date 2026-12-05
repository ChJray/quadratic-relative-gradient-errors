import FreeRandomEqualLower
import FreeRandomEqualLimit
import EqualCurvatureSteps

/-! Full endpoint `μ = L` of the finite-horizon minimax theorem. -/
open MeasureTheory
noncomputable section
namespace ICML.Paper
open FiniteHorizon.Dynamic

/-- The SDP attains the exact squared disk factor, including zero queries,
zero error, and full relative error. All nine finite-horizon games have that
same value; every positive-confidence uniform target is at least that value. -/
theorem equal_curvature_games (T : ℕ) {μ δ : ℝ} (hm : 0<μ) (hd : 0≤δ) (hu : δ≤1) :
    IsGreatest (primalValues T μ μ δ) (δ^(2*T)) ∧
    sInf (freeFixedGuarantees T μ μ δ)=δ^(2*T) ∧
    sInf (freeChangingGuarantees T μ μ δ)=δ^(2*T) ∧
    sInf (fixedGuarantees T μ μ δ)=δ^(2*T) ∧
    sInf (changingGuarantees T μ μ δ)=δ^(2*T) ∧
    sInf (conditionalSpanGuarantees T μ μ δ)=δ^(2*T) ∧
    sInf (seededSpanGuarantees T μ μ δ)=δ^(2*T) ∧
    sInf (randomFreeFixed T μ μ δ)=δ^(2*T) ∧
    sInf (randomFreeChanging T μ μ δ)=δ^(2*T) ∧
    sInf (randomFreeConditional T μ μ δ)=δ^(2*T) ∧
    ∀ target prob : ℝ, 0≤target → 0<prob → randomFreeSuccess T μ μ δ target prob →
      δ^(2*T)≤target := by
  let v := δ^(2*T)
  have pv : v∈primalValues T μ μ δ := equal_disk_primal T hm hd hu
  have cu := equal_conditional_span T hm hd
  have ru := equal_random_conditional T hm hd
  have change := conditional_span_subset_changing μ μ δ cu
  have fc : changingGuarantees T μ μ δ ⊆ freeChangingGuarantees T μ μ δ := by
    intro r hr V _ _ _
    obtain ⟨a,ha⟩ := hr V
    exact ⟨⟨a.ask,a.finish⟩,ha⟩
  have ff : fixedGuarantees T μ μ δ ⊆ freeFixedGuarantees T μ μ δ := by
    intro r hr V _ _ _
    obtain ⟨a,ha⟩ := hr V
    exact ⟨⟨a.ask,a.finish⟩,ha⟩
  have cf := free_changing_subset_fixed (T:=T) (μ:=μ) (L:=μ) hd
  have opt := cf (fc change)
  have lower (r : ℝ) (mem : r∈freeFixedGuarantees T μ μ δ) : v≤r :=
    equal_free_fixed_lower hd pv mem
  have hard := equal_coordinate_hard_instance hd pv
  have couple := all_replica_couplings T (μ:=μ) (L:=μ) hd
  have rlow (r : ℝ) (mem : r∈randomFreeFixed T μ μ δ) : v≤r :=
    randomized_fixed_lower_from_coordinate hd couple hard mem
  have csub := changing_subset_fixed T μ μ δ hd
  have rc := randomFreeConditional_subset_changing (T:=T) (μ:=μ) (L:=μ) (δ:=δ)
  have rf := randomFreeChanging_subset_fixed (T:=T) (μ:=μ) (L:=μ) hd
  have out (S : Set ℝ) (mem : v∈S) (floor : ∀ r∈S, v≤r) : sInf S=v :=
    (show IsLeast S v from ⟨mem,floor⟩).csInf_eq
  exact ⟨⟨pv,fun _ hp => equal_free_fixed_lower hd hp opt⟩,
    out _ opt lower,
    out _ (fc change) (fun r h => lower r (cf h)),
    out _ (csub change) (fun r h => lower r (ff h)),
    out _ change (fun r h => lower r (cf (fc h))),
    out _ cu (fun r h => lower r (cf (fc (conditional_span_subset_changing μ μ δ h)))),
    out _ (conditional_subset_seeded T μ μ δ cu) (fun _ h => equal_seeded_lower_of_primal hd pv h),
    out _ (rf (rc ru)) rlow,
    out _ (rc ru) (fun r h => rlow r (rf h)),
    out _ ru (fun r h => rlow r (rf (rc h))),
    fun _ _ ht pp guar => randomized_success_lower_from_coordinate hd couple hard ht pp guar⟩

/-- The finite-horizon statement with its closed curvature interval. -/
theorem finite_horizon_all_curvatures (T : ℕ) {μ L δ : ℝ} (hm : 0<μ) (gap : μ≤L)
    (hd : 0≤δ) (hu : δ≤1) :
    ∃ h : ℝ, IsGreatest (primalValues T μ L δ) h ∧
      sInf (freeFixedGuarantees T μ L δ)=h ∧ sInf (freeChangingGuarantees T μ L δ)=h ∧
      sInf (fixedGuarantees T μ L δ)=h ∧ sInf (changingGuarantees T μ L δ)=h ∧
      sInf (conditionalSpanGuarantees T μ L δ)=h ∧ sInf (seededSpanGuarantees T μ L δ)=h ∧
      sInf (randomFreeFixed T μ L δ)=h ∧ sInf (randomFreeChanging T μ L δ)=h ∧
      sInf (randomFreeConditional T μ L δ)=h ∧
      ∀ target prob : ℝ, 0≤target → 0<prob → randomFreeSuccess T μ L δ target prob → h≤target := by
  rcases gap.eq_or_lt with rfl | strict
  · exact ⟨_,equal_curvature_games T hm hd hu⟩
  obtain ⟨h,maxh,a,b,c,d,e,f⟩ := finite_horizon T hm strict hd hu
  obtain ⟨j,maxj,g,i,k,m⟩ := randomized_finite_horizon T hm strict hd hu
  obtain rfl := maxj.unique maxh
  exact ⟨_,maxh,a,b,c,d,e,f,g,i,k,m⟩

/-- A finite ambient dimension (chosen before the policy) witnesses every
positive slack, including when the two curvature bounds coincide. -/
theorem finite_fixed_randomized_witness_closed {T : ℕ} {μ L δ h ε : ℝ} (gap : μ≤L)
    (hd : 0≤δ) (hp : h∈primalValues T μ L δ) (pos : 0<ε) :
    ∃ s M : ℕ, ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (p : MeasurableFreePolicy S (Replica s (Multiplicity M)) T),
      ∃ F : FixedOracle (Replica s (Multiplicity M)) μ L δ, ‖F.v‖^2=1 ∧
        h-ε < ∫ z,min 1 (F.loss (p.rule z)) ∂ν := by
  rcases gap.eq_or_lt with rfl | strict
  · exact finite_fixed_witness_from_coordinate hd (all_replica_couplings T hd)
      (equal_coordinate_hard_instance hd hp) pos
  · exact finite_fixed_randomized_witness strict hd hp pos

end ICML.Paper
