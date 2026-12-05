import FreeRandomCoupling

open scoped InnerProductSpace
open MeasureTheory ICML.Haar ICML.Plateau
namespace FiniteHorizon.Dynamic
noncomputable section
variable {T : ℕ} {μ L δ h r target prob : ℝ}

private theorem replica_mean_tail {d r : ℝ} (cut J : ℕ)
    (H : ∀ M : ℕ, cut<M → (1-(J:ℝ)/M)*d≤r) : d≤r := by
  by_contra! bad
  obtain ⟨M,hM⟩ := exists_nat_gt (max (cut:ℝ) ((J:ℝ)*d/(d-r)))
  have bound : (cut:ℝ)<M := (le_max_left ..).trans_lt hM
  have pos : (0:ℝ)<M := (Nat.cast_nonneg cut).trans_lt bound
  have hb := H M (by exact_mod_cast bound)
  have de := (div_lt_iff₀ (sub_pos.mpr bad)).mp ((le_max_right ..).trans_lt hM)
  have eqn : (1-(J:ℝ)/M)*d = d - (J:ℝ)*d/M := by ring
  rw [eqn] at hb
  have lt : (J:ℝ)*d/M < d-r := (div_lt_iff₀ pos).mpr (by linarith)
  linarith

private theorem replica_success_tail {p c : ℝ} (cut J : ℕ) (hc : 0<c)
    (H : ∀ M : ℕ, cut<M → p≤((J:ℝ)/M)/c) : p≤0 := by
  by_contra! hp
  obtain ⟨M,hM⟩ := exists_nat_gt (max (cut:ℝ) ((J:ℝ)/(p*c)))
  have bound : (cut:ℝ)<M := (le_max_left ..).trans_lt hM
  have pos : (0:ℝ)<M := (Nat.cast_nonneg cut).trans_lt bound
  have hJ := (div_lt_iff₀ (mul_pos hp hc)).mp ((le_max_right ..).trans_lt hM)
  have hb := (le_div_iff₀ pos).mp ((le_div_iff₀ hc).mp (H M (by exact_mod_cast bound)))
  nlinarith

/-- Every deterministic rule on the replicated hard instance has a coupling
with a fixed common Haar marginal; quantified independently of any seed law. -/
def HasReplicaCouplings (T : ℕ) (μ L δ : ℝ) (hd : 0≤δ) : Prop :=
  ∀ (s M : ℕ), 0<s → 2*T+1<M → ∀ (I : FixedOracle (Multiplicity s) μ L δ)
    (r : FreeRule (Replica s (Multiplicity M)) T), r.Borel →
    ∀ i : Fin M, ReplicaOutputCoupling I i hd (2*T+1) r

theorem randomized_fixed_lower_from_coordinate (hd : 0≤δ)
    (couplings : HasReplicaCouplings T μ L δ hd) (hard : ∃ I : FixedOracle (Multiplicity ((T+1)+(T+1))) μ L δ, ‖I.v‖^2=1 ∧ h ≤ ‖(krylov I.op I.v T)ᗮ.starProjection I.v‖^2)
    (hr : r∈randomFreeFixed T μ L δ) : h≤r := by
  obtain ⟨I,hn,hproj⟩ := hard
  let s := (T+1)+(T+1)
  let n := 2*T+1
  let d := ‖(krylov I.op I.v T)ᗮ.starProjection I.v‖^2
  apply hproj.trans
  apply replica_mean_tail n (n*s)
  intro M hM
  let V := Replica s (Multiplicity M)
  let i : Fin M := ⟨0,by dsimp [n] at hM; omega⟩
  let e := (EuclideanSpace.basisFun (Fin M) ℝ) i
  let F := I.replicate e hd
  obtain ⟨S,m,ν,hν,p,upper⟩ := hr V
  letI := m
  letI := hν
  apply distributional_fixed_lower (probabilityHaar (Orth V)) ν p (rotatedOracle F)
  · intro θ
    change ‖(orthoEquiv θ).symm (signal I.v e)‖^2=1
    rw [LinearIsometryEquiv.norm_map,signal_norm_sq,hn,show ‖e‖=1 from (EuclideanSpace.basisFun (Fin M) ℝ).orthonormal.norm_eq_one i]
    norm_num
  · exact rotated_initial_meas _
  · exact rotated_report_meas _
  · intro z
    exact (coupled_replica_risks I i hd hn (p.rule z) (p.borel z)
      (couplings s M (by dsimp [s]; omega) hM I (p.rule z) (p.borel z) i)).1
  · exact upper

theorem randomized_fixed_lower_from_couplings (gap : μ<L) (hd : 0≤δ)
    (couplings : HasReplicaCouplings T μ L δ hd) (hp : h∈primalValues T μ L δ)
    (hr : r∈randomFreeFixed T μ L δ) : h≤r := by
  exact randomized_fixed_lower_from_coordinate hd couplings (coordinate_hard_instance gap hd hp) hr

/-- With positive success probability uniformly over all dimensions, the
squared target cannot be smaller than any feasible SDP objective. -/
theorem randomized_success_lower_from_coordinate (hd : 0≤δ)
    (couplings : HasReplicaCouplings T μ L δ hd) (hard : ∃ I : FixedOracle (Multiplicity ((T+1)+(T+1))) μ L δ, ‖I.v‖^2=1 ∧ h ≤ ‖(krylov I.op I.v T)ᗮ.starProjection I.v‖^2)
    (ht : 0≤target) (positive : 0<prob) (guar : randomFreeSuccess T μ L δ target prob) : h≤target := by
  obtain ⟨I,hn,hproj⟩ := hard
  let s := (T+1)+(T+1)
  let n := 2*T+1
  let d := ‖(krylov I.op I.v T)ᗮ.starProjection I.v‖^2
  by_contra! bad
  have td : target<d := bad.trans_le hproj
  have pos : 0<d := ht.trans_lt td
  let c := ((d-target)/2)/d
  have hc : 0<c := div_pos (half_pos (sub_pos.mpr td)) pos
  have thresh : target < (1-c)*d := by
    have eqn : c*d=(d-target)/2 := div_mul_cancel₀ _ pos.ne'
    nlinarith
  apply (not_lt_of_ge (replica_success_tail n (n*s) hc ?_)) positive
  intro M hM
  let V := Replica s (Multiplicity M)
  let i : Fin M := ⟨0,by dsimp [n] at hM; omega⟩
  let e := (EuclideanSpace.basisFun (Fin M) ℝ) i
  let F := I.replicate e hd
  obtain ⟨S,m,ν,hν,p,lower⟩ := guar V
  letI := m
  letI := hν
  apply distributional_success_bound (probabilityHaar (Orth V)) ν p (rotatedOracle F)
  · intro θ
    change ‖(orthoEquiv θ).symm (signal I.v e)‖^2=1
    rw [LinearIsometryEquiv.norm_map,signal_norm_sq,hn,show ‖e‖=1 from (EuclideanSpace.basisFun (Fin M) ℝ).orthonormal.norm_eq_one i]
    norm_num
  · exact rotated_initial_meas _
  · exact rotated_report_meas _
  · exact lower
  · intro z
    have bound := (coupled_replica_risks I i hd hn (p.rule z) (p.borel z)
      (couplings s M (by dsimp [s]; omega) hM I (p.rule z) (p.borel z) i)).2 c hc
    exact (measureReal_mono (fun θ (ha : (rotatedOracle F θ).loss (p.rule z)≤target) => ha.trans_lt thresh)).trans bound

theorem randomized_success_lower_from_couplings (gap : μ<L) (hd : 0≤δ)
    (couplings : HasReplicaCouplings T μ L δ hd) (hp : h∈primalValues T μ L δ)
    (ht : 0≤target) (positive : 0<prob) (guar : randomFreeSuccess T μ L δ target prob) : h≤target := by
  exact randomized_success_lower_from_coordinate hd couplings (coordinate_hard_instance gap hd hp) ht positive guar

/-- Given any positive slack, one finite dimension defeats every policy in
that dimension. The selected physical instance can depend on the entire policy
and its seed law, while it is constant with respect to the realized seed.
A clipped expectation also applies to algorithms with infinite raw risk. -/
theorem finite_fixed_witness_from_coordinate (hd : 0≤δ)
    (couplings : HasReplicaCouplings T μ L δ hd) (hard : ∃ I : FixedOracle (Multiplicity ((T+1)+(T+1))) μ L δ, ‖I.v‖^2=1 ∧ h ≤ ‖(krylov I.op I.v T)ᗮ.starProjection I.v‖^2)
    {ε : ℝ} (pos : 0<ε) :
    ∃ s M : ℕ, ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (p : MeasurableFreePolicy S (Replica s (Multiplicity M)) T),
      ∃ F : FixedOracle (Replica s (Multiplicity M)) μ L δ, ‖F.v‖^2=1 ∧
        h-ε < ∫ z,min 1 (F.loss (p.rule z)) ∂ν := by
  obtain ⟨I,hn,hproj⟩ := hard
  let s := (T+1)+(T+1)
  let n := 2*T+1
  let d := ‖(krylov I.op I.v T)ᗮ.starProjection I.v‖^2
  obtain ⟨M,hM,hε⟩ : ∃ M : ℕ, n<M ∧ h-ε<(1-((n*s:ℕ):ℝ)/M)*d := by
    by_contra! hh
    have above := replica_mean_tail n (n*s) hh
    change d≤h-ε at above
    change h≤d at hproj
    linarith
  refine ⟨s,M,?_⟩
  intro S _ ν _ p
  let V := Replica s (Multiplicity M)
  let i : Fin M := ⟨0,by dsimp [n] at hM; omega⟩
  let e := (EuclideanSpace.basisFun (Fin M) ℝ) i
  let F := I.replicate e hd
  let Θ := Orth V
  let ρ := probabilityHaar Θ
  let g : Θ×S→ℝ := fun z => min 1 ((rotatedOracle F z.1).loss (p.rule z.2))
  have mG : Measurable g := measurable_const.min
    (fixedLoss_joint p (rotatedOracle F) (rotated_initial_meas F) (rotated_report_meas F))
  have hG : Integrable g (ρ.prod ν) := by
    apply (integrable_const (1:ℝ)).mono' mG.aestronglyMeasurable
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
    exact min_le_left ..
  have det (z : S) : (1-((n*s:ℕ):ℝ)/M)*d≤∫ u,g (u,z) ∂ρ :=
    (coupled_replica_risks I i hd hn (p.rule z) (p.borel z)
      (couplings s M (by dsimp [s]; omega) hM I (p.rule z) (p.borel z) i)).1
  obtain ⟨u,gu⟩ : ∃ u : Θ, h-ε<∫ z,g (u,z) ∂ν := by
    by_contra! hh
    have A := integral_mono (integrable_const _) hG.swap.integral_prod_left det
    have B := integral_mono hG.integral_prod_left (integrable_const _) hh
    have contra := A.trans (((integral_prod_symm g hG).symm.trans (integral_prod g hG)).le.trans B)
    simp only [integral_const,measureReal_univ_eq_one,one_smul] at contra
    exact hε.not_ge contra
  refine ⟨rotatedOracle F u,?_,gu⟩
  change ‖(orthoEquiv u).symm (signal I.v e)‖^2=1
  rw [LinearIsometryEquiv.norm_map,signal_norm_sq,hn,
    show ‖e‖=1 from (EuclideanSpace.basisFun (Fin M) ℝ).orthonormal.norm_eq_one i]
  norm_num

theorem finite_fixed_witness_from_couplings (gap : μ<L) (hd : 0≤δ)
    (couplings : HasReplicaCouplings T μ L δ hd) (hp : h∈primalValues T μ L δ)
    {ε : ℝ} (pos : 0<ε) :
    ∃ s M : ℕ, ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (p : MeasurableFreePolicy S (Replica s (Multiplicity M)) T),
      ∃ F : FixedOracle (Replica s (Multiplicity M)) μ L δ, ‖F.v‖^2=1 ∧
        h-ε < ∫ z,min 1 (F.loss (p.rule z)) ∂ν := by
  exact finite_fixed_witness_from_coordinate hd couplings (coordinate_hard_instance gap hd hp) pos

theorem randomFree_minimax_from_couplings (hm : 0<μ) (gap : μ<L) (hd : 0≤δ) (hu : δ≤1)
    (couplings : HasReplicaCouplings T μ L δ hd) :
    ∃ h : ℝ, IsGreatest (primalValues T μ L δ) h ∧
      sInf (randomFreeFixed T μ L δ)=h ∧ sInf (randomFreeConditional T μ L δ)=h ∧
      ∀ target prob : ℝ, 0≤target → 0<prob → randomFreeSuccess T μ L δ target prob → h≤target := by
  let v := sSup (primalValues T μ L δ)
  have vv := primal_attained T hm gap hd hu
  have baseLower (r : ℝ) (hr : r∈randomFreeFixed T μ L δ) : v≤r :=
    randomized_fixed_lower_from_couplings gap hd couplings vv.1 hr
  have H (ε : ℝ) (pos : 0<ε) : v+ε∈randomFreeConditional T μ L δ :=
    randomFreeConditional_upper hm gap hd (lt_add_of_pos_right v pos)
  have sub := randomFreeConditional_subset_fixed (T:=T) (μ:=μ) (L:=L) hd
  have A := minimax_limit baseLower (fun ε pos => ⟨_,sub (H ε pos),le_rfl⟩)
  have B := minimax_limit (fun r hr => baseLower r (sub hr)) (fun ε pos => ⟨_,H ε pos,le_rfl⟩)
  exact ⟨v,vv,A.csInf_eq ⟨_,sub (H 1 zero_lt_one)⟩,B.csInf_eq ⟨_,H 1 zero_lt_one⟩,
    fun _ _ ht hpro hg => randomized_success_lower_from_couplings gap hd couplings vv.1 ht hpro hg⟩

end
end FiniteHorizon.Dynamic
