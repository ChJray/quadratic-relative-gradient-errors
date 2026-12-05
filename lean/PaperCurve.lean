import PaperGreenRate
import FreeRandomEqualMain

noncomputable section
namespace ICML.Paper
open QuadraticRate QuadraticRate.ExteriorChart FiniteHorizon.Dynamic MeasureTheory Filter Topology

theorem paperRate_pos {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hu : δ<1) :
    0<paperRate hm hg δ := by
  unfold paperRate
  split
  · exact (greenRate_bounds hm hg ‹0<δ› hu).1
  · exact div_pos (sub_pos.mpr (Real.sqrt_lt_sqrt hm.le hg)) (by positivity)

/-- The distance in the changing, deterministic span game. Equivalent games
are connected below via the attained primal optimum at the same horizon. -/
def distanceRatio (T : ℕ) (μ L δ : ℝ) := Real.sqrt (sInf (changingGuarantees T μ L δ))

theorem manuscript_envelope {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ) (hu : δ<1) (T : ℕ) :
    let r := paperRate hm hg δ
    r^T ≤ distanceRatio T μ L δ ∧ distanceRatio T μ L δ ≤ 14*r^T := by
  rcases hd.eq_or_lt with rfl|pos
  · let r := (Real.sqrt L-Real.sqrt μ)/(Real.sqrt L+Real.sqrt μ)
    have rr : 0≤r := div_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt hg.le)) (by positivity)
    have h := ICML.NoiselessRate.noiseless_envelope hm hg T
    have q : 2*r^T/(1+r^(2*T))≤14*r^T :=
      (div_le_self (by positivity) (by linarith [pow_nonneg rr (2*T)])).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg rr T))
    simpa [paperRate,distanceRatio,r] using And.intro h.1 (h.2.trans q)
  · simpa only [paperRate,dif_pos pos,distanceRatio] using (physical_fourteen hm hg pos hu T).2

/-- The same numerical bound, with no analyticity or polynomial hypotheses,
for conditional deterministic-span upper and fixed unrestricted randomized lower. -/
theorem manuscript_random_and_conditional {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L)
    (hd : 0≤δ) (hu : δ<1) (T : ℕ) :
    let r := paperRate hm hg δ
    r^T ≤ Real.sqrt (sInf (randomFreeFixed T μ L δ)) ∧
    Real.sqrt (sInf (conditionalSpanGuarantees T μ L δ)) ≤ 14*r^T ∧
    Real.sqrt (sInf (randomFreeConditional T μ L δ))=distanceRatio T μ L δ := by
  obtain ⟨h,_,_,_,_,a,b,_,c,_,d,_⟩ := finite_horizon_all_curvatures T hm hg.le hd hu.le
  have H := manuscript_envelope hm hg hd hu T
  simpa only [distanceRatio,a,b,c,d] using And.intro H.1 (And.intro H.2 (rfl : Real.sqrt h=Real.sqrt h))

theorem manuscript_root {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ) (hu : δ<1) :
    Tendsto (fun T : ℕ => (distanceRatio T μ L δ)^((T:ℝ)⁻¹)) atTop (𝓝 (paperRate hm hg δ)) :=
  ICML.NoiselessRate.root_sandwich (paperRate_pos hm hg hu).le (k:=14) (by norm_num) _
    (fun T => (manuscript_envelope hm hg hd hu T).1) (fun T => (manuscript_envelope hm hg hd hu T).2)

/-- Finite dimension chosen before the randomized policy. The fixed oracle
is chosen before the realized private seed. Even the bounded clipped loss
has RMS strictly above the stated distance minus the requested slack. -/
theorem manuscript_finite_witness {μ L δ ε : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0≤δ)
    (hu : δ<1) (T : ℕ) (he : 0<ε) :
    ∃ s M : ℕ, ∀ (S : Type) [MeasurableSpace S] (ν : Measure S) [IsProbabilityMeasure ν]
      (p : MeasurableFreePolicy S (Replica s (Multiplicity M)) T),
      ∃ F : FixedOracle (Replica s (Multiplicity M)) μ L δ, ‖F.v‖^2=1 ∧
        (paperRate hm hg δ)^T-ε < Real.sqrt (∫ z,min 1 (F.loss (p.rule z)) ∂ν) := by
  let r := (paperRate hm hg δ)^T
  have rp : 0<r := pow_pos (paperRate_pos hm hg hu) _
  obtain ⟨h,hmax,_,_,_,val,_⟩ := finite_horizon_all_curvatures T hm hg.le hd hu.le
  have lo := (manuscript_envelope hm hg hd hu T).1
  change r ≤ Real.sqrt (sInf (changingGuarantees T μ L δ)) at lo
  rw [val] at lo
  have hnn : 0≤h := by
    by_contra! ht
    exact rp.not_ge (lo.trans_eq (Real.sqrt_eq_zero_of_nonpos ht.le))
  have hlo : r^2≤h := (Real.sq_sqrt hnn) ▸ pow_le_pow_left₀ rp.le lo 2
  let m := max 0 (r-ε)
  have ml : m<r := max_lt rp (sub_lt_self r he)
  have mn : 0≤m := le_max_left .. 
  have gap : 0< h-m^2 := sub_pos.mpr (((sq_lt_sq₀ mn rp.le).mpr ml).trans_le hlo)
  obtain ⟨s,M,H⟩ := finite_fixed_randomized_witness hg hd hmax.1 gap
  refine ⟨s,M,?_⟩
  intro S _ ν _ p
  obtain ⟨F,unit,loss⟩ := H S ν p
  rw [sub_sub_cancel] at loss
  exact ⟨F,unit,(le_max_right ..).trans_lt ((Real.lt_sqrt mn).mpr loss)⟩

#print axioms manuscript_envelope
#print axioms manuscript_random_and_conditional
#print axioms manuscript_root
#print axioms manuscript_finite_witness
end ICML.Paper
