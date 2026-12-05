import FaberVerifiedLeastBudget
import FreeRandomSuccessUpper

noncomputable section
open scoped InnerProductSpace ENNReal
open MeasureTheory Set
namespace FiniteHorizon.Dynamic

/-- A fixed affine report produces an admissible transcript for every
seed. Restricting the adversary to these transcripts preserves success. -/
theorem randomPointwiseSuccess.fixed {T : ℕ} {μ L δ target prob : ℝ} (hd : 0≤δ)
    (hr : randomPointwiseSuccess T μ L δ target prob) : randomFreeSuccess T μ L δ target prob := by
  intro V _ _ _ _ _
  obtain ⟨S,m,ν,hν,p,hp⟩ := hr V
  letI := m
  letI := hν
  refine ⟨S,m,ν,hν,p,?_⟩
  intro I
  let d := fun s => freeAnswers (p.rule s) I.report
  have hf : Measurable (fun z : Unit×V => I.report z.2) :=
    ((I.A+I.E.comp I.A).continuous_of_finiteDimensional.measurable).comp
      (measurable_const.add measurable_snd)
  apply hp S ν id (MeasurePreserving.id ν) I.A I.v d I.symmetric I.curvature
  · intro j _
    exact ((freeAnswers_joint p (fun _ : Unit => I.report) hf j).comp
      (measurable_const (a:=()).prodMk measurable_id)).aestronglyMeasurable
  · intro j _
    filter_upwards with s
    let g := I.A (I.v + (p.rule s).ask j (fun i => d s i.val))
    have eqn : d s j = g + I.E g := by
      change freeAnswers (p.rule s) I.report j=_
      rw [freeAnswers]
      rfl
    change ‖d s j-g‖^2 ≤ δ^2*‖g‖^2
    rw [eqn,add_sub_cancel_left]
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd (norm_nonneg _))).2 (I.budget g)

end FiniteHorizon.Dynamic

namespace QuadraticRate.ExteriorChart
open Real FiniteHorizon.Dynamic ICML.PlateauSharp

/-- Least budget with the specified success probability uniformly over
finite dimensions and all admissible changing pointwise errors. -/
def pointwiseSuccessTime (μ L δ ε prob : ℝ) : ℕ :=
  sInf {n : ℕ | randomPointwiseSuccess n μ L δ (ε^2) prob}

/-- Least budget with the same confidence on fixed affine reports. -/
def fixedSuccessTime (μ L δ ε prob : ℝ) : ℕ :=
  sInf {n : ℕ | randomFreeSuccess n μ L δ (ε^2) prob}

/-- Both fixed and changing pointwise-oracle models have the claimed
complexity for unrestricted Borel randomized algorithms. Both minima are
attained. The absolute constants even work simultaneously for all positive
confidence levels through one. -/
theorem uniform_success_times {μ L δ ε prob : ℝ} (hm : 0<μ) (hk : 2*μ≤L)
    (hd : 0≤δ) (hu : δ<1) (he : 0<ε) (he1 : ε≤1/2) (hp : 0<prob) (hp1 : prob≤1) :
    let K := (L/μ)*(1+δ)/(1-δ)
    let b := K^(exponent δ)*log (1/ε)
    let F := fixedSuccessTime μ L δ ε prob
    let D := pointwiseSuccessTime μ L δ ε prob
    b/16≤(F:ℝ) ∧ F≤D ∧ (D:ℝ)≤(1345/log 2)*b ∧
      randomFreeSuccess F μ L δ (ε^2) prob ∧ randomPointwiseSuccess D μ L δ (ε^2) prob := by
  intro K b F D
  have gap : μ<L := by linarith
  obtain ⟨T,cap,strict,_,_⟩ := uniform_accuracy_budget hm gap hd hu he he1
  let S := {n : ℕ | randomPointwiseSuccess n μ L δ (ε^2) prob}
  let H := {n : ℕ | randomFreeSuccess n μ L δ (ε^2) prob}
  have hit : T∈S := pointwise_success_above_primal hm gap hd hp1
    (strict.trans_lt (by nlinarith only [sq_pos_of_pos he]))
  have sub : S⊆H := fun _ hx => randomPointwiseSuccess.fixed hd hx
  have d : D∈S := Nat.sInf_mem (show S.Nonempty from ⟨T,hit⟩)
  have f : F∈H := Nat.sInf_mem (show H.Nonempty from ⟨T,sub hit⟩)
  have low := QuadraticRate.Lens.uniform_randomized_success_budget hm hk hd hu he hp F f
  exact ⟨(div_le_iff₀ (by norm_num : (0:ℝ)<16)).mpr (by simpa [b,K,mul_comm] using low),
    Nat.sInf_le (sub d),((show (D:ℝ)≤(T:ℝ) by exact_mod_cast (Nat.sInf_le (s:=S) hit))).trans
      (by simpa [b,K,mul_assoc] using cap),f,d⟩

#print axioms uniform_success_times
end QuadraticRate.ExteriorChart
