import FreeRandomEqualMoments
import FreeRandomEnd
import FreeRandomMain
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory ICML.Plateau ICML.FirstImprovement
namespace FiniteHorizon.Dynamic
noncomputable section
variable {μ δ : ℝ}

theorem equal_coordinate_hard_instance {T : ℕ} {h : ℝ} (nonneg : 0≤δ)
    (hp : h ∈ primalValues T μ μ δ) :
    ∃ I : FixedOracle (Multiplicity ((T+1)+(T+1))) μ μ δ,
      ‖I.v‖^2=1 ∧ h ≤ ‖(krylov I.op I.v T)ᗮ.starProjection I.v‖^2 := by
  obtain ⟨A,E,v,sym,cur,err,hn,hp⟩ := equal_standard_hard_instance μ δ h nonneg hp
  let I : FixedOracle (HardSpace T) μ μ δ := ⟨A,E,v,sym,cur,err⟩
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m:=T+1) (n:=T+1))
  let F := I.transport U
  let K := krylov F.op F.v T
  refine ⟨F,?_,?_⟩
  · change ‖U v‖^2=1
    rwa [U.norm_map]
  have mem : - K.starProjection F.v ∈ K := K.neg_mem (K.orthogonalProjection F.v).prop
  obtain ⟨c,hc⟩ := ICML.Cert.coefficients_of_krylov F.op F.v T mem
  have wire : weightedPrefix c (fun i => powers F.op F.v (i+1)) T =
      U (weightedPrefix c (fun i => powers I.op I.v (i+1)) T) := by
    simp only [weightedPrefix,map_sum,map_smul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun z => c i • z) (I.transport_powers U (i+1)))
  have res := K.starProjection_add_starProjection_orthogonal F.v
  have e : Kᗮ.starProjection F.v = U (v + weightedPrefix c (fun i => powers I.op I.v (i+1)) T) := by
    rw [map_add,← wire,← hc]
    change Kᗮ.starProjection F.v = F.v + -K.starProjection F.v
    rw [← sub_eq_add_neg]
    exact eq_sub_of_add_eq' res
  change h ≤ ‖Kᗮ.starProjection F.v‖^2
  rw [e,U.norm_map]
  exact hp c

theorem equal_free_fixed_lower {T : ℕ} {μ δ h r : ℝ} (hd : 0≤δ)
    (hp : h ∈ primalValues T μ μ δ) (hr : r ∈ freeFixedGuarantees T μ μ δ) : h≤r := by
  obtain ⟨A,E,v,hs,hb,he,hn,hpoly⟩ := equal_standard_hard_instance μ δ h hd hp
  let A₀ := paddedOp (T:=T) A μ
  let E₀ := paddedOp (T:=T) E 0
  let o := pad T v
  obtain ⟨rule,bound⟩ := hr (Padded (HardSpace T) T)
  obtain ⟨U,d,hreply,hfin⟩ := padded_transcript (A+E.comp A) μ v rule
  let v' := U.symm o
  let I : FixedOracle (Padded (HardSpace T) T) μ μ δ :=
    ⟨A₀,E₀,o,padded_symmetric A μ hs,padded_curvature A μ μ le_rfl hb,padded_error E δ hd he⟩
  let F := I.transport U.symm
  have hv : U v'=o := U.apply_symm_apply _
  have hvnorm : ‖v'‖^2=1 := by simpa [v',o,pad,WithLp.norm_toLp_fst] using hn
  have hup := bound F.A F.E F.v d F.symmetric F.curvature F.budget (by
    intro j hj
    change d j = (I.transport U.symm).report (rule.asked d j)
    rw [I.transport_report]
    apply U.injective
    rw [U.apply_symm_apply,hreply j hj]
    change paddedOp (A+E.comp A) μ _ = (A₀+E₀.comp A₀) _
    exact congrArg (fun B : Module.End ℝ (Padded (HardSpace T) T) => B (o+U (rule.asked d j)))
      (padded_report A E μ).symm)
  change ‖v'+rule.finish _‖^2 ≤ r*‖v'‖^2 at hup
  let out := rule.finish (fun i => d i.val)
  obtain ⟨c,hc⟩ := ICML.Cert.coefficients_of_krylov _ _ _ hfin
  have hlo := hpoly c
  rw [←hc] at hlo
  have hnorm : ‖v+(U out).fst‖ ≤ ‖v'+out‖ := by
    rw [← U.norm_map (v'+out),map_add,hv]
    exact WithLp.norm_fst_le (p:=2) _ (o+U out)
  have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2 hnorm
  rw [hvnorm,mul_one] at hup
  exact hlo.trans (hsq.trans hup)

theorem equal_seeded_lower_of_primal {T : ℕ} {μ δ h r : ℝ} (hδ : 0≤δ)
    (hp : h ∈ primalValues T μ μ δ) (hr : r ∈ seededSpanGuarantees T μ μ δ) : h ≤ r := by
  obtain ⟨A,E,v,hs,hb,he,hn,hpoly⟩ := equal_standard_hard_instance μ δ h hδ hp
  obtain ⟨S,m,ν,hν,rules,hm,hmethod⟩ := hr (HardSpace T)
  letI := m
  letI := hν
  let B := A+E.comp A
  let d := fun s => answerTape (rules s) B v
  let x := fun s (j : ℕ) => (rules s).ask j (fun i => d s i.val)
  have ans (s : S) (j : ℕ) : d s j = B (v+x s j) := by
    change answerTape (rules s) B v j = _
    rw [answerTape]
  have hi := fun j hj => hm B v j hj
  let hist := fun _ : ℕ => (⟨m,le_rfl⟩ : {m' : MeasurableSpace S // m'≤m})
  obtain ⟨hint,hu⟩ := hmethod S ν id (MeasurePreserving.id ν) hist A v d hs hb hi (by
    intro j hj event hme
    apply lintegral_mono
    intro s
    apply ENNReal.ofReal_le_ofReal
    change ‖d s j-A (v+x s j)‖^2 ≤ δ^2 * ‖A (v+x s j)‖^2
    rw [ans,show B (v+x s j)=A (v+x s j)+E (A (v+x s j)) by rfl,add_sub_cancel_left]
    simpa only [mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hδ (norm_nonneg _))).2 (he (A (v+x s j))))
  have hlo : (∫ _ : S, h ∂ν) ≤ ∫ s, ‖v+(rules s).finish (fun i => d s i.val)‖^2 ∂ν := by
    apply integral_mono (integrable_const h) hint
    intro s
    exact ICML.Cert.fixed_lower_to_transcripts B v T h hpoly (x s) (d s)
      (fun j _ => (rules s).ask_mem j (d s)) (fun j _ => ans s j) _ ((rules s).finish_mem (d s))
  simpa only [integral_const,measureReal_univ_eq_one,one_smul,hn,mul_one] using hlo.trans hu

end
end FiniteHorizon.Dynamic
