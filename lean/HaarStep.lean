import HaarStage
import HaarBasis

set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ICML.Haar
open FiniteHorizon.Dynamic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem random_frame_ball {A : Type} [MeasurableSpace A] (ρ : Measure A) [IsProbabilityMeasure ρ]
    (P : A→Orth V) (hp : Measurable P) :
    MeasurePreserving (fun z : A×V => orthoEquiv (P z.1)⁻¹ z.2) (ρ.prod (unitBallLaw V)) (unitBallLaw V) := by
  have h := (MeasurePreserving.id ρ).skew_product (μc:=unitBallLaw V)
    (g:=fun a b => orthoEquiv (P a)⁻¹ b) (apply_meas (hp.comp measurable_fst).inv measurable_snd)
    (ae_of_all _ fun a => (unitBallLaw_preserving (orthoEquiv (P a)⁻¹)).map_eq)
  exact measurePreserving_snd.comp h

def extendStage {fw : ℕ→Bool} {qu : Questions V} {n : ℕ} (s : Stage fw qu n)
    (mq : Measurable (qu n)) (room : n<Module.finrank ℝ V) : Stage fw qu (n+1) := by
  classical
  let B := unitBallLaw V
  let newLaw := (s.ρ.prod B).prod B
  let Z := (s.Ω×V)×V
  have axis := exists_unit_complement s.W (s.dim.trans_lt room)
  let e := axis.choose
  have he : e∈s.Wᗮ := axis.choose_spec.1
  have hn : ‖e‖=1 := axis.choose_spec.2
  let K := s.W⊔(ℝ ∙ e)
  let μ := probabilityHaar (fixing s.W)
  let ν := probabilityHaar (fixing K)
  let q := fun z : s.Ω => qu n (fun j => s.obs z j.val)
  have qm : Measurable q := mq.comp (measurable_pi_lambda _ fun j => s.mObs j.val)
  let L := fun z : Z => leftUpdate he (fw n) (s.P z.1.1) (q z.1.1) z.1.2 z.2
  let R := fun z : Z => rightUpdate he (fw n) (s.Q z.1.1) (q z.1.1) z.1.2 z.2
  let P := fun z : Z => s.P z.1.1 * (L z).val
  let Q := fun z : Z => s.Q z.1.1 * (R z).val
  let answer := fun z : Z => readNext (fw n) (P z) (Q z) (q z.1.1)
  let newRaw := fun z : Z => heldRaw (fw n) z.1.2 z.2
  let obs := fun z : Z => Function.update (s.obs z.1.1) n (answer z)
  let raw := fun z : Z => Function.update (s.raw z.1.1) n (newRaw z)
  have mh : Measurable (fun z : Z => z.1.1) := measurable_fst.comp measurable_fst
  have ma : Measurable (fun z : Z => z.1.2) := measurable_snd.comp measurable_fst
  have mb : Measurable (fun z : Z => z.2) := measurable_snd
  have ml : Measurable L := left_meas he (fw n) (s.mP.comp mh) (qm.comp mh) ma mb
  have mr : Measurable R := right_meas he (fw n) (s.mQ.comp mh) (qm.comp mh) ma mb
  have mp : Measurable P := (s.mP.comp mh).mul (measurable_subtype_coe.comp ml)
  have mQ : Measurable Q := (s.mQ.comp mh).mul (measurable_subtype_coe.comp mr)
  have mo : Measurable answer := readNext_meas (fw n) mp mQ (qm.comp mh)
  have mx : Measurable newRaw := by cases ht : fw n <;> simp only [newRaw,heldRaw,ht] <;> assumption
  refine { Ω := Z, ρ := newLaw, W := K, dim := (finrank_extend_le s.W e).trans (Nat.succ_le_succ s.dim)
           P := P, Q := Q, obs := obs, raw := raw, mP := mp, mQ := mQ, mObs := ?_, mRaw := ?_,
           uniform := ?_, iid := ?_, good := ?_ }
  · intro i
    by_cases h : i=n
    · subst i; simpa only [obs,Function.update_self] using mo
    · simpa only [obs,Function.update_of_ne h] using (s.mObs i).comp mh
  · intro i
    by_cases h : i=n
    · subst i; simpa only [raw,Function.update_self] using mx
    · simpa only [raw,Function.update_of_ne h] using (s.mRaw i).comp mh
  · let combine := fun z : (s.Ω×V) × (V×fixing K) => refined
      (L ((z.1.1,z.1.2),z.2.1)) (R ((z.1.1,z.1.2),z.2.1)) z.2.2
    have mc : Measurable combine := by
      have rep : Measurable (fun z : (s.Ω×V) × (V×fixing K) => (z.1,z.2.1)) :=
        measurable_fst.prodMk (measurable_fst.comp measurable_snd)
      exact refined_meas (ml.comp rep) (mr.comp rep) (measurable_snd.comp measurable_snd)
    have sk := (show MeasurePreserving Prod.fst (s.ρ.prod B) s.ρ from measurePreserving_fst).skew_product
      (μc:=B.prod ν) (μd:=μ) (g:=fun h v => combine (h,v)) mc
      (ae_of_all _ fun h => (refined_law he hn (fw n) (s.P h.1) (s.Q h.1) (q h.1) h.2).map_eq)
    have iso := measurePreserving_prodAssoc (s.ρ.prod B) B ν
    have result := s.uniform.comp (sk.comp iso)
    convert result using 1
    funext z
    exact orientation_refined _ _ _ _ _
  · have eqn (z : Z) : (fun i : Fin (n+1) => raw z i.val)=
        Fin.snoc (fun i : Fin n => s.raw z.1.1 i.val) (newRaw z) := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [raw,Fin.val_last,Function.update_self,Fin.snoc_last]
      · rw [Fin.snoc_castSucc]
        exact Function.update_of_ne j.isLt.ne _ _
    rw [show (fun (z : Z) (i : Fin (n+1)) => raw z i.val)=_ from funext eqn]
    cases ht : fw n
    · simpa only [newRaw,heldRaw,ht] using snoc_first_draw s.iid
    · simpa only [newRaw,heldRaw,ht] using snoc_second_draw s.iid
  · have orig : MeasurePreserving (fun z : Z => z.1.1) newLaw s.ρ := measurePreserving_fst.comp measurePreserving_fst
    have ball : MeasurePreserving (fun z : Z => orthoEquiv (s.P z.1.1)⁻¹ (newRaw z)) newLaw B := by
      cases ht : fw n
      · simpa only [newRaw,heldRaw,ht] using (random_frame_ball s.ρ s.P s.mP).comp
          (show MeasurePreserving Prod.fst newLaw (s.ρ.prod B) from measurePreserving_fst)
      · simpa only [newRaw,heldRaw,ht] using
          random_frame_ball (s.ρ.prod B) (fun z : s.Ω×V => s.P z.1) (s.mP.comp measurable_fst)
    filter_upwards [orig.quasiMeasurePreserving.ae s.good,ball.quasiMeasurePreserving.ae (radius_ae he hn)]
      with z good nonzero
    exact good_next he hn fw qu n (s.P z.1.1) (s.Q z.1.1) (s.obs z.1.1) (s.raw z.1.1) good z.1.2 z.2 nonzero

end ICML.Haar
