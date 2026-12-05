import HaarPath

set_option maxHeartbeats 3000000
noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ICML.Haar
open FiniteHorizon.Dynamic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {A : Type} [MeasurableSpace A]

theorem apply_meas {P : A→Orth V} {q : A→V} (hp : Measurable P) (hq : Measurable q) :
    Measurable (fun z => orthoEquiv (P z) (q z)) := measurable_ortho_apply.comp (hp.prodMk hq)

theorem src_meas {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ)
    {P : A→Orth V} {q a : A→V} (hp : Measurable P) (hq : Measurable q) (ha : Measurable a) :
    Measurable (fun z => srcUpdate he (P z) (q z) (a z)) :=
  (frame_measurable he).comp ((measurable_selectInput W).comp ((apply_meas hp.inv hq).prodMk (apply_meas hp.inv ha)))

theorem tgt_meas {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ)
    {P : A→Orth V} {b : A→V} (hp : Measurable P) (hb : Measurable b) :
    Measurable (fun z => tgtUpdate he (P z) (b z)) :=
  (frame_measurable he).comp (apply_meas hp.inv hb)

theorem left_meas {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (fw : Bool)
    {P : A→Orth V} {q a b : A→V} (hp : Measurable P) (hq : Measurable q) (ha : Measurable a)
    (hb : Measurable b) : Measurable (fun z => leftUpdate he fw (P z) (q z) (a z) (b z)) := by
  cases fw
  · exact src_meas he hp hq ha
  · exact tgt_meas he hp hb

theorem right_meas {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (fw : Bool)
    {P : A→Orth V} {q a b : A→V} (hp : Measurable P) (hq : Measurable q) (ha : Measurable a)
    (hb : Measurable b) : Measurable (fun z => rightUpdate he fw (P z) (q z) (a z) (b z)) := by
  cases fw
  · exact tgt_meas he hp hb
  · exact src_meas he hp hq ha

theorem readNext_meas (fw : Bool) {P Q : A→Orth V} {q : A→V}
    (hp : Measurable P) (hq : Measurable Q) (hx : Measurable q) :
    Measurable (fun z => readNext fw (P z) (Q z) (q z)) := by
  cases fw
  · exact apply_meas hq (apply_meas hp.inv hx)
  · exact apply_meas hp (apply_meas hq.inv hx)

theorem refined_meas {W : Submodule ℝ V} {e : V}
    {L R : A→fixing W} {k : A→fixing (W ⊔ ℝ ∙ e)} (hl : Measurable L)
    (hr : Measurable R) (hk : Measurable k) : Measurable (fun z => refined (L z) (R z) (k z)) := by
  have hι : Measurable (liftFixing (W:=W) (S:=W ⊔ ℝ ∙ e) le_sup_left) := Measurable.subtype_mk measurable_subtype_coe
  exact (hl.mul (hι.comp hk)).mul hr.inv

structure Stage (fw : ℕ→Bool) (qu : Questions V) (n : ℕ) where
  Ω : Type
  [ms : MeasurableSpace Ω]
  ρ : Measure Ω
  [prob : IsProbabilityMeasure ρ]
  W : Submodule ℝ V
  dim : Module.finrank ℝ W ≤ n
  P : Ω→Orth V
  Q : Ω→Orth V
  obs : Ω→ℕ→V
  raw : Ω→ℕ→V
  mP : Measurable P
  mQ : Measurable Q
  mObs : ∀ i, Measurable (fun z => obs z i)
  mRaw : ∀ i, Measurable (fun z => raw z i)
  uniform : MeasurePreserving (fun p : Ω×fixing W => mixedOrientation (P p.1) (Q p.1) p.2)
    (ρ.prod (probabilityHaar (fixing W))) (probabilityHaar (Orth V))
  iid : MeasurePreserving (fun z i => raw z (i : Fin n).val) ρ (Measure.pi (fun _ => unitBallLaw V))
  good : ∀ᵐ z ∂ρ, GoodPath fw qu n W (P z) (Q z) (obs z) (raw z)

attribute [instance] Stage.ms Stage.prob

end ICML.Haar
