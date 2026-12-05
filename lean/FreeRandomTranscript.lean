import HaarQuery
import FreeRandomCoupling

/-! A free oracle transcript as a sequence of alternating orientation and
inverse-orientation evaluations. The final output uses one forward evaluation. -/
open scoped InnerProductSpace
open MeasureTheory ICML.Haar
namespace FiniteHorizon.Dynamic
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] {T s M : ℕ} {μ L δ : ℝ}

def oracleForward (a : ℕ) : Bool := decide (a%2=0)

def oracleAsk (r : FreeRule V T) (f : V→V) (a : ℕ) (h : Fin a→V) : V :=
  if he : a%2=0 then
    if ht : a/2=T then r.finish (fun j => h ⟨2*j.val+1,by omega⟩)
    else r.ask (a/2) (fun j => h ⟨2*j.val+1,by omega⟩)
  else f (h ⟨a-1,by omega⟩)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [BorelSpace V] in
theorem oracleAsk_meas {r : FreeRule V T} (hr : r.Borel) {f : V→V} (hf : Measurable f) (a : ℕ) :
    Measurable (oracleAsk r f a) := by
  classical
  unfold oracleAsk
  split_ifs
  · exact hr.2.comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  · exact (hr.1 _).comp (measurable_pi_lambda _ fun _ => measurable_pi_apply _)
  · exact hf.comp (measurable_pi_apply _)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
private theorem ask_same_length (r : FreeRule V T) {i j a : ℕ} (eqn : i=j) (H : Fin a→V)
    (hi : ∀ k : Fin i,2*k.val+1<a) (hj : ∀ k : Fin j,2*k.val+1<a) :
    r.ask i (fun k => H ⟨_,hi k⟩)=r.ask j (fun k => H ⟨_,hj k⟩) := by
  subst j; rfl

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem oracleAsk_even (r : FreeRule V T) (f : V→V) {j : ℕ} (hj : j<T)
    (h : Fin (2*j)→V) :
    oracleAsk r f (2*j) h = r.ask j (fun k => h ⟨2*k.val+1,by omega⟩) := by
  simp only [oracleAsk,show 2*j%2=0 by omega,dif_pos,show 2*j/2=j by omega,dif_neg (ne_of_lt hj)]
  apply ask_same_length r (by omega)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem oracleAsk_return (r : FreeRule V T) (f : V→V) (h : Fin (2*T)→V) :
    oracleAsk r f (2*T) h = r.finish (fun k => h ⟨2*k.val+1,by omega⟩) := by
  simp only [oracleAsk,show 2*T%2=0 by omega,dif_pos,show 2*T/2=T by omega]

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] in
theorem oracleAsk_odd (r : FreeRule V T) (f : V→V) (j : ℕ) (h : Fin (2*j+1)→V) :
    oracleAsk r f (2*j+1) h=f (h ⟨2*j,by omega⟩) := by
  simp [oracleAsk]

omit [MeasurableSpace V] [BorelSpace V] in
theorem dualTrace_forward (fwd : ℕ→Bool) (asks : (i:ℕ)→(Fin i→V)→V) (U : Orth V)
    (i : ℕ) : dualTrace fwd asks U i = if fwd i then orthoEquiv U (dualInput fwd asks U i)
      else orthoEquiv U⁻¹ (dualInput fwd asks U i) := by
  rw [dualTrace]
  rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem dualTrace_reply (r : FreeRule V T) (I : FixedOracle V μ L δ) (U : Orth V)
    (j : ℕ) (hj : j<T) :
    dualTrace oracleForward (oracleAsk r I.report) U (2*j+1) =
      freeAnswers r (rotatedOracle I U).report j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let v := fun i => dualTrace oracleForward (oracleAsk r I.report) U i
    have e1 : dualInput oracleForward (oracleAsk r I.report) U (2*j+1)=I.report (v (2*j)) :=
      oracleAsk_odd r I.report j _
    have e2 : dualInput oracleForward (oracleAsk r I.report) U (2*j)=
        r.ask j (fun k => v (2*k.val+1)) := oracleAsk_even r I.report hj _
    have eqn (k : Fin j) : v (2*k.val+1)=freeAnswers r (rotatedOracle I U).report k.val :=
      ih k.val k.isLt (k.isLt.trans hj)
    rw [dualTrace_forward,show oracleForward (2*j+1)=false by simp [oracleForward]]
    simp only [Bool.false_eq_true,↓reduceIte,e1]
    rw [show v (2*j) = orthoEquiv U (dualInput oracleForward (oracleAsk r I.report) U (2*j)) by
      rw [show v (2*j)=dualTrace oracleForward (oracleAsk r I.report) U (2*j) from rfl,dualTrace_forward]
      simp [oracleForward], e2,funext eqn]
    conv_rhs => rw [freeAnswers]
    simp only [rotatedOracle,FixedOracle.transport_report,map_inv,LinearIsometryEquiv.symm_symm]
    rfl

omit [MeasurableSpace V] [BorelSpace V] in
theorem dualTrace_return (r : FreeRule V T) (I : FixedOracle V μ L δ) (U : Orth V) :
    dualTrace oracleForward (oracleAsk r I.report) U (2*T) =
      orthoEquiv U (freeOutput r (rotatedOracle I U).report) := by
  rw [dualTrace_forward]
  simp only [oracleForward,Nat.mul_mod_right,decide_true,↓reduceIte]
  change orthoEquiv U (oracleAsk r I.report (2*T) _) = _
  rw [oracleAsk_return]
  exact congrArg (fun h => orthoEquiv U (r.finish h))
    (funext (fun k : Fin T => dualTrace_reply r I U k.val k.isLt))

/-- If every forward response lies in the enlarged exposed linear space,
the true final estimate lies in the replicated Krylov space. This induction
covers arbitrary measured queries, their actual oracle replies, and the return. -/
theorem dualSpan_actual_return (I : FixedOracle (Multiplicity s) μ L δ) (e : Multiplicity M)
    (hd : 0≤δ) (r : FreeRule (Replica s (Multiplicity M)) T)
    (U : Orth (Replica s (Multiplicity M))) (raw : ℕ→Replica s (Multiplicity M))
    (good : ∀ a<2*T+1, oracleForward a=true →
      dualTrace oracleForward (oracleAsk r (I.replicate e hd).report) U a ∈
      dualSpan oracleForward (oracleAsk r (I.replicate e hd).report) U raw (a+1)) :
    orthoEquiv U (freeOutput r (rotatedOracle (I.replicate e hd) U).report) ∈
      physicalReveal I.op I.v e (fun a : Fin (2*T+1) => raw a.val) T := by
  let F := I.replicate e hd
  let X := fun a : Fin (2*T+1) => raw a.val
  let W := physicalReveal I.op I.v e X
  let asks := oracleAsk r F.report
  let D := dualSpan oracleForward asks U raw
  have step : ∀ a≤2*T+1, D a≤W (a/2) := by
    intro a
    induction a with
    | zero => intro _; exact bot_le
    | succ a ih =>
      intro ha
      have previous := ih (by omega)
      have mono : W (a/2) ≤ W ((a+1)/2) := physicalReveal_mono _ _ _ _ (by omega)
      have hraw : raw a∈W ((a+1)/2) := physicalReveal_raw _ _ _ X _ ⟨a,by omega⟩
      change (D a ⊔ ℝ ∙ raw a) ⊔ _ ≤ _
      apply sup_le (sup_le (previous.trans mono) ((Submodule.span_singleton_le_iff_mem ..).2 hraw))
      by_cases even : a%2=0
      · simp [oracleForward,even]
      · have hodd : a=2*(a/2)+1 := by omega
        have edge : oracleForward a=false := by simp [oracleForward,even]
        simp only [edge,Bool.false_eq_true,↓reduceIte,Submodule.span_singleton_le_iff_mem]
        have hin := good (2*(a/2)) (by omega) (by simp [oracleForward])
        rw [show 2*(a/2)+1=a by omega] at hin
        have latent := previous hin
        have hrep := physicalReveal_report I.op I.v e X (a/2) _ latent
        have odd : dualInput oracleForward asks U a = F.report (dualTrace oracleForward asks U (2*(a/2))) := by
          nth_rw 1 [hodd]
          exact oracleAsk_odd r F.report (a/2) (fun j => dualTrace oracleForward asks U j.val)
        rw [odd,show (a+1)/2=a/2+1 by omega]
        change F.op (signal I.v e + _) ∈ _
        rw [I.replicate_op e hd]
        exact hrep
  rw [← dualTrace_return r (I.replicate e hd) U]
  have h := step (2*T+1) le_rfl (good (2*T) (by omega) (by simp [oracleForward]))
  simpa only [show (2*T+1)/2=T by omega] using h

end
end FiniteHorizon.Dynamic
