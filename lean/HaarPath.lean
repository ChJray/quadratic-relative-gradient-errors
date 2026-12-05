import HaarProgram

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ICML.Haar
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

def heldRaw (fw : Bool) (a b : V) : V := if fw then b else a

def readNext (fw : Bool) (P Q : Orth V) (q : V) : V :=
  if fw then orthoEquiv P (orthoEquiv Q⁻¹ q) else orthoEquiv Q (orthoEquiv P⁻¹ q)

/-- One full pathwise induction step, valid for every terminal isometry
fixing the enlarged reference flag. -/
theorem good_next {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1)
    (fw : ℕ→Bool) (qu : Questions V) (n : ℕ) (P Q : Orth V) (obs raw : ℕ→V)
    (old : GoodPath fw qu n W P Q obs raw) (a b : V)
    (hz : Wᗮ.starProjection (orthoEquiv P⁻¹ (heldRaw (fw n) a b))≠0) :
    let q := qu n (fun j => obs j.val)
    let L := leftUpdate he (fw n) P q a b
    let R := rightUpdate he (fw n) Q q a b
    let P' := P*L.val
    let Q' := Q*R.val
    let answer := readNext (fw n) P' Q' q
    GoodPath fw qu (n+1) (W ⊔ ℝ ∙ e) P' Q' (Function.update obs n answer)
      (Function.update raw n (heldRaw (fw n) a b)) := by
  classical
  intro q L R P' Q' answer
  let o := Function.update obs n answer
  let x := Function.update raw n (heldRaw (fw n) a b)
  have oa (i : ℕ) (hi : i<n) : o i=obs i := Function.update_of_ne (by omega) _ _
  have xa (i : ℕ) (hi : i<n) : x i=raw i := Function.update_of_ne (by omega) _ _
  have hspan (i : ℕ) (hi : i≤n) : histSpan fw qu o x i=histSpan fw qu obs raw i :=
    histSpan_congr _ _ (fun k hk => oa k (by omega)) (fun k hk => xa k (by omega))
  have nextSpan : histSpan fw qu o x (n+1) =
      (histSpan fw qu obs raw n ⊔ (ℝ ∙ heldRaw (fw n) a b)) ⊔ (if fw n then ⊥ else (ℝ ∙ q)) := by
    rw [histSpan,hspan n le_rfl,show x n=_ from Function.update_self ..]
    rw [show (fun j : Fin n => o j.val)=(fun j => obs j.val) from funext fun j => oa _ j.isLt]
  have before (k : fixing (W ⊔ ℝ ∙ e)) (i : ℕ) (hi : i<n) :
      dualTrace fw qu (mixedOrientation P' Q' k) i=obs i := by
    rw [orientation_refined]
    exact old.1 _ i hi
  have fwdKnown (h : fw n=true) : orthoEquiv Q'⁻¹ q∈W ⊔ (ℝ ∙ e) := by
    change orthoEquiv (Q*(rightUpdate he (fw n) Q q a b).val)⁻¹ q∈_
    rw [h]
    exact forward_refined_known he hn Q q a
  have revKnown (h : fw n=false) : orthoEquiv P'⁻¹ q∈W ⊔ (ℝ ∙ e) := by
    change orthoEquiv (P*(leftUpdate he (fw n) P q a b).val)⁻¹ q∈_
    rw [h]
    exact forward_refined_known he hn P q a
  let C := histSpan fw qu o x (n+1)
  have inc : histSpan fw qu obs raw n≤C := by dsimp only [C]; rw [nextSpan]; exact le_sup_left.trans le_sup_left
  have fresh : heldRaw (fw n) a b∈C := by
    change _∈histSpan fw qu o x (n+1)
    rw [nextSpan]
    exact ((le_sup_right.trans le_sup_left) : (ℝ ∙ heldRaw (fw n) a b) ≤ _) (Submodule.mem_span_singleton_self _)
  have covered : ∀ z∈W ⊔ (ℝ ∙ e), orthoEquiv P' z∈C := by
    have past := fun z hz => inc (old.2.1 z hz)
    cases h : fw n with
    | true =>
      have t : P'=P*(frame he (orthoEquiv P⁻¹ b)).val := by simp [P',L,leftUpdate,tgtUpdate,h]
      rw [t]
      apply frame_bound he hn P _ past
      · rw [ortho_cancel]; simpa [heldRaw,h] using fresh
      · simpa [heldRaw,h] using hz
    | false =>
      have t : P'=P*(frame he (selectInput W (orthoEquiv P⁻¹ q) (orthoEquiv P⁻¹ a))).val := by
        simp [P',L,leftUpdate,srcUpdate,h]
      rw [t]
      apply frame_bound he hn P _ past
      · unfold selectInput
        split
        · rw [ortho_cancel]; simpa [heldRaw,h] using fresh
        · rw [ortho_cancel]
          change q∈histSpan fw qu o x (n+1)
          rw [nextSpan,h]
          exact (le_sup_right : (ℝ ∙ q)≤_) (Submodule.mem_span_singleton_self _)
      · unfold selectInput; split
        · simpa [heldRaw,h] using hz
        · assumption
  refine ⟨?_,covered,?_⟩
  · intro k i hi
    by_cases eq : i=n
    · subst i
      rw [Function.update_self,dualTrace]
      rw [show (fun j : Fin n => dualTrace fw qu (mixedOrientation P' Q' k) j.val) =
        (fun j => obs j.val) from funext fun j => before k _ j.isLt]
      change (if fw n then orthoEquiv (mixedOrientation P' Q' k) q else orthoEquiv (mixedOrientation P' Q' k)⁻¹ q) =
        readNext (fw n) P' Q' q
      cases h : fw n with
      | true => exact agrees_on_known P' Q' k q (fwdKnown h)
      | false => exact inverse_agrees_on_known P' Q' k q (revKnown h)
    · rw [Function.update_of_ne eq]
      exact before k i (by omega)
  · intro i hi hf
    by_cases eq : i=n
    · subst i
      rw [Function.update_self]
      change readNext (fw n) P' Q' q ∈ C
      rw [hf]
      exact covered _ (fwdKnown hf)
    · change o i∈histSpan fw qu o x (i+1)
      rw [oa i (by omega),hspan (i+1) (by omega)]
      exact old.2.2 i (by omega) hf

end ICML.Haar
