import HaarFrame
import HaarQuery

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace
namespace ICML.Haar
open FiniteHorizon.Dynamic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

abbrev Questions (V : Type) := (i : ℕ) → (Fin i → V) → V

def mixedOrientation {W : Submodule ℝ V} (P Q : Orth V) (g : fixing W) : Orth V := P * g.val * Q⁻¹

def histSpan (fwd : ℕ→Bool) (ask : Questions V) (obs raw : ℕ→V) : ℕ→Submodule ℝ V
  | 0 => ⊥
  | i+1 => (histSpan fwd ask obs raw i ⊔ (ℝ ∙ raw i)) ⊔
    (if fwd i then ⊥ else (ℝ ∙ ask i (fun j => obs j.val)))

theorem histSpan_congr (fw : ℕ→Bool) (qu : Questions V) {n : ℕ} {a b x y : ℕ→V}
    (ha : ∀ i<n, a i=b i) (hx : ∀ i<n, x i=y i) :
    histSpan fw qu a x n = histSpan fw qu b y n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [histSpan]
    rw [ih (fun i h => ha i (by omega)) (fun i h => hx i (by omega)),hx n (by omega)]
    rw [show (fun j : Fin n => a j.val)=(fun j => b j.val) from funext fun j => ha _ (by omega)]

theorem histSpan_actual (fw : ℕ→Bool) (qu : Questions V) (U : Orth V) (raw : ℕ→V) (n : ℕ) :
    histSpan fw qu (dualTrace fw qu U) raw n=dualSpan fw qu U raw n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [histSpan,dualSpan,dualInput,ih]

/-- A path certificate works for every completion of the public frame. -/
def GoodPath (fw : ℕ→Bool) (qu : Questions V) (n : ℕ) (W : Submodule ℝ V)
    (P Q : Orth V) (obs raw : ℕ→V) : Prop :=
  (∀ g : fixing W, ∀ i<n, dualTrace fw qu (mixedOrientation P Q g) i=obs i) ∧
    (∀ z∈W, orthoEquiv P z∈histSpan fw qu obs raw n) ∧
    (∀ i<n, fw i=true → obs i∈histSpan fw qu obs raw (i+1))

/-- The two source/target frames after adding one query. a is the raw
source filler and b the independent raw target direction. -/
def srcUpdate {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (Q : Orth V) (q a : V) : fixing W :=
  frame he (selectInput W (orthoEquiv Q⁻¹ q) (orthoEquiv Q⁻¹ a))
def tgtUpdate {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (P : Orth V) (b : V) : fixing W :=
  frame he (orthoEquiv P⁻¹ b)

def leftUpdate {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (fw : Bool) (P : Orth V) (q a b : V) :
    fixing W := if fw then tgtUpdate he P b else srcUpdate he P q a
def rightUpdate {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (fw : Bool) (Q : Orth V) (q a b : V) :
    fixing W := if fw then srcUpdate he Q q a else tgtUpdate he Q b

def refined {W : Submodule ℝ V} {e : V} (L R : fixing W) (k : fixing (W ⊔ ℝ ∙ e)) : fixing W :=
  L * liftFixing (W:=W) (S:=W ⊔ ℝ ∙ e) le_sup_left k * R⁻¹

theorem orientation_refined {W : Submodule ℝ V} {e : V} (P Q : Orth V) (L R : fixing W)
    (k : fixing (W ⊔ ℝ ∙ e)) :
    mixedOrientation (P*L.val) (Q*R.val) k=mixedOrientation P Q (refined L R k) := by
  change P*L.val*k.val*(Q*R.val)⁻¹ = P*(L.val*k.val*R.val⁻¹)*Q⁻¹
  simp [mul_assoc]

@[simp] theorem ortho_mul (A B : Orth V) (x : V) : orthoEquiv (A*B) x=orthoEquiv A (orthoEquiv B x) := rfl
@[simp] theorem ortho_cancel (A : Orth V) (x : V) : orthoEquiv A (orthoEquiv A⁻¹ x)=x := by
  rw [← ortho_mul,mul_inv_cancel]; rfl

theorem agrees_on_known {K : Submodule ℝ V} (P Q : Orth V) (k : fixing K) (q : V)
    (hq : orthoEquiv Q⁻¹ q∈K) :
    orthoEquiv (mixedOrientation P Q k) q = orthoEquiv P (orthoEquiv Q⁻¹ q) := by
  change orthoEquiv P (orthoEquiv k.val (orthoEquiv Q⁻¹ q)) = _
  rw [mem_fixing.mp k.prop _ hq]

theorem inverse_agrees_on_known {K : Submodule ℝ V} (P Q : Orth V) (k : fixing K) (q : V)
    (hq : orthoEquiv P⁻¹ q∈K) :
    orthoEquiv (mixedOrientation P Q k)⁻¹ q = orthoEquiv Q (orthoEquiv P⁻¹ q) := by
  simp only [mixedOrientation,mul_inv_rev,inv_inv,ortho_mul]
  rw [mem_fixing.mp ((fixing K).inv_mem k.prop) _ hq]

theorem forward_refined_known {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1)
    (Q : Orth V) (q a : V) : orthoEquiv (Q*(srcUpdate he Q q a).val)⁻¹ q ∈ W⊔(ℝ ∙ e) := by
  rw [mul_inv_rev,ortho_mul]
  exact input_known he hn _ _

theorem refined_law {W : Submodule ℝ V} {e : V} (he : e∈Wᗮ) (hn : ‖e‖=1)
    (fw : Bool) (P Q : Orth V) (q a : V) :
    let μ := probabilityHaar (fixing W)
    let ν := probabilityHaar (fixing (W ⊔ ℝ ∙ e))
    let B := unitBallLaw V
    MeasurePreserving (fun p : V × fixing (W ⊔ ℝ ∙ e) =>
      refined (leftUpdate he fw P q a p.1) (rightUpdate he fw Q q a p.1) p.2) (B.prod ν) μ := by
  cases fw
  · exact complete_between_reverse he hn Q (srcUpdate he P q a)
  · exact complete_between he hn P (srcUpdate he Q q a)

end ICML.Haar
