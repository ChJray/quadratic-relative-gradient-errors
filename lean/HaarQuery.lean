import HaarOrientation

noncomputable section
namespace ICML.Haar
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- At each half-step, a history-dependent vector may be queried in either
the forward physical-to-latent direction or its inverse. -/
def dualTrace (fwd : ℕ → Bool) (ask : (i : ℕ) → (Fin i → V) → V) (U : Orth V) (i : ℕ) : V :=
  let x := ask i (fun j => dualTrace fwd ask U j.val)
  if fwd i then orthoEquiv U x else orthoEquiv U⁻¹ x
termination_by i
decreasing_by exact j.isLt

def dualInput (fwd : ℕ → Bool) (ask : (i : ℕ) → (Fin i → V) → V) (U : Orth V) (i : ℕ) : V :=
  ask i (fun j => dualTrace fwd ask U j.val)

def dualSpan (fwd : ℕ → Bool) (ask : (i : ℕ) → (Fin i → V) → V) (U : Orth V) (raw : ℕ→V) :
    ℕ → Submodule ℝ V
  | 0 => ⊥
  | i+1 => (dualSpan fwd ask U raw i ⊔ (ℝ ∙ raw i)) ⊔
      (if fwd i then ⊥ else (ℝ ∙ dualInput fwd ask U i))

end ICML.Haar
