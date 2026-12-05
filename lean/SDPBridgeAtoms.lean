import DynamicCone
import DynamicAnchor
import Mathlib.Analysis.Convex.Hull

namespace SDPBridge
open FiniteHorizon.Dynamic Set
open scoped Matrix BigOperators
noncomputable section

abbrev Vec (T : ℕ) := Fin (T+1) → ℝ
abbrev SlackSpace (T : ℕ) := (Sym (Fin T) × Sym (Fin (T+1))) × ℝ

def rankOne {ι : Type*} (y : ι → ℝ) : Sym ι :=
  ⟨Matrix.vecMulVec y y, by ext i j; change y j * y i = y i * y j; ring⟩

/-- Relative-error supply D evaluated on a single real curvature and arbitrary
scalar virtual states in the monomial basis. -/
def supply {T : ℕ} (δ z : ℝ) (y : Vec T) : Sym (Fin T) :=
  rankOne (fun i : Fin T => y i.succ - z*y i.castSucc) -
    δ^2 • rankOne (fun i : Fin T => z*y i.castSucc)

def atomicPoint {T : ℕ} (δ ε z : ℝ) (y : Vec T) (h : ℝ) : SlackSpace T :=
  ((-supply δ z y, rankOne y - h • rankOne (Pi.single 0 1)),
      h + ε * ∑ i, (y i)^2)

def atoms (T : ℕ) (μ L δ ε : ℝ) : Set (SlackSpace T) :=
  {w | ∃ z ∈ Icc μ L, ∃ y : Vec T, y 0 = 1 ∧ ∃ h : ℝ, w = atomicPoint δ ε z y h}

def mixtures (T : ℕ) (μ L δ ε : ℝ) : Set (SlackSpace T) :=
  convexHull ℝ (atoms T μ L δ ε)

theorem atom_mem {T : ℕ} {μ L δ ε z : ℝ} (hz : z ∈ Icc μ L)
    (y : Vec T) (hy : y 0 = 1) (h : ℝ) : atomicPoint δ ε z y h ∈ mixtures T μ L δ ε :=
  subset_convexHull ℝ _ ⟨z,hz,y,hy,h,rfl⟩

end
end SDPBridge
