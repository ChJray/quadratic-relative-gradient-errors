import Mathlib.Analysis.InnerProductSpace.Symmetric
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace QuadraticRate
open Set
open scoped InnerProductSpace
noncomputable section

def errorDisk (δ t : ℝ) : Set ℂ := {b | ‖b-(t:ℂ)‖ ≤ δ*t}

def diskHull (μ L δ : ℝ) := convexHull ℝ (errorDisk δ μ ∪ errorDisk δ L)

theorem single_disk_subset (μ L δ t : ℝ) (hm : 0<μ) (hl : μ<L) (ht : t ∈ Icc μ L) :
    errorDisk δ t ⊆ diskHull μ L δ := by
  intro z hz
  let u := (z-(t:ℂ))/(t:ℂ)
  have htpos := hm.trans_le ht.1
  have hu : ‖u‖ ≤ δ := by
    unfold u
    rw [norm_div, Complex.norm_of_nonneg htpos.le, div_le_iff₀ htpos]
    exact hz
  let p := fun r : ℝ => (r:ℂ)*(1+u)
  have hp (r : ℝ) (hr : 0 ≤ r) : p r ∈ errorDisk δ r := by
    change ‖(r:ℂ)*(1+u)-r‖ ≤ δ*r
    rw [show (r:ℂ)*(1+u)-r = r*u by ring, norm_mul, Complex.norm_of_nonneg hr, mul_comm]
    exact mul_le_mul_of_nonneg_right hu hr
  let a := (L-t)/(L-μ)
  let b := (t-μ)/(L-μ)
  have hd := sub_pos.mpr hl
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr ht.2) hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht.1) hd.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have eq : a*μ+b*L=t := by dsimp [a,b]; field_simp; ring
  have hm' : p μ ∈ diskHull μ L δ := subset_convexHull ℝ (errorDisk δ μ ∪ errorDisk δ L)
    (Or.inl (hp _ hm.le))
  have hl' : p L ∈ diskHull μ L δ := subset_convexHull ℝ (errorDisk δ μ ∪ errorDisk δ L)
    (Or.inr (hp _ (hm.trans hl).le))
  have hcomb : a • p μ + b • p L ∈ diskHull μ L δ :=
    (convex_convexHull ℝ (errorDisk δ μ ∪ errorDisk δ L)) hm' hl' ha hb hab
  have ereal : (a:ℂ)*μ+(b:ℂ)*L=(t:ℂ) := by exact_mod_cast eq
  have hyp : a • p μ + b • p L = z := by
    simp only [p, Complex.real_smul]
    rw [show (a:ℂ)*((μ:ℂ)*(1+u))+(b:ℂ)*((L:ℂ)*(1+u)) =
        ((a:ℂ)*μ+(b:ℂ)*L)*(1+u) by ring,ereal]
    dsimp [u]; field_simp [show (t:ℂ)≠0 by exact_mod_cast htpos.ne']; ring
  exact hyp ▸ hcomb

/-- On a complex Hilbert space, numerical-range membership for the
energy-similar operator is exactly one disk estimate from the relative error. -/
theorem numerical_range_in_hull {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (J E : V →ₗ[ℂ] V) {μ L δ : ℝ} (hm : 0<μ) (hL : μ<L)
    (hJ : J.IsSymmetric) (hE : ∀ x, ‖E x‖ ≤ δ*‖x‖)
    (hcurv : ∀ x, ‖x‖=1 → ‖J x‖^2 ∈ Icc μ L)
    (x : V) (hx : ‖x‖=1) : ⟪x,J (J x + E (J x))⟫_ℂ ∈ diskHull μ L δ := by
  apply single_disk_subset μ L δ _ hm hL (hcurv x hx)
  rw [← hJ, inner_add_right]
  change ‖⟪J x,J x⟫_ℂ + ⟪J x,E (J x)⟫_ℂ - ((‖J x‖^2:ℝ):ℂ)‖ ≤ _
  have hself : ⟪J x,J x⟫_ℂ = ((‖J x‖^2:ℝ):ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
  rw [hself, add_sub_cancel_left]
  have h := (norm_inner_le_norm (𝕜 := ℂ) (J x) (E (J x))).trans
    (mul_le_mul_of_nonneg_left (hE (J x)) (norm_nonneg _))
  nlinarith only [h]

end
end QuadraticRate
