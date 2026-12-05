import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Topology
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Analysis.NormedSpace.HahnBanach.Separation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
namespace ICML.PlateauHull
open Set Metric
open scoped BigOperators

/-- Finite-dimensional Carathéodory and compactness of the simplex imply
compactness of a compact set's *ordinary* convex hull. -/
theorem compact_hull {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {S : Set V} (hS : IsCompact S) :
    IsCompact (convexHull ℝ S) := by
  classical
  let D := Module.finrank ℝ V + 1
  let K (n : ℕ) := (stdSimplex ℝ (Fin n)) ×ˢ ((Set.univ : Set (Fin n)).pi (fun _ => S))
  let phi (n : ℕ) (p : (Fin n → ℝ) × (Fin n → V)) := ∑ i, p.1 i • p.2 i
  have hK (n : ℕ) : IsCompact (phi n '' K n) := by
    apply IsCompact.image
    · exact (isCompact_stdSimplex _).prod (isCompact_univ_pi (fun _ => hS))
    · unfold phi
      fun_prop
  have hull : convexHull ℝ S = ⋃ n : Fin (D+1), phi n.val '' K n.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨I, finI, z, w, hz, hInd, hw, hsum, hrep⟩ := eq_pos_convex_span_of_mem_convexHull hx
      let n := Fintype.card I
      let e : Fin n ≃ I := (Fintype.equivFin I).symm
      have hn : n ≤ D := hInd.card_le_finrank_succ.trans
        (Nat.add_le_add_right (Submodule.finrank_le _) 1)
      apply Set.mem_iUnion_of_mem (⟨n, Nat.lt_succ_of_le hn⟩ : Fin (D+1))
      refine ⟨(w ∘ e, z ∘ e), ⟨⟨fun i => (hw _).le, ?_⟩, ?_⟩, ?_⟩
      · exact (e.sum_comp w).trans hsum
      · intro i _
        exact hz ⟨e i, rfl⟩
      · exact (e.sum_comp (fun i => w i • z i)).trans hrep
    · intro hx
      obtain ⟨n, ⟨⟨w,z⟩, ⟨⟨hn,hs⟩,hz⟩, rfl⟩⟩ := Set.mem_iUnion.mp hx
      exact mem_convexHull_of_exists_fintype w z hn hs (fun i => hz i (Set.mem_univ i)) rfl
  rw [hull]
  exact isCompact_iUnion (fun n => hK _)

/-- Finite weighted atomic representation of a functional dominated by
point evaluations. All separating functionals are complex linear. -/
theorem finite_atomic {V D : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V] [FiniteDimensional ℝ V] [LocallyConvexSpace ℝ V]
    [TopologicalSpace D] [CompactSpace D] [Nonempty D]
    (atom : D → V) (w : D → ℝ) (hw : ∀ z, 0 < w z)
    (hAtom : Continuous atom) (hW : Continuous w) (y : V) (ε : ℝ) (he : 0 < ε)
    (control : ∀ f : V →L[ℂ] ℂ, ∀ M : ℝ, 0 < M →
      (∀ z, w z * ‖f (atom z)‖ ≤ M) → ‖f y‖ ≤ ε*M) :
    ∃ (I : Type) (_ : Fintype I) (z : I → D) (t : I → ℂ),
      ∑ i, t i • atom (z i) = y ∧ ∑ i, ‖t i‖ / w (z i) ≤ ε := by
  classical
  let phase (p : ℂ × D) : V := (p.1 * ((ε * w p.2 : ℝ):ℂ)) • atom p.2
  let P := closedBall (0:ℂ) 1 ×ˢ (Set.univ : Set D)
  let S := phase '' P
  have hphase : Continuous phase := by unfold phase; fun_prop
  have hS : IsCompact S := ((isCompact_closedBall (0:ℂ) 1).prod isCompact_univ).image hphase
  have hy : y ∈ convexHull ℝ S := by
    by_contra bad
    obtain ⟨f, u, hU, hy⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := ℂ)
      (convex_convexHull ℝ S) (compact_hull hS).isClosed bad
    have hb (a : ℂ) (ha : ‖a‖ ≤ 1) (z : D) :
        (f (phase (a,z))).re < u :=
      hU _ (subset_convexHull ℝ S ⟨(a,z), ⟨by simpa using ha, Set.mem_univ _⟩, rfl⟩)
    have hu : 0 < u := by
      simpa [phase] using hb 0 (by simp) (Classical.choice inferInstance)
    have bound (z : D) : w z * ‖f (atom z)‖ ≤ u/ε := by
      obtain ⟨c, hc, hc'⟩ := Complex.exists_norm_mul_eq_self (f (atom z))
      have cnz : c ≠ 0 := fun h => by simp [h] at hc
      have hz := hb c⁻¹ (z := z) (by simp [hc])
      have heq : f (phase (c⁻¹,z)) = ((ε*w z)*‖f (atom z)‖ : ℝ) := by
        simp only [phase, map_smul, smul_eq_mul, Complex.ofReal_mul]
        conv_lhs => rw [← hc']
        field_simp
      rw [heq, Complex.ofReal_re] at hz
      apply (le_div_iff₀ he).mpr
      linarith
    have contra := control f (u/ε) (div_pos hu he) bound
    rw [show ε*(u/ε) = u by field_simp] at contra
    exact (not_lt_of_ge ((Complex.re_le_norm _).trans contra)) hy
  obtain ⟨I, fI, a, b, hB, hSum, hb, hRep⟩ := mem_convexHull_iff_exists_fintype.mp hy
  choose p hp hcoord using hb
  let t (i : I) := (a i : ℂ) * (p i).1 * ((ε * w (p i).2 : ℝ):ℂ)
  refine ⟨I,fI,fun i => (p i).2,t,?_,?_⟩
  · rw [← hRep]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hcoord i]
    change _ = a i • (((p i).1 * _) • atom (p i).2)
    rw [← IsScalarTower.algebraMap_smul ℂ (a i)]
    simp [t, smul_smul, mul_assoc]
  · have terms (i : I) : ‖t i‖ / w (p i).2 ≤ a i * ε := by
      have ha : ‖(p i).1‖ ≤ 1 := by simpa using (hp i).1
      simp only [t, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hB i), abs_of_pos he, abs_of_pos (hw _)]
      apply (div_le_iff₀ (hw _)).mpr
      have h := mul_le_mul_of_nonneg_left ha (hB i)
      nlinarith only [mul_le_mul_of_nonneg_right h (mul_nonneg he.le (hw (p i).2).le)]
    calc
      _ ≤ ∑ i, a i * ε := Finset.sum_le_sum (fun i _ => terms i)
      _ = ε := by rw [← Finset.sum_mul, hSum, one_mul]

end ICML.PlateauHull
