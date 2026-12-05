import FaberVerifiedWalsh
import PositiveRate

noncomputable section
namespace QuadraticRate.ExteriorChart
open Metric Set Filter Topology Polynomial
open FiniteHorizon.Dynamic ICML.PlateauNormalGame

/-- The two normalized holomorphic disk coordinates, inverting at the interior point a. -/
structure DiskChart (K : Set ℂ) (a : ℂ) where
  f : ℂ → ℂ
  g : ℂ → ℂ
  diff_f : DifferentiableOn ℂ f (invertedExterior K a)
  diff_g : DifferentiableOn ℂ g (ball 0 1)
  bij_f : BijOn f (invertedExterior K a) (ball 0 1)
  bij_g : BijOn g (ball 0 1) (invertedExterior K a)
  inverse : InvOn g f (invertedExterior K a) (ball 0 1)
  f_zero : f 0=0
  g_zero : g 0=0
  regular_f : ∀ z ∈ invertedExterior K a, deriv f z ≠ 0
  regular_g : ∀ w ∈ ball 0 1, deriv g w ≠ 0

def compactConvexChart {K : Set ℂ} (hK : IsCompact K) (hc : Convex ℝ K) {a : ℂ}
    (ha : a ∈ interior K) : DiskChart K a := Classical.choice (by
  obtain ⟨f,g,hf,hg,hbf,hbg,hi,hf0,hg0,hrf,hrg⟩ := riemann_invertedExterior hK hc ha
  exact ⟨⟨f,g,hf,hg,hbf,hbg,hi,hf0,hg0,hrf,hrg⟩⟩)

/-- Reciprocal exterior conformal map, of modulus strictly less than one outside K. -/
def DiskChart.reciprocal {K : Set ℂ} {a : ℂ} (C : DiskChart K a) (z : ℂ) := C.f (z-a)⁻¹

private theorem arg_in {K : Set ℂ} {a z : ℂ} (hz : z∉K) :
    (z-a)⁻¹ ∈ invertedExterior K a := Or.inr (by simpa only [inv_inv,add_sub_cancel] using hz)

theorem DiskChart.reciprocal_mem {K : Set ℂ} {a : ℂ} (C : DiskChart K a) {z : ℂ} (hz : z∉K) :
    C.reciprocal z ∈ ball (0:ℂ) 1 := C.bij_f.mapsTo (arg_in hz)

theorem DiskChart.reciprocal_ne_zero {K : Set ℂ} {a : ℂ} (C : DiskChart K a)
    (ha : a ∈ K) {z : ℂ} (hz : z ∉ K) : C.reciprocal z ≠ 0 := by
  intro he
  have hi := C.bij_f.injOn (arg_in hz) (zero_mem_invertedExterior K a) (he.trans C.f_zero.symm)
  exact (inv_ne_zero (fun q : z-a=0 => hz ((sub_eq_zero.mp q) ▸ ha))) hi

/-- Even changing the disk's angular normalization leaves the conformal factor invariant. -/
theorem DiskChart.same_modulus {K : Set ℂ} {a : ℂ} (C D : DiskChart K a)
    {z : ℂ} (hz : z ∉ K) : ‖C.reciprocal z‖ = ‖D.reciprocal z‖ := by
  have H (A B : DiskChart K a) : ‖A.reciprocal z‖ ≤ ‖B.reciprocal z‖ := by
    have diff := A.diff_f.comp B.diff_g B.bij_g.mapsTo
    have maps := A.bij_f.mapsTo.comp B.bij_g.mapsTo
    have zero : (A.f ∘ B.g) 0 = 0 := by simp [B.g_zero,A.f_zero]
    have e := Complex.norm_le_norm_of_mapsTo_ball_self diff maps zero (B.reciprocal_mem hz)
    simpa only [DiskChart.reciprocal, Function.comp_apply, B.inverse.1 (arg_in hz), sub_zero] using e
  exact le_antisymm (H C D) (H D C)

theorem DiskChart.bernsteinWalsh {K : Set ℂ} {a : ℂ} (C : DiskChart K a) (hK : IsCompact K)
    (ha : a ∈ K) {z : ℂ} (hz : z ∉ K) (P : Polynomial ℂ) (T : ℕ)
    (hd : P.natDegree≤T) {M : ℝ} (hP : ∀ v∈K, ‖P.eval v‖≤M) :
    ‖C.reciprocal z‖^T * ‖P.eval z‖ ≤ M := by
  have h := bernsteinWalsh_disk ha (isOpen_invertedExterior hK a) C.diff_f C.diff_g C.bij_f
    C.bij_g C.inverse C.f_zero C.g_zero (C.regular_g _ (mem_ball_self zero_lt_one))
    P T hd hP (C.reciprocal_mem hz) (C.reciprocal_ne_zero ha hz)
  simpa only [DiskChart.reciprocal,C.inverse.1 (arg_in hz),inv_inv,add_sub_cancel] using h

theorem diskHull_compact {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) : IsCompact (diskHull μ L δ) := by
  rw [ICML.PositiveRate.hull_is_disk_family μ L δ hm hg]
  apply isCompact_range
  change Continuous (fun t : Icc μ L × closedBall (0:ℂ) δ => (t.1.val:ℂ)*(1+t.2.val))
  fun_prop

theorem diskHull_interior {μ L δ : ℝ} (hL : 0<L) (hd : 0<δ) :
    (L : ℂ) ∈ interior (diskHull μ L δ) := by
  rw [mem_interior_iff_mem_nhds]
  apply Filter.mem_of_superset (ball_mem_nhds (L:ℂ) (mul_pos hd hL))
  intro z hz
  exact subset_convexHull ℝ (errorDisk δ μ ∪ errorDisk δ L)
    (Or.inr (show z ∈ errorDisk δ L from (mem_ball_iff_norm.mp hz).le))

def endpointChart {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) :
    DiskChart (diskHull μ L δ) (L:ℂ) :=
  compactConvexChart (diskHull_compact hm hg) (convex_convexHull ℝ _) (diskHull_interior (hm.trans hg) hd)

/-- exp(-G_K(0)), defined by the modulus of the normalized disk coordinate, for positive noise. -/
def greenRate {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) : ℝ :=
  ‖(endpointChart hm hg hd).reciprocal 0‖

theorem zero_outside_diskHull {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd1 : δ<1) :
    (0:ℂ)∉diskHull μ L δ := fun inside =>
  (mul_pos hm (sub_pos.mpr hd1)).not_ge (diskHull_right_half_plane hg.le hd1.le inside)

theorem greenRate_bounds {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) (hd1 : δ<1) :
    0 < greenRate hm hg hd ∧ greenRate hm hg hd < 1 := by
  have out := zero_outside_diskHull hm hg hd1
  exact ⟨norm_pos_iff.mpr ((endpointChart hm hg hd).reciprocal_ne_zero
    (interior_subset (diskHull_interior (hm.trans hg) hd)) out),
    mem_ball_zero_iff.mp ((endpointChart hm hg hd).reciprocal_mem out)⟩

/-- A physical finite-dimensional normal hard instance for the conformal
factor at each horizon, under just the raw two-endpoint disk parameters. -/
theorem normal_lower_greenRate {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ)
    (hd1 : δ<1) (T : ℕ) :
    let r := greenRate hm hg hd
    (∃ (I : Type) (_ : Fintype I), NormalLower I μ L δ (r^T)⁻¹ T) ∧
    r^(2*T) ≤ sInf (fixedGuarantees T μ L δ) ∧
    r^(2*T) ≤ sInf (changingGuarantees T μ L δ) ∧
    r^(2*T) ≤ sSup (primalValues T μ L δ) := by
  intro r
  let D := Icc μ L × closedBall (0:ℂ) δ
  letI : Nonempty (Icc μ L) := ⟨⟨μ,le_rfl,hg.le⟩⟩
  letI : Nonempty (closedBall (0:ℂ) δ) := ⟨⟨0,mem_closedBall_self hd.le⟩⟩
  let z (t : D) : ℂ := (t.1.val:ℂ)*(1+t.2.val)
  have inK := ICML.PositiveRate.hull_is_disk_family μ L δ hm hg
  change diskHull μ L δ = range z at inK
  have hr := (greenRate_bounds hm hg hd hd1).1
  have R := rates_of_evaluation z (fun t => t.1.val) (by dsimp [z, D]; fun_prop) T
    (r^T)⁻¹ μ L δ (inv_pos.mpr (pow_pos hr _)) hm hg hd
    (fun t => t.1.property.1) (fun t => t.1.property.2) (by
      intro t
      change ‖(t.1.val:ℂ)*(1+t.2.val)-t.1.val‖ ≤ δ*t.1.val
      rw [show (t.1.val:ℂ)*(1+t.2.val)-t.1.val=(t.1.val:ℂ)*t.2.val by ring,
        norm_mul,Complex.norm_of_nonneg (hm.le.trans t.1.property.1),mul_comm δ]
      exact mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.mp t.2.property) (hm.le.trans t.1.property.1))
    (by
      intro P hdP M _ bounds
      have B := (endpointChart hm hg hd).bernsteinWalsh (diskHull_compact hm hg)
        (interior_subset (diskHull_interior (hm.trans hg) hd)) (zero_outside_diskHull hm hg hd1) P T hdP
        (fun x hx => by obtain ⟨t,rfl⟩ := inK ▸ hx; exact bounds t)
      rw [← div_eq_inv_mul]
      exact (le_div_iff₀ (pow_pos hr _)).mpr (by simpa only [mul_comm] using B))
  simpa only [inv_inv, ← pow_mul, Nat.mul_comm T 2] using R

#print axioms normal_lower_greenRate
end QuadraticRate.ExteriorChart
