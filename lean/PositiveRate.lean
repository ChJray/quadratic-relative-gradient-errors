import FaberClassical
import PlateauGreenGame
import NoiselessRate

noncomputable section
namespace ICML.PositiveRate
open Set Metric QuadraticRate FiniteHorizon.Dynamic ICML.PlateauGreenGame
open Filter
open scoped Topology

private abbrev Params (μ L δ : ℝ) := Icc μ L × closedBall (0:ℂ) δ
private def node (μ L δ : ℝ) (a : Params μ L δ) : ℂ := (a.1.val:ℂ)*(1+a.2.val)
private theorem node_disk {μ L δ : ℝ} (hm : 0≤μ) (a : Params μ L δ) :
    node μ L δ a ∈ errorDisk δ a.1.val := by
  have h := a.2.property
  rw [mem_closedBall,dist_zero_right] at h
  have t := hm.trans a.1.property.1
  change ‖(a.1.val:ℂ)*(1+a.2.val)-a.1.val‖≤δ*a.1.val
  rw [show (a.1.val:ℂ)*(1+a.2.val)-a.1.val=(a.1.val:ℂ)*a.2.val by ring,
    norm_mul,Complex.norm_of_nonneg t,mul_comm δ]
  exact mul_le_mul_of_nonneg_left h t

theorem hull_is_disk_family (μ L δ : ℝ) (hm : 0<μ) (hg : μ<L) :
    diskHull μ L δ = range (node μ L δ) := by
  let K : Set ℂ := {z | ∃ t ∈ Icc μ L, z∈errorDisk δ t}
  have cv : Convex ℝ K := by
    rintro x ⟨t,ht,hx⟩ y ⟨s,hs,hy⟩ a b ha hb hab
    refine ⟨a*t+b*s, (convex_Icc μ L) ht hs ha hb hab,?_⟩
    change ‖a • x+b • y-((a*t+b*s:ℝ):ℂ)‖≤δ*(a*t+b*s)
    have eq : a • x+b • y-((a*t+b*s:ℝ):ℂ) = a • (x-t)+b • (y-s) := by
      simp only [Complex.real_smul]; push_cast; ring
    rw [eq]
    apply (norm_add_le ..).trans
    simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb]
    have H := add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    change a*‖x-(t:ℂ)‖+b*‖y-(s:ℂ)‖≤a*(δ*t)+b*(δ*s) at H
    linarith only [H]
  have sub : diskHull μ L δ ⊆ K := convexHull_min (by
    intro z hz
    rcases hz with h|h
    · exact ⟨μ,⟨le_rfl,hg.le⟩,h⟩
    · exact ⟨L,⟨hg.le,le_rfl⟩,h⟩) cv
  apply Subset.antisymm
  · intro z hz
    obtain ⟨t,ht,h⟩ := sub hz
    have hp := hm.trans_le ht.1
    let u := (z-(t:ℂ))/(t:ℂ)
    have hu : ‖u‖≤δ := by
      change ‖(z-(t:ℂ))/(t:ℂ)‖≤δ
      rw [norm_div,Complex.norm_of_nonneg hp.le]
      exact (div_le_iff₀ hp).mpr h
    refine ⟨(⟨t,ht⟩,⟨u,by simpa using hu⟩),?_⟩
    change (t:ℂ)*(1+(z-(t:ℂ))/(t:ℂ))=z
    field_simp [show (t:ℂ)≠0 by exact_mod_cast hp.ne']; ring
  · rintro z ⟨a,rfl⟩
    exact single_disk_subset μ L δ _ hm hg a.1.property (node_disk hm.le a)

/-- The exact positive-noise rate for the changing game, conditional only on
the displayed exterior-map/Faber data. -/
theorem envelope_and_root {μ L δ r : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ)
    (hd1 : δ<1) (hr : 0<r) (hr1 : r<1) (H : ClassicalFaber μ L δ r)
    (b : ℂ→ℂ) (hb : DiffContOnCl ℂ b (ball 0 1))
    (bd : ∀ x : ℂ, ‖x‖=1 → b x/x ∈ diskHull μ L δ)
    (w : ℂ) (hw : ‖w‖=r) (hz : b w=0) :
    let R := fun T => Real.sqrt (sInf (changingGuarantees T μ L δ))
    (∀ T : ℕ, r^T ≤ R T ∧ R T≤14*r^T) ∧
      Tendsto (fun T : ℕ => (R T)^((T:ℝ)⁻¹)) atTop (𝓝 r) := by
  intro R
  letI : Nonempty (Icc μ L) := ⟨⟨μ,le_rfl,hg.le⟩⟩
  letI : Nonempty (closedBall (0:ℂ) δ) := ⟨⟨0,mem_closedBall_self hd.le⟩⟩
  have cover (T : ℕ) : r^T≤R T ∧ R T≤14*r^T := by
    have z := normal_lower_of_disk_map (node μ L δ) (fun t => t.1.val)
      (by unfold node; fun_prop) T μ L δ hm hg hd (fun t => t.1.property.1)
      (fun t => t.1.property.2) (node_disk hm.le) b hb
      (fun x hx => hull_is_disk_family μ L δ hm hg ▸ bd x hx) w
      (norm_pos_iff.mp (by rwa [hw])) (hw.trans_lt hr1) hz
    have l := Real.sqrt_le_sqrt z.2.2.1
    rw [hw,Nat.mul_comm,pow_mul,Real.sqrt_sq (pow_nonneg hr.le _)] at l
    exact ⟨l,(classical_faber_game_distance H hm hg hd hd1 hr hr1 T).2.1⟩
  exact ⟨cover,ICML.NoiselessRate.root_sandwich hr.le (k:=14) (by norm_num) R
    (fun n => (cover n).1) (fun n => (cover n).2)⟩
end ICML.PositiveRate
