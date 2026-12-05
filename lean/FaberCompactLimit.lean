import FaberVerifiedContact
import FaberSharpMaximum

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Complex Filter Topology
open scoped ComplexConjugate

theorem DiskChart.no_bad_of_boundary_limit {K : Set ℂ} {a : ℂ} (A : DiskChart K a)
    (hK : IsCompact K) (hk : Convex ℝ K) (ha : a∈K) (n : ℕ)
    (contact : ∀ {v c : ℕ→ℂ} {η l : ℂ}, ‖η‖=1 → l∈K →
      (∀ j,v j∈ball (0:ℂ) 1) → (∀ j,0<‖v j‖) → Tendsto v atTop (𝓝 η) →
      (∀ j,c j∈K) → Tendsto c atTop (𝓝 l) → ∀ {C : ℝ}, 0<C →
      (∀ j, ‖A.physical (v j)-c j‖≤C*(1-‖v j‖)) →
      ‖(A.faberPolynomial n).eval l-(conj η)^n‖≤1)
    (b : ℝ) (hb : 1<b) (v : ℕ→ℂ) (vin : ∀ j,v j∈ball (0:ℂ) 1)
    (hv : Tendsto (fun j => ‖v j‖) atTop (𝓝 1)) (bad : ∀ j, b≤‖A.remainder n (v j)‖) : False := by
  obtain ⟨C,Cp,dist⟩ := A.contact_distance hK hk ha
  obtain ⟨J,hJ⟩ := eventually_atTop.1 (hv.eventually (lt_mem_nhds (by norm_num : (1/2:ℝ)<1)))
  let V (j : ℕ) := v (j+J)
  have vin' (j) : V j∈ball (0:ℂ) 1 := vin _
  have half (j : ℕ) : 1/2≤‖V j‖ := (hJ (j+J) (by omega)).le
  choose c cin small using fun j => dist _ (vin' j) (half j)
  let pair := fun j => (V j,c j)
  obtain ⟨⟨η,l⟩,hkl,φ,mono,hsub⟩ := ((isCompact_closedBall (0:ℂ) 1).prod hK).tendsto_subseq
    (x:=pair) (fun j => ⟨ball_subset_closedBall (vin' j),cin j⟩)
  have vz : Tendsto (V ∘ φ) atTop (𝓝 η) := continuous_fst.continuousAt.tendsto.comp hsub
  have cz : Tendsto (c ∘ φ) atTop (𝓝 l) := continuous_snd.continuousAt.tendsto.comp hsub
  have vn : Tendsto (fun j => ‖V (φ j)‖) atTop (𝓝 1) :=
    hv.comp ((tendsto_add_atTop_nat J).comp mono.tendsto_atTop)
  have hn : ‖η‖=1 := tendsto_nhds_unique vz.norm vn
  have pv (j : ℕ) : 0<‖V (φ j)‖ := lt_of_lt_of_le (by norm_num) (half _)
  have lim := contact (v:=V ∘ φ) (c:=c ∘ φ) hn hkl.2 (fun j => vin' _) pv vz
    (fun j => cin _) cz Cp (fun j => small _)
  have tend : Tendsto (fun j => A.physical (V (φ j))-c (φ j)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero (fun _ => norm_nonneg _) (fun _ => small _)
      (by simpa using ((tendsto_const_nhds (x:=(1:ℝ))).sub vn).const_mul C)
  have phys : Tendsto (fun j => A.physical (V (φ j))) atTop (𝓝 l) := by
    simpa only [Function.comp_apply,sub_add_cancel,zero_add] using tend.add cz
  have η0 : η≠0 := norm_pos_iff.mp (hn.symm ▸ zero_lt_one)
  have equ : conj η=η⁻¹ := by
    calc
      _ = (conj η*η)*η⁻¹ := by field_simp
      _ = _ := by rw [Complex.conj_mul',hn]; norm_num
  have full : Tendsto (fun j => ‖(A.faberPolynomial n).eval (A.physical (V (φ j)))-(V (φ j))⁻¹^n‖)
      atTop (𝓝 ‖(A.faberPolynomial n).eval l-η⁻¹^n‖) :=
    (((A.faberPolynomial n).continuous.continuousAt.tendsto.comp phys).sub
      ((vz.inv₀ η0).pow n)).norm
  have lo (j : ℕ) : b≤‖(A.faberPolynomial n).eval (A.physical (V (φ j)))-(V (φ j))⁻¹^n‖ := by
    have h : b ≤ ‖A.remainder n (V (φ j))‖ := bad (φ j+J)
    simpa only [DiskChart.remainder,if_neg (norm_pos_iff.mp (pv j)),DiskChart.physical] using h
  have contra : b ≤ ‖(A.faberPolynomial n).eval l-η⁻¹^n‖ :=
    ge_of_tendsto full (Eventually.of_forall lo)
  rw [←equ] at contra
  exact hb.not_ge (contra.trans lim)
end QuadraticRate.ExteriorChart
