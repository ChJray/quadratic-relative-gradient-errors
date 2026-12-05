import ConicSeparation
import DynamicCone
import Mathlib.Analysis.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace SDPBridge
open FiniteHorizon.Dynamic Set Filter
open scoped Matrix Topology BigOperators Matrix.Norms.Elementwise
set_option maxHeartbeats 600000
noncomputable section

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Positive definite symmetric matrices form an open cone, also for empty
index types. Compactness of the unit sphere makes pointwise positivity uniform. -/
theorem open_posDef : IsOpen {A : Sym ι | A.1.PosDef} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro A hA
  let f := fun (t : Sym ι × (ι → ℝ)) => t.2 ⬝ᵥ (t.1.val *ᵥ t.2)
  have he (i j : ι) : Continuous (fun t : Sym ι × (ι → ℝ) => t.1.val i j) :=
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))
  have cf : Continuous f := by
    change Continuous fun t : Sym ι × (ι → ℝ) => ∑ i, t.2 i * ∑ j, t.1.val i j * t.2 j
    exact continuous_finset_sum _ (fun i _ => ((continuous_apply i).comp continuous_snd).mul
      (continuous_finset_sum _ (fun j _ => (he i j).mul ((continuous_apply j).comp continuous_snd))))
  have hn : ∀ᶠ B : Sym ι in 𝓝 A, ∀ x ∈ Metric.sphere (0 : ι → ℝ) 1, 0 < f (B,x) := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro x hx
    apply cf.continuousAt.eventually (lt_mem_nhds ?_)
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    simpa [f] using hA.2 x hx0
  filter_upwards [hn] with B hb
  refine ⟨B.2, ?_⟩
  intro x hx
  let a := ‖x‖⁻¹
  have ha : 0<a := inv_pos.mpr (norm_pos_iff.mpr hx)
  have unit : a • x ∈ Metric.sphere (0 : ι → ℝ) 1 := by
    simp [a, norm_smul,
      norm_ne_zero_iff.mpr hx]
  have hh := hb (a • x) unit
  simp only [f, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul] at hh
  simpa only [star_trivial] using pos_of_mul_pos_right (pos_of_mul_pos_right hh ha.le) ha.le

theorem convex_posDef : Convex ℝ {A : Sym ι | A.1.PosDef} := by
  apply convex_iff_forall_pos.mpr
  intro A hA B hB a b ha hb _
  exact (hA.smul ha).add (hB.smul hb)

/-- The two SDP inequality blocks have independent PSD matrix multipliers.
All structural cone assumptions are proved here in the self-adjoint ambient space. -/
theorem two_psd_multipliers (S : Set ((Sym ι × Sym κ) × ℝ)) (η : ℝ)
    (hc : Convex ℝ S)
    (hfeas : ∃ z ∈ S, z.1.1.val.PosDef ∧ z.1.2.val.PosDef)
    (hub : ∀ z ∈ S, z.1.1.val.PosSemidef → z.1.2.val.PosSemidef → z.2 ≤ η) :
    ∃ P : Matrix ι ι ℝ, ∃ Q : Matrix κ κ ℝ, P.PosSemidef ∧ Q.PosSemidef ∧
      ∀ z ∈ S, z.2 + pairing P z.1.1.val + pairing Q z.1.2.val ≤ η := by
  classical
  let K : Set (Sym ι × Sym κ) := {A | A.1.val.PosSemidef ∧ A.2.val.PosSemidef}
  let O : Set (Sym ι × Sym κ) := {A : Sym ι | A.val.PosDef} ×ˢ {B : Sym κ | B.val.PosDef}
  obtain ⟨F,hplus,hall⟩ := ConicSeparation.conic_dual_of_slater
    (K := K) (O := O) (S := S) (η := η) (open_posDef.prod open_posDef)
    (convex_posDef.prod convex_posDef) hc
    (fun _ h t ht => ⟨h.1.smul ht,h.2.smul ht⟩)
    (fun _ h _ k t ht => ⟨h.1.add_posSemidef (k.1.smul ht.le),
      h.2.add_posSemidef (k.2.smul ht.le)⟩)
    hfeas (fun z hz h => hub z hz h.1.posSemidef h.2.posSemidef)
  let f := F.toLinearMap.comp (LinearMap.inl ℝ (Sym ι) (Sym κ))
  let g := F.toLinearMap.comp (LinearMap.inr ℝ (Sym ι) (Sym κ))
  obtain ⟨P,hP,hf⟩ := psd_dual_representative f (fun X hx => hplus (X,0) ⟨hx,.zero⟩)
  obtain ⟨Q,hQ,hg⟩ := psd_dual_representative g (fun X hx => hplus (0,X) ⟨.zero,hx⟩)
  refine ⟨P,Q,hP,hQ,?_⟩
  intro z hz
  rw [← hf, ← hg, add_assoc]
  have eq : F z.1 = f z.1.1 + g z.1.2 := by
    change F z.1 = F (z.1.1,0) + F (0,z.1.2)
    rw [← map_add]; simp
  simpa only [eq] using hall _ hz

end
end SDPBridge
