import FaberVerifiedExterior
import GreenTransfer
import Mathlib.Topology.Algebra.Polynomial

/-! Bernstein–Walsh on a compact convex body. The inverted conformal chart is
only required on its open disk. Compactness controls the outer annulus,
so no boundary extension of the chart is needed. -/
noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Polynomial

/-- The inverse exterior map, in the disk variable w, has a simple pole at zero. -/
theorem inverse_numerator {a : ℂ} {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hi : InjOn g (ball 0 1)) (hg0 : g 0=0) (hd : deriv g 0 ≠ 0) :
    ∃ b : ℂ → ℂ, DifferentiableOn ℂ b (ball 0 1) ∧ b 0=(deriv g 0)⁻¹ ∧
      ∀ w ∈ ball (0 : ℂ) 1, w ≠ 0 → b w / w = a + (g w)⁻¹ := by
  let D := dslope g 0
  have hD : DifferentiableOn ℂ D (ball 0 1) :=
    (Complex.differentiableOn_dslope (ball_mem_nhds _ zero_lt_one)).mpr hg
  have eqn (w : ℂ) (hw : w ≠ 0) : D w = (g w) / w := by
    simp [D, dslope_of_ne _ hw, slope_def_module, hg0, div_eq_inv_mul]
  have hn : ∀ w ∈ ball (0:ℂ) 1, D w ≠ 0 := by
    intro w hw
    by_cases hz : w=0
    · simpa [D,hz] using hd
    · rw [eqn w hz]
      exact div_ne_zero (fun he => hz (hi hw (mem_ball_self zero_lt_one) (he.trans hg0.symm))) hz
  refine ⟨fun w => a*w+(D w)⁻¹,
    ((differentiableOn_const _).mul differentiableOn_id).add (hD.inv hn), by simp [D], ?_⟩
  intro w hw hn
  change (a*w+(D w)⁻¹)/w=_
  rw [eqn w hn, inv_div]
  field_simp [hn]

theorem outer_circle_bound {K : Set ℂ} {a : ℂ} (ha : a ∈ K) {f g : ℂ → ℂ}
    (ho : IsOpen (invertedExterior K a)) (hf : DifferentiableOn ℂ f (invertedExterior K a))
    (hb : BijOn f (invertedExterior K a) (ball 0 1))
    (hi : InvOn g f (invertedExterior K a) (ball 0 1)) (hf0 : f 0=0)
    (P : Polynomial ℂ) {M E : ℝ} (hE : M<E) (hP : ∀ z∈K, ‖P.eval z‖≤M) :
    ∃ ρ : ℝ, ρ<1 ∧ ∀ w ∈ ball (0:ℂ) 1, ρ<‖w‖ → ‖P.eval (a + (g w)⁻¹)‖ ≤ E := by
  have mem0 := zero_mem_invertedExterior K a
  have hnb := (hf.continuousOn.continuousAt (ho.mem_nhds mem0)).preimage_mem_nhds
    (show ball (0:ℂ) (1/2) ∈ 𝓝 (f 0) by rw [hf0]; exact ball_mem_nhds _ (by norm_num))
  obtain ⟨d, hd, hdf⟩ := Metric.mem_nhds_iff.mp hnb
  let S := closedBall a d⁻¹ ∩ {z : ℂ | E ≤ ‖P.eval z‖}
  have hS : IsCompact S := (isCompact_closedBall a d⁻¹).inter_right
    (isClosed_le continuous_const P.continuous.norm)
  have Hext {z : ℂ} (hz : z ∈ S) : z ∉ K := fun hk => (hP z hk).not_gt (hE.trans_le hz.2)
  let H (z : ℂ) := f (z-a)⁻¹
  have harg {z : ℂ} (hz : z ∈ S) : (z-a)⁻¹ ∈ invertedExterior K a := by
    right
    simpa only [inv_inv,add_sub_cancel] using Hext hz
  have hcont : ContinuousOn H S := hf.continuousOn.comp
    ((continuous_id.sub continuous_const).continuousOn.inv₀
      (fun z hz he => Hext hz ((sub_eq_zero.mp (show z-a=0 from he)) ▸ ha))) (fun _ hz => harg hz)
  have hlt {z : ℂ} (hz : z ∈ S) : ‖H z‖ < 1 := mem_ball_zero_iff.mp (hb.mapsTo (harg hz))
  have hmax : ∃ r : ℝ, r<1 ∧ ∀ z∈S, ‖H z‖≤r := by
    rcases S.eq_empty_or_nonempty with emp | hne
    · exact ⟨0, zero_lt_one, by simp [emp]⟩
    · obtain ⟨x,hx,hxM⟩ := hS.exists_isMaxOn hne hcont.norm
      exact ⟨_,hlt hx, fun y hy => hxM hy⟩
  obtain ⟨r,hr,hrb⟩ := hmax
  refine ⟨max (1/2) r, max_lt (by norm_num) hr, ?_⟩
  intro w hw hwr
  have hg0 : g w ≠ 0 := by
    intro bad
    have := hi.2 hw
    rw [bad,hf0] at this
    rw [← this,norm_zero] at hwr
    linarith [le_max_left (1/2:ℝ) r]
  have hnorm : d ≤ ‖g w‖ := by
    by_contra! hn
    have hsmall := hdf (mem_ball_zero_iff.mpr hn)
    change f (g w) ∈ ball (0:ℂ) (1/2) at hsmall
    rw [hi.2 hw, mem_ball_zero_iff] at hsmall
    linarith [le_max_left (1/2:ℝ) r]
  have hc : a + (g w)⁻¹ ∈ closedBall a d⁻¹ := by
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_inv]
    exact inv_anti₀ hd hnorm
  by_contra! he
  have hm := hrb _ (show a+(g w)⁻¹ ∈ S from ⟨hc,he.le⟩)
  simp only [H,add_sub_cancel_left,inv_inv,hi.2 hw] at hm
  exact (lt_of_le_of_lt (le_max_right _ r) hwr).not_ge hm

/-- Sharp exterior polynomial bound with no regularity assumption on the boundary. -/
theorem bernsteinWalsh_disk {K : Set ℂ} {a : ℂ} (ha : a ∈ K) {f g : ℂ → ℂ}
    (ho : IsOpen (invertedExterior K a)) (hf : DifferentiableOn ℂ f (invertedExterior K a))
    (hg : DifferentiableOn ℂ g (ball 0 1)) (hb : BijOn f (invertedExterior K a) (ball 0 1))
    (hc : BijOn g (ball 0 1) (invertedExterior K a))
    (hi : InvOn g f (invertedExterior K a) (ball 0 1)) (hf0 : f 0=0)
    (hg0 : g 0=0) (hdg : deriv g 0≠0)
    (P : Polynomial ℂ) (T : ℕ) (hd : P.natDegree≤T) {M : ℝ} (hP : ∀ z∈K, ‖P.eval z‖≤M)
    {w : ℂ} (hw : w ∈ ball (0:ℂ) 1) (hn : w ≠ 0) :
    ‖w‖^T * ‖P.eval (a+(g w)⁻¹)‖ ≤ M := by
  obtain ⟨b, hbd, _, he⟩ := inverse_numerator (a := a) hg hc.injOn hg0 hdg
  let Q (w : ℂ) := ∑ i ∈ Finset.range (T+1), P.coeff i * (b w)^i * w^(T-i)
  have hQ : DifferentiableOn ℂ Q (ball 0 1) := by
    apply DifferentiableOn.fun_sum
    intro i _
    exact (((differentiableOn_const _).mul (hbd.pow i)).mul (differentiableOn_id.pow _))
  have eqQ {v : ℂ} (hv : v ∈ ball (0:ℂ) 1) (hnv : v≠0) :
      Q v=v^T * P.eval (a+(g v)⁻¹) := by
    rw [← he v hv hnv,eval_eq_sum_range' (Nat.lt_succ_of_le hd),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have h : i≤T := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [div_pow,show v^T = v^(T-i)*v^i by rw [← pow_add,Nat.sub_add_cancel h]]
    field_simp [hnv]
  rw [← norm_pow, ← norm_mul, ← eqQ hw hn]
  by_contra! bad
  obtain ⟨E,hE,hlow⟩ := exists_between bad
  apply hlow.not_ge
  obtain ⟨r,hr,houter⟩ := outer_circle_bound ha ho hf hb hi hf0 P hE hP
  obtain ⟨s,hs,hs1⟩ := exists_between (max_lt hr (mem_ball_zero_iff.mp hw))
  have hs0 : 0<s := (norm_nonneg w).trans_lt ((le_max_right _ _).trans_lt hs)
  apply Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := (0:ℂ)) (r:=s))
  · exact ⟨hQ.mono (ball_subset_ball hs1.le), hQ.continuousOn.mono (by
      rw [closure_ball _ hs0.ne']; exact closedBall_subset_ball hs1)⟩
  · intro v hv
    have e : ‖v‖=s := by simpa [frontier_ball _ hs0.ne'] using hv
    have hv1 := mem_ball_zero_iff.mpr (e.trans_lt hs1)
    have hv0 := norm_pos_iff.mp (hs0.trans_eq e.symm)
    rw [eqQ hv1 hv0, norm_mul,norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (e.trans_le hs1.le))).trans
      (houter v hv1 ((le_max_left _ _).trans_lt (hs.trans_eq e.symm)))
  · exact subset_closure (mem_ball_zero_iff.mpr ((le_max_right _ _).trans_lt hs))

#print axioms bernsteinWalsh_disk
end QuadraticRate.ExteriorChart
