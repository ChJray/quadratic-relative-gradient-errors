import DynamicHaar

/-! The replicated Euclidean signal and nuisance spaces in the random
orientation lower bound. Matrices are represented as vectors of rows. -/
open scoped BigOperators InnerProductSpace
namespace FiniteHorizon.Dynamic
noncomputable section

variable {s : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
abbrev Replica (s : ℕ) (H : Type*) := PiLp 2 (fun _ : Fin s => H)
def signal (v : EuclideanSpace ℝ (Fin s)) (e : H) : Replica s H :=
  WithLp.toLp 2 (fun i => v i • e)

/-- The space (K ⊗ e) + (ℝˢ ⊗ D) in row coordinates. -/
def revealedSpace (K : Submodule ℝ (EuclideanSpace ℝ (Fin s))) (e : H)
    (D : Submodule ℝ H) : Submodule ℝ (Replica s H) where
  carrier := {x | ∃ k ∈ K, ∀ i, x i - k i • e ∈ D}
  zero_mem' := ⟨0,K.zero_mem,by simp⟩
  add_mem' := by
    rintro x y ⟨k,hk,hx⟩ ⟨l,hl,hy⟩
    refine ⟨k+l,K.add_mem hk hl,fun i => ?_⟩
    change (x i + y i) - (k i + l i) • e ∈ D
    rw [add_smul]
    convert D.add_mem (hx i) (hy i) using 1
    abel
  smul_mem' := by
    rintro a x ⟨k,hk,hx⟩
    refine ⟨a•k,K.smul_mem _ hk,fun i => ?_⟩
    change a • x i - (a * k i) • e ∈ D
    simpa only [smul_sub,smul_smul] using D.smul_mem a (hx i)

theorem signal_inner (v k : EuclideanSpace ℝ (Fin s)) (e p : H) :
    ⟪signal v e,signal k p⟫_ℝ = ⟪v,k⟫_ℝ * ⟪e,p⟫_ℝ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪v i • e,k i • p⟫_ℝ = ⟪v i,k i⟫_ℝ * ⟪e,p⟫_ℝ
  rw [real_inner_smul_left,real_inner_smul_right]
  change _ = (k i * v i) * _
  ring

theorem signal_norm_sq (v : EuclideanSpace ℝ (Fin s)) (e : H) :
    ‖signal v e‖^2=‖v‖^2*‖e‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using signal_inner v v e e

variable [FiniteDimensional ℝ H]

theorem replica_projection (K : Submodule ℝ (EuclideanSpace ℝ (Fin s))) (D : Submodule ℝ H)
    (v : EuclideanSpace ℝ (Fin s)) (e : H) :
    (revealedSpace K e D)ᗮ.starProjection (signal v e) =
      signal (Kᗮ.starProjection v) (Dᗮ.starProjection e) := by
  let p := Kᗮ.starProjection v
  let f := Dᗮ.starProjection e
  have hp : p ∈ Kᗮ := (Kᗮ.orthogonalProjection v).prop
  have hf : f ∈ Dᗮ := (Dᗮ.orthogonalProjection e).prop
  apply Submodule.eq_starProjection_of_mem_orthogonal
  · apply (Submodule.mem_orthogonal _ _).mpr
    rintro x ⟨k,hk,hx⟩
    change ⟪x,signal p f⟫_ℝ=0
    have hz : ⟪x-signal k e,signal p f⟫_ℝ=0 := by
      rw [PiLp.inner_apply]
      apply Finset.sum_eq_zero
      intro i _
      change ⟪x i-k i • e,p i • f⟫_ℝ=0
      rw [real_inner_smul_right,Submodule.inner_right_of_mem_orthogonal (hx i) hf,mul_zero]
    rw [inner_sub_left,signal_inner,Submodule.inner_right_of_mem_orthogonal hk hp,zero_mul,sub_zero] at hz
    exact hz
  · rw [Submodule.orthogonal_orthogonal]
    refine ⟨K.starProjection v,(K.orthogonalProjection v).prop,fun i => ?_⟩
    have hvi := congrArg (fun z : EuclideanSpace ℝ (Fin s) => z i)
      (K.starProjection_add_starProjection_orthogonal v)
    change (K.starProjection v) i + p i = v i at hvi
    have hef : D.starProjection e + f = e := D.starProjection_add_starProjection_orthogonal e
    change v i • e - p i • f - (K.starProjection v) i • e ∈ D
    rw [← hvi,add_smul]
    convert D.smul_mem (p i) (D.orthogonalProjection e).prop using 1
    change _ = p i • D.starProjection e
    have heq : e-f=D.starProjection e := by linear_combination (norm := abel) -hef
    rw [← heq,smul_sub]
    abel

theorem replica_distance_sq (K : Submodule ℝ (EuclideanSpace ℝ (Fin s))) (D : Submodule ℝ H)
    (v : EuclideanSpace ℝ (Fin s)) (e : H) :
    ‖(revealedSpace K e D)ᗮ.starProjection (signal v e)‖^2 =
      ‖Kᗮ.starProjection v‖^2 * ‖Dᗮ.starProjection e‖^2 := by
  rw [replica_projection,signal_norm_sq]

end
end FiniteHorizon.Dynamic
