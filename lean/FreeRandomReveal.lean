import FreeRandomInstance

open scoped InnerProductSpace BigOperators
open ICML.Plateau
namespace FiniteHorizon.Dynamic
noncomputable section
variable {s M n : ℕ}

theorem replicaOp_rows (A : Module.End ℝ (Multiplicity s)) (x : Replica s (Multiplicity M)) (i : Fin s) :
    replicaOp A x i = ∑ k, (A ((EuclideanSpace.basisFun (Fin s) ℝ) k) i) • x k := by
  let b := EuclideanSpace.basisFun (Fin s) ℝ
  ext j
  change A (readColumn x j) i = _
  have h := congrArg (fun z : Multiplicity s => A z i) (b.sum_repr (readColumn x j))
  simp only [map_sum,map_smul] at h
  symm
  rw [← h]
  change (PiLp.projₗ (𝕜:=ℝ) 2 (fun _ : Fin M => ℝ) j) (∑ k, A (b k) i • x k) =
    (PiLp.projₗ (𝕜:=ℝ) 2 (fun _ : Fin s => ℝ) i) (∑ k, b.repr (readColumn x j) k • A (b k))
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact mul_comm _ _

theorem replicaOp_signal (A : Module.End ℝ (Multiplicity s)) (v : Multiplicity s) (e : Multiplicity M) :
    replicaOp A (signal v e) = signal (A v) e := by
  ext i j
  change A (readColumn (signal v e) j) i = (A v i) * e j
  have hh : readColumn (signal v e) j=e j • v := by
    ext k
    exact mul_comm _ _
  rw [hh,map_smul]
  exact mul_comm _ _

/-- The full raw buffer can be used for every comparison space: unused future
draws are only an enlargement in this pathwise algebra argument. -/
def physicalReveal (A : Module.End ℝ (Multiplicity s)) (v : Multiplicity s) (e : Multiplicity M)
    (X : RawBallSamples s M n) (t : ℕ) : Submodule ℝ (Replica s (Multiplicity M)) :=
  revealedSpace (krylov A v t) e (rowSpace (sampleToColumns X))

theorem physicalReveal_mono (A : Module.End ℝ (Multiplicity s)) (v : Multiplicity s)
    (e : Multiplicity M) (X : RawBallSamples s M n) : Monotone (physicalReveal A v e X) := by
  rintro i j hij x ⟨k,hk,h⟩
  exact ⟨k,krylov_mono A v hij hk,h⟩

theorem physicalReveal_raw (A : Module.End ℝ (Multiplicity s)) (v : Multiplicity s)
    (e : Multiplicity M) (X : RawBallSamples s M n) (t : ℕ) (j : Fin n) :
    X j ∈ physicalReveal A v e X t := by
  refine ⟨0,Submodule.zero_mem _,?_⟩
  intro i
  change X j i - (0:ℝ) • e ∈ _
  rw [zero_smul,sub_zero]
  apply Submodule.subset_span
  refine ⟨finProdFinEquiv (j,i),?_⟩
  ext u
  change X (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1
    (finProdFinEquiv.symm (finProdFinEquiv (j,i))).2 u=X j i u
  rw [finProdFinEquiv.symm_apply_apply]

theorem physicalReveal_report (A : Module.End ℝ (Multiplicity s)) (v : Multiplicity s)
    (e : Multiplicity M) (X : RawBallSamples s M n) (t : ℕ)
    (x : Replica s (Multiplicity M)) (hx : x∈physicalReveal A v e X t) :
    replicaOp A (signal v e + x) ∈ physicalReveal A v e X (t+1) := by
  obtain ⟨k,hk,hw⟩ := hx
  let D := rowSpace (sampleToColumns X)
  let z := x-signal k e
  have hz (i : Fin s) : z i ∈ D := hw i
  have hA (i : Fin s) : replicaOp A z i ∈ D := by
    rw [replicaOp_rows]
    exact D.sum_mem (fun k _ => D.smul_mem _ (hz k))
  have hv : A v∈krylov A v (t+1) := Submodule.subset_span
    ⟨1,by decide,Nat.succ_le_succ (Nat.zero_le _),by simp⟩
  refine ⟨A v+A k,(krylov A v (t+1)).add_mem hv (apply_mem_next A v t hk),?_⟩
  intro i
  rw [map_add,replicaOp_signal]
  have heq := congrArg (fun w : Replica s (Multiplicity M) => w i)
    (show replicaOp A z=replicaOp A x-signal (A k) e by rw [show z=x-signal k e from rfl,map_sub,replicaOp_signal])
  have hi : replicaOp A z i=replicaOp A x i-A k i • e := heq
  change A v i • e + replicaOp A x i - (A v i + A k i) • e ∈ D
  rw [add_smul,show A v i • e + replicaOp A x i - (A v i • e + A k i • e)=replicaOp A x i-A k i • e by abel, ← hi]
  exact hA i

end
end FiniteHorizon.Dynamic
