import FreeRandomPolicy
import FreeRandomBall

/-! Construction and legality of the randomly rotated replicated hard instance.
Coordinates in a replica are indexed by hard-space row and multiplicity column. -/
open scoped InnerProductSpace BigOperators
open ICML.Plateau
namespace FiniteHorizon.Dynamic
noncomputable section

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {μ L δ : ℝ}

def FixedOracle.op (I : FixedOracle V μ L δ) : Module.End ℝ V := I.A+I.E.comp I.A

def isometricConjugate (U : V ≃ₗᵢ[ℝ] W) (A : Module.End ℝ V) : Module.End ℝ W :=
  U.toLinearEquiv.toLinearMap.comp (A.comp U.symm.toLinearEquiv.toLinearMap)

def FixedOracle.transport (I : FixedOracle V μ L δ) (U : V ≃ₗᵢ[ℝ] W) : FixedOracle W μ L δ where
  A := isometricConjugate U I.A
  E := isometricConjugate U I.E
  v := U I.v
  symmetric := by
    intro x y
    change ⟪U (I.A (U.symm x)),y⟫_ℝ = ⟪x,U (I.A (U.symm y))⟫_ℝ
    rw [← U.apply_symm_apply y, U.inner_map_map, ← U.apply_symm_apply x, U.inner_map_map]
    simpa using I.symmetric (U.symm x) (U.symm y)
  curvature := by
    intro x
    change μ*‖x‖^2 ≤ ⟪x,U (I.A (U.symm x))⟫_ℝ ∧ ⟪x,U (I.A (U.symm x))⟫_ℝ ≤ L*‖x‖^2
    simpa only [← U.inner_map_map (U.symm x) (I.A (U.symm x)), U.apply_symm_apply, U.symm.norm_map]
      using I.curvature (U.symm x)
  budget := by
    intro x
    change ‖U (I.E (U.symm x))‖ ≤ _
    simpa only [U.norm_map,U.symm.norm_map] using I.budget (U.symm x)

theorem FixedOracle.transport_op (I : FixedOracle V μ L δ) (U : V ≃ₗᵢ[ℝ] W) (x : V) :
    (I.transport U).op (U x) = U (I.op x) := by
  change U (I.A (U.symm (U x))) + U (I.E (U.symm (U (I.A (U.symm (U x)))))) = U (I.A x + I.E (I.A x))
  simp only [U.symm_apply_apply,map_add]

theorem FixedOracle.transport_report (I : FixedOracle V μ L δ) (U : V ≃ₗᵢ[ℝ] W) (x : W) :
    (I.transport U).report x = U (I.report (U.symm x)) := by
  change (I.transport U).op (U I.v + x) = U (I.op (I.v+U.symm x))
  rw [← I.transport_op U, U.map_add,U.apply_symm_apply]

theorem FixedOracle.transport_powers (I : FixedOracle V μ L δ) (U : V ≃ₗᵢ[ℝ] W) (n : ℕ) :
    powers (I.transport U).op (U I.v) n = U (powers I.op I.v n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [powers,powers,ih,I.transport_op]

/-- An attained SDP objective gives a coordinate hard space and a unit signal
whose squared Krylov residual is at least that objective. -/
theorem coordinate_hard_instance {T : ℕ} {h : ℝ} (gap : μ<L) (nonneg : 0≤δ)
    (hp : h ∈ primalValues T μ L δ) :
    ∃ I : FixedOracle (Multiplicity ((T+1)+(T+1))) μ L δ,
      ‖I.v‖^2=1 ∧ h ≤ ‖(krylov I.op I.v T)ᗮ.starProjection I.v‖^2 := by
  obtain ⟨A,E,v,sym,cur,err,hn,hp⟩ := standard_hard_instance μ L δ h gap nonneg hp
  let I : FixedOracle (HardSpace T) μ L δ := ⟨A,E,v,sym,cur,err⟩
  let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finSumFinEquiv (m:=T+1) (n:=T+1))
  let F := I.transport U
  let K := krylov F.op F.v T
  refine ⟨F,?_,?_⟩
  · change ‖U v‖^2=1
    rwa [U.norm_map]
  have mem : - K.starProjection F.v ∈ K := K.neg_mem (K.orthogonalProjection F.v).prop
  obtain ⟨c,hc⟩ := ICML.Cert.coefficients_of_krylov F.op F.v T mem
  have wire : weightedPrefix c (fun i => powers F.op F.v (i+1)) T =
      U (weightedPrefix c (fun i => powers I.op I.v (i+1)) T) := by
    simp only [weightedPrefix,map_sum,map_smul]
    exact Finset.sum_congr rfl (fun i _ => congrArg (fun z => c i • z) (I.transport_powers U (i+1)))
  have res := K.starProjection_add_starProjection_orthogonal F.v
  have e : Kᗮ.starProjection F.v = U (v + weightedPrefix c (fun i => powers I.op I.v (i+1)) T) := by
    rw [map_add,← wire,← hc]
    change Kᗮ.starProjection F.v = F.v + -K.starProjection F.v
    rw [← sub_eq_add_neg]
    exact eq_sub_of_add_eq' res
  change h ≤ ‖Kᗮ.starProjection F.v‖^2
  rw [e,U.norm_map]
  exact hp c

variable {s M : ℕ}

/-- Read one multiplicity column in the replicated row representation. -/
def readColumn (x : Replica s (Multiplicity M)) (j : Fin M) : Multiplicity s :=
  WithLp.toLp 2 (fun i => x i j)

def replicaOp (A : Module.End ℝ (Multiplicity s)) :
    Module.End ℝ (Replica s (Multiplicity M)) where
  toFun x := WithLp.toLp 2 (fun i => WithLp.toLp 2 (fun j => A (readColumn x j) i))
  map_add' x y := by
    ext i j
    change A (readColumn (x+y) j) i = A (readColumn x j) i + A (readColumn y j) i
    rw [show readColumn (x+y) j=readColumn x j+readColumn y j from rfl,map_add]
    rfl
  map_smul' a x := by
    ext i j
    change A (readColumn (a•x) j) i = a*A (readColumn x j) i
    rw [show readColumn (a•x) j=a•readColumn x j from rfl,map_smul]
    rfl

theorem readColumn_op (A : Module.End ℝ (Multiplicity s)) (x : Replica s (Multiplicity M)) (j : Fin M) :
    readColumn (replicaOp A x) j=A (readColumn x j) := rfl

theorem replica_inner_columns (x y : Replica s (Multiplicity M)) :
    ⟪x,y⟫_ℝ=∑ j,⟪readColumn x j,readColumn y j⟫_ℝ := by
  simp only [PiLp.inner_apply]
  exact Finset.sum_comm

theorem replica_sq_columns (x : Replica s (Multiplicity M)) :
    ‖x‖^2=∑ j,‖readColumn x j‖^2 := by
  simpa only [real_inner_self_eq_norm_sq] using replica_inner_columns x x

/-- Amplifying each eigenspace by M preserves symmetry, the Hessian spectrum
bounds, and the pointwise relative-error constraint. -/
def FixedOracle.replicate (I : FixedOracle (Multiplicity s) μ L δ) (e : Multiplicity M)
    (nonneg : 0≤δ) : FixedOracle (Replica s (Multiplicity M)) μ L δ where
  A := replicaOp I.A
  E := replicaOp I.E
  v := signal I.v e
  symmetric := by
    intro x y
    rw [replica_inner_columns,replica_inner_columns]
    exact Finset.sum_congr rfl (fun j _ => I.symmetric (readColumn x j) (readColumn y j))
  curvature := by
    intro x
    rw [replica_inner_columns,replica_sq_columns,Finset.mul_sum,Finset.mul_sum]
    exact ⟨Finset.sum_le_sum fun j _ => (I.curvature (readColumn x j)).1,
      Finset.sum_le_sum fun j _ => (I.curvature (readColumn x j)).2⟩
  budget := by
    intro x
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg nonneg (norm_nonneg _))).mp
    rw [replica_sq_columns,mul_pow,replica_sq_columns,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    simpa only [readColumn_op,mul_pow] using
      (sq_le_sq₀ (norm_nonneg _) (mul_nonneg nonneg (norm_nonneg _))).2 (I.budget (readColumn x j))

theorem FixedOracle.replicate_op (I : FixedOracle (Multiplicity s) μ L δ)
    (e : Multiplicity M) (hd : 0≤δ) : (I.replicate e hd).op = replicaOp I.op := by
  ext x i j
  rfl

end
end FiniteHorizon.Dynamic
