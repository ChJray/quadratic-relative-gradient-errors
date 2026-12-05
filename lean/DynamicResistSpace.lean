import DynamicResist
import Plateau
import Mathlib.Analysis.InnerProductSpace.ProdL2

open scoped BigOperators InnerProductSpace
open ICML.Plateau
namespace FiniteHorizon.Dynamic
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
abbrev Padded (V : Type) (T : ℕ) := WithLp 2 (V × EuclideanSpace ℝ (Fin (T+1)))

/-- Hard queries lie in K; the first j dummy coordinates have been exposed. -/
def visible {T : ℕ} (K : Submodule ℝ V) (j : ℕ) : Submodule ℝ (Padded V T) where
  carrier := {x | x.fst∈K ∧ ∀ k : Fin (T+1), j≤k.val → x.snd k=0}
  zero_mem' := ⟨K.zero_mem,fun _ _ => rfl⟩
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,h'⟩
    exact ⟨K.add_mem hx hy,fun k hk => by change x.snd k+y.snd k=0; rw [h k hk,h' k hk,add_zero]⟩
  smul_mem' := by
    rintro a x ⟨hx,h⟩
    exact ⟨K.smul_mem _ hx,fun k hk => by change a*(x.snd k)=0; rw [h k hk,mul_zero]⟩

theorem visible_mono {T i j : ℕ} {K L : Submodule ℝ V} (hk : K≤L) (hij : i≤j) :
    visible (T:=T) K i ≤ visible L j :=
  fun _ h => ⟨hk h.1,fun k hki => h.2 k (hij.trans hki)⟩

theorem visible_axis {T j : ℕ} (K : Submodule ℝ V) (hj : j≤T) :
    ∃ u : Padded V T, u ∈ (visible K j)ᗮ ∧ u∈visible K (j+1) ∧ ‖u‖=1 := by
  let i : Fin (T+1) := ⟨j,by omega⟩
  let e := EuclideanSpace.single i (1:ℝ)
  let u : Padded V T := WithLp.toLp 2 (0,e)
  refine ⟨u,?_,⟨K.zero_mem,?_⟩,?_⟩
  · apply (Submodule.mem_orthogonal _ _).mpr
    intro z hz
    change ⟪z.fst,(0:V)⟫_ℝ+⟪z.snd,e⟫_ℝ=0
    simp [e,EuclideanSpace.inner_single_right,hz.2 i le_rfl]
  · intro k hk
    change EuclideanSpace.single i (1:ℝ) k=0
    have h : k≠i := by intro eq; rw [eq] at hk; change j+1≤j at hk; omega
    simp [EuclideanSpace.single_apply,h]
  · simp [u,e,WithLp.norm_toLp_snd]

def paddedOp {T : ℕ} (B : V →ₗ[ℝ] V) (b : ℝ) : Module.End ℝ (Padded V T) where
  toFun x := WithLp.toLp 2 (B x.fst,b • x.snd)
  map_add' x y := by
    apply WithLp.ofLp_injective
    exact Prod.ext (map_add B _ _) (smul_add ..)
  map_smul' a x := by
    apply WithLp.ofLp_injective
    exact Prod.ext (map_smul B a _) (smul_comm ..)

def pad (T : ℕ) (v : V) : Padded V T := WithLp.toLp 2 (v,0)

theorem padded_report {T : ℕ} (A E : V →ₗ[ℝ] V) (μ : ℝ) :
    paddedOp (T:=T) A μ + (paddedOp E 0).comp (paddedOp A μ) = paddedOp (A+E.comp A) μ := by
  apply LinearMap.ext
  intro x
  apply WithLp.ofLp_injective
  exact Prod.ext rfl (by change μ • x.snd+(0:ℝ) • _ = μ • x.snd; rw [zero_smul,add_zero])

theorem padded_symmetric {T : ℕ} (A : V →ₗ[ℝ] V) (μ : ℝ) (hs : A.IsSymmetric) :
    (paddedOp (T:=T) A μ).IsSymmetric := by
  intro x y
  change ⟪A x.fst,y.fst⟫_ℝ+⟪μ • x.snd,y.snd⟫_ℝ=⟪x.fst,A y.fst⟫_ℝ+⟪x.snd,μ • y.snd⟫_ℝ
  rw [hs,real_inner_smul_left,real_inner_smul_right]

theorem padded_curvature {T : ℕ} (A : V →ₗ[ℝ] V) (μ L : ℝ) (hl : μ≤L)
    (hb : ∀ x, μ*‖x‖^2≤⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ≤L*‖x‖^2) (x : Padded V T) :
    μ*‖x‖^2≤⟪x,paddedOp A μ x⟫_ℝ ∧ ⟪x,paddedOp A μ x⟫_ℝ≤L*‖x‖^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change _ ≤ ⟪x.fst,A x.fst⟫_ℝ+⟪x.snd,μ • x.snd⟫_ℝ ∧ ⟪x.fst,A x.fst⟫_ℝ+⟪x.snd,μ • x.snd⟫_ℝ ≤ _
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  obtain ⟨h₁,h₂⟩ := hb x.fst
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right hl (sq_nonneg ‖x.snd‖)]

theorem padded_error {T : ℕ} (E : V →ₗ[ℝ] V) (δ : ℝ) (hd : 0≤δ)
    (he : ∀ x, ‖E x‖≤δ*‖x‖) (x : Padded V T) : ‖paddedOp E 0 x‖≤δ*‖x‖ := by
  change ‖WithLp.toLp 2 (E x.fst, (0:ℝ) • x.snd)‖ ≤ _
  rw [zero_smul,WithLp.norm_toLp_fst]
  exact (he _).trans (mul_le_mul_of_nonneg_left (WithLp.norm_fst_le (p:=2) _ x) hd)

variable [FiniteDimensional ℝ V]

theorem padded_transcript {T : ℕ} (B : V →ₗ[ℝ] V) (μ : ℝ) (v : V) (r : FreeRule (Padded V T) T) :
    ∃ (U : Padded V T ≃ₗᵢ[ℝ] Padded V T) (d : ℕ → Padded V T),
      (∀ i<T, U (d i)=paddedOp B μ (pad T v+U (r.asked d i))) ∧
        (U (r.finish (fun i => d i.val))).fst∈krylov B v T := by
  let W := fun i => visible (T:=T) (krylov B v i) i
  let P := fun i => visible (T:=T) (krylov B v i) (i+1)
  obtain ⟨U,d,hd,hy⟩ := resisting_transcript r (fun x => paddedOp B μ (pad T v+x)) W P
    (fun _ _ => visible_mono le_rfl (Nat.le_succ _))
    (fun _ _ => visible_mono (krylov_mono _ _ (Nat.le_succ _)) le_rfl)
    (fun j hj => visible_axis _ hj) (by
      intro i _ x hx
      constructor
      · change B (v+x.fst)∈krylov B v (i+1)
        rw [map_add]
        apply Submodule.add_mem _ _ (apply_mem_next B v i hx.1)
        exact Submodule.subset_span ⟨1,by omega,by omega,by simp⟩
      · intro k hk
        change μ*(0+x.snd k)=0
        rw [hx.2 k hk,add_zero,mul_zero])
  exact ⟨U,d,hd,hy.1⟩

end
end FiniteHorizon.Dynamic
