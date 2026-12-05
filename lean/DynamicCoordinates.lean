import DynamicCone
import DynamicPhysical

/-! Monomial-indexed finite matrices meet the causal, natural-indexed scalar tape. -/

open scoped Matrix BigOperators InnerProductSpace

namespace FiniteHorizon.Dynamic

noncomputable section

def dualSlack {T : ℕ} (δ η : ℝ) (q : Fin (T+1) → ℝ) (P : Matrix (Fin T) (Fin T) ℝ)
    (z : ℝ) (y : Fin (T+1) → ℝ) : ℝ :=
  η * (y 0)^2 + pairing P (fun i k =>
    (y i.succ - z*y i.castSucc)*(y k.succ - z*y k.castSucc) -
      δ^2 * (z*y i.castSucc) * (z*y k.castSucc)) - (∑ i, q i * y i)^2

def paddedFactor {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (j i : ℕ) : ℝ :=
  if hj : j < T then if hi : i < T then C ⟨i, hi⟩ ⟨j,hj⟩ else 0 else 0

def paddedReadout {T : ℕ} (q : Fin (T+1) → ℝ) (i : ℕ) : ℝ :=
  if hi : i < T then q (Fin.succ ⟨i,hi⟩) else 0

def scalarTape (v : ℝ) (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => v
  | j+1 => x j

private theorem cut_sum {T : ℕ} (j : Fin T) (f : ℕ → ℝ) (h : ∀ i < T, j.val < i → f i = 0) :
    ∑ i : Fin T, f i = ∑ i ∈ Finset.range (j.val+1), f i := by
  rw [Fin.sum_univ_eq_sum_range]
  symm
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro i hi hj
  exact h i (Finset.mem_range.mp hi) (by simp only [Finset.mem_range] at hj; omega)

private theorem column_sum {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ)
    (ht : ∀ i j, j < i → C i j = 0) (j : Fin T) (f : ℕ → ℝ) :
    ∑ i, C i j * f i.val = ∑ i ∈ Finset.range (j.val+1), paddedFactor C j i * f i := by
  calc
    _ = ∑ i : Fin T, paddedFactor C j i * f i := by
      simp [paddedFactor, j.isLt]
    _ = _ := cut_sum j (fun i => paddedFactor C j i * f i) (by
      intro i hi hji
      simp [paddedFactor, j.isLt, hi, ht ⟨i,hi⟩ j hji])

theorem source_column {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ)
    (ht : ∀ i j, j < i → C i j = 0) (j : Fin T) (v : ℝ) (x : ℕ → ℝ) :
    ∑ i : Fin T, C i j * scalarTape v x i.val = source (paddedFactor C) v x j := by
  rw [column_sum C ht, Finset.sum_range_succ']
  simp only [source, weightedPrefix, scalarTape, smul_eq_mul]
  exact add_comm _ _

theorem target_column {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ)
    (ht : ∀ i j, j < i → C i j = 0) (j : Fin T) (x : ℕ → ℝ) :
    ∑ i : Fin T, C i j * x i.val = target (paddedFactor C) x j := by
  rw [column_sum C ht, Finset.sum_range_succ]
  rfl

theorem readout_column {T : ℕ} (q : Fin (T+1) → ℝ) (hq : q 0 = 1) (v : ℝ) (x : ℕ → ℝ) :
    ∑ i : Fin (T+1), q i * scalarTape v x i.val = v + weightedPrefix (paddedReadout q) x T := by
  rw [Fin.sum_univ_succ, hq]
  simp only [scalarTape, one_mul, Fin.val_succ, weightedPrefix, smul_eq_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  simp [paddedReadout]

theorem bilinear_factor_sum {T : ℕ} (C : Matrix (Fin T) (Fin T) ℝ) (w u : Fin T → ℝ)
    (δ : ℝ) :
    pairing (fun i k => ∑ j, C i j * C k j)
      (fun i k => w i * w k - δ^2 * u i * u k) =
      ∑ j, ((∑ i, C i j * w i)^2 - δ^2 * (∑ i, C i j * u i)^2) := by
  unfold pairing
  rw [multiplier_pairing (fun j i => C i j)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  ring

/-- The full scalar dual inequality is the sum of column defects tested by
the causal algorithm. No constraints are placed on this virtual scalar tape. -/
theorem scalar_certificate_from_factor {T : ℕ} (z δ η : ℝ) (q : Fin (T+1) → ℝ)
    (C : Matrix (Fin T) (Fin T) ℝ) (ht : ∀ i j, j < i → C i j = 0) (hq : q 0 = 1)
    (hs : ∀ y, 0 ≤ dualSlack δ η q (fun i k => ∑ j, C i j*C k j) z y) :
    Certificate (z • LinearMap.id : Module.End ℝ ℝ) δ η (paddedFactor C) (paddedReadout q) T := by
  intro v x
  let f := scalarTape v x
  have h := hs (fun i => f i.val)
  unfold dualSlack at h
  rw [bilinear_factor_sum, readout_column q hq v x] at h
  have hz (j : Fin T) :
      (∑ i : Fin T, C i j * (z * f i.castSucc.val)) = z * source (paddedFactor C) v x j := by
    rw [← source_column C ht, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change C i j * (z * f i.val) = z * (C i j * f i.val)
    ring
  have hw (j : Fin T) :
      (∑ i : Fin T, C i j * (f i.succ.val - z * f i.castSucc.val)) =
        target (paddedFactor C) x j - z * source (paddedFactor C) v x j := by
    simp only [mul_sub, Finset.sum_sub_distrib, hz]
    rw [← target_column C ht]
    rfl
  change 0 ≤ η * v^2 + _ - _ at h
  simp_rw [hw, hz] at h
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [defect, Real.norm_eq_abs, sq_abs, LinearMap.smul_apply, LinearMap.id_apply,
    smul_eq_mul] using sub_nonneg.mp h

end

end FiniteHorizon.Dynamic
