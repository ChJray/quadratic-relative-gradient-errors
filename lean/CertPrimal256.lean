import CertPrimal
import CertMono256

/-! Instantiate the generic moment realization using the original nine-call
certificate in monomial coordinates at κ=256 and δ=1/2. -/
namespace ICML.Cert.K256
open FiniteHorizon.Dynamic ICML.Cert.Primal
open scoped BigOperators Matrix InnerProductSpace
noncomputable section
local notation "I₉" => Fin 9
local notation "I₁₀" => Fin 10
local notation "I₂₀" => Fin 20

private def D : ℝ := mono.hd
private theorem Dpos : 0<D := by unfold D; exact_mod_cast (show 0<mono.hd by decide +kernel)
private def H (a : Mat) : Matrix I₁₀ I₁₀ ℝ := D⁻¹ • asReal a

def primal256 : PrimalData I₁₀ I₉ where
  H₀ := H mono.h0
  H₁ := H mono.h1
  H₂ := H mono.h2
  e₀ := Pi.single 0 1
  S := keep 9
  M := shift 9
  b := LinearMap.proj 0

private theorem block256 :
    (Matrix.fromBlocks (H mono.h0) (H mono.h1) (H mono.h1) (H mono.h2)).PosSemidef := by
  let e : I₁₀ ⊕ I₁₀ ≃ I₂₀ := finSumFinEquiv
  have z := scale_psd ((raw_psd _ mSymBlock mBlock).submatrix e) (inv_nonneg.mpr Dpos.le)
  have a : ∀ i j : I₁₀,
      entry (block mono) i j = entry mono.h0 i j ∧
      entry (block mono) i (10+j.val) = entry mono.h1 i j ∧
      entry (block mono) (10+i.val) j = entry mono.h1 i j ∧
      entry (block mono) (10+i.val) (10+j.val) = entry mono.h2 i j := by decide +kernel
  convert z using 1
  ext i j
  rcases i with i|i <;> rcases j with j|j
  · change D⁻¹*(entry mono.h0 i j : ℝ) = D⁻¹*(entry (block mono) i j : ℝ)
    rw [(a i j).1]
  · change D⁻¹*(entry mono.h1 i j : ℝ) = D⁻¹*(entry (block mono) i (10+j.val) : ℝ)
    rw [(a i j).2.1]
  · change D⁻¹*(entry mono.h1 i j : ℝ) = D⁻¹*(entry (block mono) (10+i.val) j : ℝ)
    rw [(a i j).2.2.1]
  · change D⁻¹*(entry mono.h2 i j : ℝ) = D⁻¹*(entry (block mono) (10+i.val) (10+j.val) : ℝ)
    rw [(a i j).2.2.2]

private theorem loc256 :
    (((1:ℝ)+1/256) • H mono.h1 - H mono.h2 - ((1:ℝ)/256*1) • H mono.h0).PosSemidef := by
  have z := scale_psd (raw_psd _ mSymLocal mLocal) (show 0 ≤ D⁻¹/256 by have hh := Dpos; positivity)
  have a : ∀ i j : I₁₀, entry (localizer mono) i j =
      257*entry mono.h1 i j-256*entry mono.h2 i j-entry mono.h0 i j := by decide +kernel
  convert z using 1
  ext i j
  change (1+1/256)*(D⁻¹*(entry mono.h1 i j : ℝ))-D⁻¹*(entry mono.h2 i j : ℝ)-
      (1/256*1)*(D⁻¹*(entry mono.h0 i j : ℝ)) = (D⁻¹/256)*(entry (localizer mono) i j : ℝ)
  rw [a i j]; push_cast; ring

private theorem supply256 (x : I₉ → ℝ) :
    let u := keep 9 x
    let w := shift 9 x
    w ⬝ᵥ ((H mono.h0) *ᵥ w) - 2 * (w ⬝ᵥ ((H mono.h1) *ᵥ u)) +
      (1-(1/2:ℝ)^2)*(u ⬝ᵥ ((H mono.h2) *ᵥ u)) ≤ 0 := by
  let a : Matrix I₉ I₉ ℝ := fun i j => asReal mono.h0 (n:=10) i.succ j.succ
  let b : Matrix I₉ I₉ ℝ := fun i j => asReal mono.h1 (n:=10) i.succ j.castSucc
  let d : Matrix I₉ I₉ ℝ := fun i j => asReal mono.h2 (n:=10) i.castSucc j.castSucc
  have ids : ∀ i j : I₉, entry monoDefect i j =
      -4*entry mono.h0 (i.val+1) (j.val+1)+4*(entry mono.h1 (i.val+1) j+
      entry mono.h1 (j.val+1) i)-3*entry mono.h2 i j := by decide +kernel
  have ident : asReal (n:=9) monoDefect =
      fun i j => (-4:ℝ)*a i j+4*(b i j+b j i)+(-3)*d i j := by
    funext i j
    unfold a b d asReal
    rw [ids]; push_cast; simp only [Fin.val_succ, Fin.coe_castSucc]; ring
  have ps := mSupply x
  change 0 ≤ bil (asReal monoDefect) x x at ps
  rw [ident, bil_combine] at ps
  dsimp only
  simp only [bil_dot,H]
  rw [bil_scaled, bil_scaled, bil_scaled, bil_keep_keep, bil_shift_shift, bil_shift_keep]
  change D⁻¹*bil a x x-2*(D⁻¹*bil b x x)+(1-(1/2:ℝ)^2)*(D⁻¹*bil d x x) ≤ 0
  have h := mul_nonneg (inv_nonneg.mpr Dpos.le) ps
  linarith only [h]

theorem feasible_nine : primal256.Feasible (1/256) 1 (1/2) 1 := by
  refine ⟨?_, block256, loc256, ?_, ?_, supply256⟩
  · intro i j
    change D⁻¹*(entry mono.h1 i j : ℝ) = D⁻¹*(entry mono.h1 j i : ℝ)
    rw [(mSym i j).2.1]
  · change Pi.single (0:I₁₀) 1 ⬝ᵥ ((H mono.h0) *ᵥ Pi.single 0 1) = 1
    rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]
    have h : entry mono.h0 0 0 = mono.hd := by
      simpa [kr] using mFace 0
    change D⁻¹*(entry mono.h0 0 0 : ℝ)=1
    rw [h]; exact inv_mul_cancel₀ Dpos.ne'
  · intro x
    have h := face_readout _ (mono.hd : Int) (fun i j => (mSym i j).1) mFace mTail x
    change 1*(x 0)^2 ≤ x ⬝ᵥ ((H mono.h0) *ᵥ x)
    rw [one_mul,bil_dot,H,bil_scaled]
    change D*(x 0)^2 ≤ bil (asReal mono.h0) x x at h
    rw [← div_eq_inv_mul, le_div_iff₀ Dpos]; linarith only [h]

end
end ICML.Cert.K256
