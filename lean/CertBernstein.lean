import CertArithmetic

namespace ICML.Cert

@[simp] theorem entry_build_fin (f : Nat → Nat → Int) (i : Fin n) (j : Fin m) :
    entry (build n m f) i j = f i j := by
  simp [entry, build, i.isLt, j.isLt]

/-- The matrix polynomial in a physical, real-valued spectral parameter. -/
noncomputable def evaluate {n : Nat} (c : Mat × Mat × Mat) (z : ℝ) (v : Fin n → ℝ) : ℝ :=
  qform (asReal c.1) v + z * qform (asReal c.2.1) v + z^2 * qform (asReal c.2.2) v

private theorem polar_eval (n : Nat) (c : Mat × Mat × Mat) (s a b : Int) (v : Fin n → ℝ) :
    qform (asReal (polar n c s a b)) v =
      2*(s:ℝ)^2 * qform (asReal c.1) v +
      s*((a:ℝ)+b) * qform (asReal c.2.1) v +
      2*a*b * qform (asReal c.2.2) v := by
  simp only [qform, polar, asReal, entry_build_fin, Int.cast_add, Int.cast_mul,
    Int.cast_pow, Int.cast_ofNat, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

def Covers (n : Nat) (c : Mat × Mat × Mat) (s a b : Int) : Prop :=
  ∀ z : ℝ, (a : ℝ) ≤ s*z → s*z ≤ (b : ℝ) → ∀ v : Fin n → ℝ, 0 ≤ evaluate c z v

theorem coverPanel (n : Nat) (c : Mat × Mat × Mat) (s a b : Int) (hs : 0 < s) (hab : a < b)
    (h₀ : Nonneg n (polar n c s a a)) (h₁ : Nonneg n (polar n c s a b))
    (h₂ : Nonneg n (polar n c s b b)) : Covers n c s a b := by
  intro z ha hb v
  have h := add_nonneg (add_nonneg
    (mul_nonneg (sq_nonneg ((b:ℝ)-s*z)) (h₀ v))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sub_nonneg.mpr hb))
      (sub_nonneg.mpr ha)) (h₁ v)))
    (mul_nonneg (sq_nonneg ((s:ℝ)*z-a)) (h₂ v))
  simp only [polar_eval] at h
  have ge : 0 ≤ (2*(s:ℝ)^2*((b:ℝ)-a)^2)*evaluate c z v := by
    convert h using 1
    unfold evaluate
    ring
  have hbr : (0:ℝ) < (b:ℝ)-a := sub_pos.mpr (by exact_mod_cast hab)
  have hsr : (0:ℝ) < s := by exact_mod_cast hs
  exact nonneg_of_mul_nonneg_right ge (by positivity)

theorem coverJoin {c : Mat × Mat × Mat} {n : Nat} {s a b d : Int}
    (h : Covers n c s a b) (k : Covers n c s b d) : Covers n c s a d := by
  intro z ha hd v
  rcases le_total ((s:ℝ)*z) (b:ℝ) with hb | hb
  · exact h z ha hb v
  · exact k z hb hd v

end ICML.Cert
