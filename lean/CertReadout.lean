import CertBernstein

namespace ICML.Cert

theorem entry_scaled (a : Mat) (k : Int) (i j : Nat) :
    entry (a.map (·.map (k * ·))) i j = k * entry a i j := by
  unfold entry
  rw [Array.getElem?_map]
  cases h : a[i]? with
  | none => simp
  | some row =>
    simp only [Option.map_some, Option.getD_some, Array.getElem?_map]
    cases h' : row[j]? <;> simp

theorem qform_scaled (a : Mat) (k : Int) (v : Fin n → ℝ) :
    qform (asReal (a.map (·.map (k * ·)))) v = (k : ℝ) * qform (asReal a) v := by
  simp only [qform, asReal, entry_scaled, Int.cast_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem scaled_evaluate (c : Mat × Mat × Mat) (k : Int) (z : ℝ) (v : Fin n → ℝ) :
    evaluate (c.1.map (·.map (k * ·)), c.2.1.map (·.map (k * ·)),
      c.2.2.map (·.map (k * ·))) z v = (k : ℝ) * evaluate c z v := by
  simp only [evaluate, qform_scaled]
  ring

/-- The exact zero first off-diagonal column removes every cross term with the anchor. -/
theorem face_readout {n : Nat} (a : Mat) (d : Int)
    (symm : ∀ i j : Fin (n+1), entry a i j = entry a j i)
    (unit : ∀ i : Fin (n+1), entry a i 0 = d * kr i 0)
    (tail : Nonneg n (build n n fun i j => entry a (i+1) (j+1))) (v : Fin (n+1) → ℝ) :
    (d : ℝ) * v 0 ^ 2 ≤ qform (asReal a) v := by
  have diagonal : asReal a (0 : Fin (n+1)) 0 = (d : ℝ) := by
    specialize unit 0
    simpa [asReal, kr] using congrArg (fun k : Int => (k : ℝ)) unit
  have zeros (i : Fin n) : asReal a i.succ (0 : Fin (n+1)) = 0 := by
    specialize unit i.succ
    simpa [asReal, kr, Fin.val_succ] using congrArg (fun k : Int => (k : ℝ)) unit
  have zeros' (i : Fin n) : asReal a (0 : Fin (n+1)) i.succ = 0 := by
    rw [asReal, symm, ← asReal]
    exact zeros i
  have h := tail (fun i => v i.succ)
  simp only [qform, asReal, entry_build_fin] at h
  unfold qform
  rw [Fin.sum_univ_succ]
  simp_rw [Fin.sum_univ_succ (fun j => asReal a _ j * v _ * v j)]
  simp only [diagonal, zeros, zeros', zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  change (d:ℝ) * v 0 ^ 2 ≤ d * v 0 * v 0 +
    ∑ i : Fin n, ∑ j : Fin n, (entry a (i.val+1) (j.val+1) : ℝ) * v i.succ * v j.succ
  nlinarith only [h]

end ICML.Cert
