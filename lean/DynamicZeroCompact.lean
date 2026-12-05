import DynamicSeeded

open scoped BigOperators InnerProductSpace Matrix Topology
open Set Filter
namespace FiniteHorizon.Dynamic
noncomputable section

abbrev MomentMatrix (T : ℕ) := Matrix (Fin (T+1)) (Fin (T+1)) ℝ
abbrev MomentTriple (T : ℕ) := MomentMatrix T × MomentMatrix T × MomentMatrix T

/-- All three moments of a feasible SDP lie in a common compact coordinate
box as the error radius decreases to zero. -/
theorem feasible_uniform_box (T : ℕ) (μ L : ℝ) (hm : 0≤μ) (hl : μ<L) :
    ∃ B : ℝ, ∀ (δ h : ℝ) (G K H : MomentMatrix T), 0≤δ → δ≤1 →
      (standardPrimal G K H).Feasible μ L δ h →
      ∀ i j, |G i j| ≤ B ∧ |K i j| ≤ B ∧ |H i j| ≤ B := by
  let C := ∑ i : Fin (T+1), ((2*L)^i.val)^2
  have hL := hm.trans hl.le
  have hC : 0≤C := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  let R := (1+L)*(C+1)
  have hR : 0≤R := mul_nonneg (by linarith) (by linarith)
  refine ⟨R*R,?_⟩
  intro δ h G K H hd hu hf
  have htr := feasible_monomial_trace_bound _ μ L δ h hm hl hd hf rfl (standard_columns (T:=T))
  have htr' : G.trace ≤ C := by
    apply htr.trans
    apply Finset.sum_le_sum
    intro i _
    gcongr
    linarith
  obtain ⟨Y,A,hs,hb,hg⟩ := three_moment_realization G K H μ L hl hf.1 hf.2.1 hf.2.2.1
  let y := fun i : Fin (T+1) => Y (Pi.single i 1)
  have hGram (i j : Fin (T+1)) :
      ⟪y i,y j⟫_ℝ=G i j ∧ ⟪y i,A (y j)⟫_ℝ=K i j ∧ ⟪A (y i),A (y j)⟫_ℝ=H i j := by
    simpa [y] using hg (Pi.single i 1) (Pi.single j 1)
  have hgdiag (i : Fin (T+1)) : G i i=‖y i‖^2 := by rw [←(hGram i i).1,real_inner_self_eq_norm_sq]
  have hnorm (i : Fin (T+1)) : ‖y i‖ ≤ C+1 := by
    have hsum : G i i ≤ G.trace := Finset.single_le_sum
      (fun j _ => (hgdiag j) ▸ sq_nonneg _) (Finset.mem_univ i)
    rw [hgdiag] at hsum
    nlinarith [sq_nonneg (‖y i‖-1)]
  have hy (i : Fin (T+1)) : ‖y i‖≤R := by
    dsimp only [R]
    nlinarith [hnorm i,mul_nonneg hL (show 0≤C+1 by linarith)]
  have ha (i : Fin (T+1)) : ‖A (y i)‖≤R := by
    have hh := hessian_norm_bound A μ L hm hL hs hb (y i)
    dsimp only [R]
    nlinarith [mul_le_mul_of_nonneg_left (hnorm i) hL]
  intro i j
  have bounded (u v : HardSpace T) (hu : ‖u‖≤R) (hv : ‖v‖≤R) :
      |⟪u,v⟫_ℝ| ≤ R*R := (abs_real_inner_le_norm u v).trans (mul_le_mul hu hv (norm_nonneg _) hR)
  rw [←(hGram i j).1,←(hGram i j).2.1,←(hGram i j).2.2]
  exact ⟨bounded _ _ (hy i) (hy j), bounded _ _ (hy i) (ha j),bounded _ _ (ha i) (ha j)⟩

theorem feasible_moments_cluster {T : ℕ} {μ L : ℝ} (hm : 0≤μ) (hl : μ<L)
    (d h : ℕ → ℝ) (G K H : ℕ → MomentMatrix T) (hd : ∀ n, 0≤d n) (hu : ∀ n, d n≤1)
    (hf : ∀ n, (standardPrimal (G n) (K n) (H n)).Feasible μ L (d n) (h n)) :
    ∃ (x : MomentTriple T) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n => (G (φ n),K (φ n),H (φ n))) atTop (𝓝 x) := by
  obtain ⟨B,hB⟩ := feasible_uniform_box T μ L hm hl
  let X : ℕ → MomentTriple T := fun n => (G n,K n,H n)
  let box : Set (MomentMatrix T) := (Icc (-B) B).matrix
  have hb : IsCompact box := isCompact_Icc.matrix
  have hin (n : ℕ) : X n ∈ box ×ˢ (box ×ˢ box) := by
    have hn := hB (d n) (h n) (G n) (K n) (H n) (hd n) (hu n) (hf n)
    exact ⟨fun i j => abs_le.mp (hn i j).1,fun i j => abs_le.mp (hn i j).2.1,
      fun i j => abs_le.mp (hn i j).2.2⟩
  letI : FirstCountableTopology (MomentMatrix T) := inferInstanceAs
    (FirstCountableTopology (Fin (T+1) → Fin (T+1) → ℝ))
  obtain ⟨x,_,φ,hφ,hconv⟩ := (hb.prod (hb.prod hb)).tendsto_subseq hin
  exact ⟨x,φ,hφ,hconv⟩

end
end FiniteHorizon.Dynamic
