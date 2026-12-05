import GreenTransfer

/-! Explicit Joukowski map for a segment. All geometry in this
noiseless benchmark is proved from the two endpoints. -/
noncomputable section
namespace ICML.GreenTransfer
open Metric Set Polynomial ComplexConjugate

def segmentMap (μ L : ℝ) (w : ℂ) : ℂ :=
  ((L+μ)/2:ℝ)*w + ((L-μ)/4:ℝ)*(w^2+1)

theorem segment_evaluation {μ L : ℝ} (hm : 0<μ) (hL : μ<L)
    (T : ℕ) (P : Polynomial ℂ) (hp : P.natDegree≤T)
    {M : ℝ} (hP : ∀ t∈Icc μ L, ‖P.eval (t:ℂ)‖≤M) :
    ‖P.eval 0‖≤(((Real.sqrt L-Real.sqrt μ)/(Real.sqrt L+Real.sqrt μ))^T)⁻¹*M := by
  let a := Real.sqrt μ
  let d := Real.sqrt L
  let r := (d-a)/(d+a)
  have ha : 0<a := Real.sqrt_pos.mpr hm
  have hd : a<d := Real.sqrt_lt_sqrt hm.le hL
  have hden : 0<d+a := by linarith
  have hr : 0<r := div_pos (sub_pos.mpr hd) hden
  have hr1 : r<1 := (div_lt_one hden).mpr (by linarith)
  have hμ : a^2=μ := Real.sq_sqrt hm.le
  have hl : d^2=L := Real.sq_sqrt (hm.le.trans hL.le)
  let D : Set ℂ := (fun x : ℝ => (x:ℂ)) '' Icc μ L
  have bd : ∀ w : ℂ, ‖w‖=1 → segmentMap μ L w/w∈D := by
    intro w hw
    have hn : w≠0 := by intro e; simp [e] at hw
    have hwr := Complex.abs_re_le_norm w
    rw [hw] at hwr
    have u := abs_le.mp hwr
    refine ⟨(L+μ)/2+(L-μ)/2*w.re, ⟨?_,?_⟩,?_⟩
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hL.le) (by linarith [u.1] : 0≤1+w.re)]
    · nlinarith only [mul_nonneg (sub_nonneg.mpr hL.le) (by linarith [u.2] : 0≤1-w.re)]
    · have hconj : w+w⁻¹ = (2:ℂ)*(w.re:ℂ) := by
        rw [Complex.inv_eq_conj hw, Complex.add_conj]; push_cast; ring
      have e : segmentMap μ L w/w =
          (((L+μ)/2:ℝ):ℂ) + (((L-μ)/4:ℝ):ℂ)*(w+w⁻¹) := by
        unfold segmentMap
        field_simp [hn]
      rw [e,hconj]
      push_cast
      ring
  have hz : segmentMap μ L (-(r:ℂ))=0 := by
    have realEq : ((L+μ)/2)*(-r)+((L-μ)/4)*((-r)^2+1)=0 := by
      rw [←hl,←hμ]
      dsimp [r]
      field_simp [hden.ne']; ring
    unfold segmentMap
    exact_mod_cast realEq
  have hnorm : ‖(-(r:ℂ))‖=r := by rw [norm_neg,Complex.norm_of_nonneg hr.le]
  have h := evaluation_at_zero (D:=D) (segmentMap μ L)
    (by apply Differentiable.diffContOnCl; unfold segmentMap; fun_prop)
    bd (-(r:ℂ)) (norm_pos_iff.mp (by rw [hnorm]; exact hr)) (by rw [hnorm]; exact hr1) hz T P hp
    (by rintro _ ⟨x,hx,rfl⟩; exact hP x hx)
  simpa only [hnorm] using h
end ICML.GreenTransfer
