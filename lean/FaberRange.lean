import FaberCandidate

namespace QuadraticRate
open Polynomial
open scoped InnerProductSpace
noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The complex numerical range on x+iy, with the inner product linear on the right. -/
def pairValue (C : Module.End ℝ V) (x y : V) : ℂ :=
  ⟨⟪x,C x⟫_ℝ+⟪y,C y⟫_ℝ, ⟪x,C y⟫_ℝ-⟪y,C x⟫_ℝ⟩

/-- Complex Cauchy-Schwarz in the two-real-vector coordinates of the complexification. -/
private theorem pair_cauchy (v w e f : V) :
    (⟪v,e⟫_ℝ+⟪w,f⟫_ℝ)^2+(⟪v,f⟫_ℝ-⟪w,e⟫_ℝ)^2 ≤
      (‖v‖^2+‖w‖^2)*(‖e‖^2+‖f‖^2) := by
  let m := ⟪v,e⟫_ℝ+⟪w,f⟫_ℝ
  let n := ⟪v,f⟫_ℝ-⟪w,e⟫_ℝ
  let u := m • v - n • w
  let z := m • w + n • v
  have hx : m^2+n^2 = ⟪u,e⟫_ℝ+⟪z,f⟫_ℝ := by
    simp only [u,z,inner_sub_left,inner_add_left,real_inner_smul_left]
    dsimp [m,n]; ring
  have hz : ‖u‖^2+‖z‖^2=(m^2+n^2)*(‖v‖^2+‖w‖^2) := by
    simp only [u,z,← real_inner_self_eq_norm_sq,inner_sub_left,inner_sub_right,
      inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
    ring
  have a := hx.le.trans (add_le_add (real_inner_le_norm u e) (real_inner_le_norm z f))
  have b := pow_le_pow_left₀ (add_nonneg (sq_nonneg m) (sq_nonneg n)) a 2
  have c : (‖u‖*‖e‖+‖z‖*‖f‖)^2 ≤ (‖u‖^2+‖z‖^2)*(‖e‖^2+‖f‖^2) := by
    nlinarith only [sq_nonneg (‖u‖*‖f‖-‖z‖*‖e‖)]
  rw [hz] at c
  change m^2+n^2≤_
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg m) (sq_nonneg n)) with zero|pos
  · rw [← zero]; positivity
  · apply le_of_mul_le_mul_left (a := m^2+n^2) _ pos
    simpa only [sq, mul_assoc] using b.trans c

/-- A bound for real E extends to its complexification with the same constant.
Every energy-coordinate numerical-range value is in the manuscript's two-disk convex hull. -/
theorem real_energy_range (A E : Module.End ℝ V) (J : V ≃ₗ[ℝ] V) (C : Module.End ℝ V)
    {μ L δ : ℝ} (hm : 0<μ) (hL : μ<L) (hd : 0≤δ)
    (curv : ∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ L*‖x‖^2)
    (err : ∀ x, ‖E x‖ ≤ δ*‖x‖) (sym : J.toLinearMap.IsSymmetric)
    (sqJ : ∀ x, J (J x)=A x) (sim : ∀ x, C (J x)=J (A x + E (A x)))
    (x y : V) (unit : ‖x‖^2+‖y‖^2=1) : pairValue C x y ∈ diskHull μ L δ := by
  let v := J x
  let w := J y
  let t := ‖v‖^2+‖w‖^2
  have es (q : V) : ‖J q‖^2=⟪q,A q⟫_ℝ := by
    rw [←real_inner_self_eq_norm_sq]
    exact (sym q (J q)).trans (congrArg (fun u => ⟪q,u⟫_ℝ) (sqJ q))
  have tr : t ∈ Set.Icc μ L := by
    dsimp [t,v,w]; rw [es,es]
    constructor
    · have eq : μ = μ*‖x‖^2+μ*‖y‖^2 := by rw [← mul_add,unit,mul_one]
      rw [eq]; exact add_le_add (curv _).1 (curv _).1
    · have eq : L*‖x‖^2+L*‖y‖^2=L := by rw [← mul_add,unit,mul_one]
      exact (add_le_add (curv _).2 (curv _).2).trans eq.le
  apply single_disk_subset μ L δ t hm hL tr
  have cdef (q : V) : C q=J (J q+E (J q)) := by
    have h := sim (J.symm q)
    rw [←sqJ, J.apply_symm_apply] at h
    exact h
  have innerC (p q : V) : ⟪p,C q⟫_ℝ = ⟪J p,J q⟫_ℝ+⟪J p,E (J q)⟫_ℝ := by
    rw [cdef,←inner_add_right]; exact (sym p _).symm
  let z : ℂ := ⟨⟪v,E v⟫_ℝ+⟪w,E w⟫_ℝ, ⟪v,E w⟫_ℝ-⟪w,E v⟫_ℝ⟩
  have zeq : pairValue C x y - (t:ℂ)=z := by
    apply Complex.ext
    · simp only [pairValue, Complex.sub_re,Complex.ofReal_re,innerC,real_inner_self_eq_norm_sq]
      dsimp [t,z,v,w]; ring
    · simp only [pairValue,Complex.sub_im,Complex.ofReal_im,sub_zero,innerC]
      dsimp [z,v,w]; rw [real_inner_comm (J y) (J x)]; ring
  change ‖pairValue C x y - (t:ℂ)‖ ≤ δ*t
  rw [zeq]
  have et : ‖E v‖^2+‖E w‖^2 ≤ δ^2*t := by
    have ev := pow_le_pow_left₀ (norm_nonneg _) (err v) 2
    have ew := pow_le_pow_left₀ (norm_nonneg _) (err w) 2
    dsimp [t]; nlinarith only [ev,ew]
  have pos : 0≤t := by dsimp only [t]; positivity
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hd pos)).mp
  rw [Complex.sq_norm]
  change z.re*z.re+z.im*z.im ≤ _
  have cs := pair_cauchy v w (E v) (E w)
  change _ ≤ t*(‖E v‖^2+‖E w‖^2) at cs
  have h := cs.trans (mul_le_mul_of_nonneg_left et pos)
  dsimp only [z]; nlinarith only [h]

/-- The classical factor-two convex-domain Faber operator bound, stated on the
complexification of any finite real operator. It makes no reference to Hessians or errors. -/
def ConvexFaberBound (K : Set ℂ) (F : ℝ[X]) : Prop :=
  ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (C : Module.End ℝ V), (∀ x y, ‖x‖^2+‖y‖^2=1 → pairValue C x y ∈ K) →
    ∀ x, ‖(aeval C F) x‖ ≤ 2*‖x‖

theorem energyFaber_of_convex {μ L δ : ℝ} {F : ℝ[X]} (hm : 0<μ) (hL : μ<L)
    (hd : 0≤δ) (H : ConvexFaberBound (diskHull μ L δ) F) : EnergyFaber F μ L δ := by
  intro V _ _ _ A E J C _ curv err sym sqJ sim
  exact H V C (real_energy_range A E J C hm hL hd curv err sym sqJ sim)

end
end QuadraticRate
