import FaberVerifiedPeakLimit
import FaberBoundaryCoefficient

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Filter Topology Complex Function
open scoped ComplexConjugate

private theorem kernel_den {K : Set ℂ} {a c : ℂ} (A : DiskChart K a)
    (hc : c∈K) {w : ℂ} (hw : w∈ball (0:ℂ) 1) : 1-(c-a)*A.g w≠0 := by
  by_cases wn : w=0
  · simp [wn,A.g_zero]
  have gn := A.g_ne hw wn
  intro eq
  have x : c-a = (A.g w)⁻¹ := by
    rw [←one_div]; exact (eq_div_iff gn).mpr (sub_eq_zero.mp eq).symm
  have y : A.physical w=c := by unfold DiskChart.physical; rw [←x]; ring
  exact A.physical_out hw wn (y ▸ hc)

/-- A boundary limit with a linear radial-defect bound has half the positive
Herglotz mass in the direction of approach. This yields the sharp one for
the Faber correction along arbitrary approach angles and sequences. -/
theorem DiskChart.boundary_limit_bound {K : Set ℂ} {a : ℂ} (A : DiskChart K a) (hK : IsCompact K)
    (hk : Convex ℝ K) (ha : a∈K) (n : ℕ) {v c : ℕ→ℂ} {η l : ℂ} (hη : ‖η‖=1) (hl : l∈K)
    (hv : ∀ j, v j∈ball (0:ℂ) 1) (hp : ∀ j, 0<‖v j‖) (vc : Tendsto v atTop (𝓝 η))
    (cin : ∀ j, c j∈K) (cc : Tendsto c atTop (𝓝 l))
    {C : ℝ} (Cp : 0<C) (small : ∀ j, ‖A.physical (v j)-c j‖≤C*(1-‖v j‖)) :
    ‖(A.faberPolynomial n).eval l-(conj η)^n‖≤1 := by
  let t := fun j => ‖v j‖
  let u := fun j => v j/(t j:ℂ)
  have tc : Tendsto t atTop (𝓝 1) := hη ▸ vc.norm
  have un (j : ℕ) : ‖u j‖=1 := by
    rw [show ‖u j‖=‖v j‖/‖(t j:ℂ)‖ from norm_div ..,Complex.norm_of_nonneg (hp j).le,div_self (hp j).ne']
  have uc : Tendsto u atTop (𝓝 η) := by
    simpa only [ofReal_one,div_one] using vc.div (Complex.continuous_ofReal.continuousAt.tendsto.comp tc)
      (by norm_num : ((1:ℝ):ℂ)≠0)
  have tv (j : ℕ) : (t j:ℂ)*u j=v j := by
    have nn : (t j:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (hp j).ne'
    dsimp only [u]; rw [mul_div_assoc',mul_comm (t j:ℂ),mul_div_cancel_right₀ _ nn]
  have ht (j : ℕ) : 0<t j ∧ t j<1 := ⟨hp j,mem_ball_zero_iff.mp (hv j)⟩
  let b := fun j : ℕ => 1-1/((j:ℝ)+2)
  have bp (j : ℕ) : 0<b j := by
    dsimp [b]; apply sub_pos.mpr; apply (div_lt_one (by positivity)).mpr; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have bl (j : ℕ) : b j<1 := by
    dsimp [b]
    have h : 0<1/((j:ℝ)+2) := by positivity
    linarith
  have bc : Tendsto b atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two,sub_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub h
  have q (k : ℕ) : ∃ j, k≤j ∧ ∃ s∈Ioo (b k) (t j), b k*b k≤(1-s)*(A.kernel (c j) ((s:ℂ)*u j)).re := by
    have ep := A.eventual_peak hK ha hη hl ht un tc uc cin cc Cp (fun j => by rw [tv]; exact small j)
      (b k) (bp k) (bl k)
    obtain ⟨j,hj,hq⟩ := ((eventually_ge_atTop k).and ep).exists
    exact ⟨j,hj,hq⟩
  choose J jge s sr peak using q
  have jc : Tendsto J atTop atTop := tendsto_atTop_mono jge tendsto_id
  have spos (j : ℕ) : 0<s j := (bp j).trans (sr j).1
  have s1 (j : ℕ) : s j<1 := (sr j).2.trans (ht (J j)).2
  have sc : Tendsto s atTop (𝓝 1) := tendsto_of_tendsto_of_tendsto_of_le_of_le bc tendsto_const_nhds
    (fun j => (sr j).1.le) (fun j => (s1 j).le)
  let w := fun j => (s j:ℂ)*u (J j)
  have nw (j : ℕ) : ‖w j‖=s j := by
    rw [show ‖w j‖=‖(s j:ℂ)‖*‖u (J j)‖ from norm_mul ..,Complex.norm_of_nonneg (spos j).le,un,mul_one]
  have wi (j : ℕ) : w j∈ball (0:ℂ) 1 := mem_ball_zero_iff.mpr ((nw j).symm ▸ s1 j)
  have wc : Tendsto w atTop (𝓝 η) := by
    simpa only [Complex.ofReal_one,one_mul] using
      (Complex.continuous_ofReal.continuousAt.tendsto.comp sc).mul (uc.comp jc)
  let G := fun j => (A.recenter hK ha (cin (J j))).logDerivative
  let Q := (A.recenter hK ha hl).logDerivative
  have lim (z : ℂ) (hz : z∈ball (0:ℂ) 1) : Tendsto (fun j => G j z) atTop (𝓝 (Q z)) := by
    have h : Tendsto (fun j => A.kernel (c (J j)) z) atTop (𝓝 (A.kernel l z)) :=
      tendsto_const_nhds.div (tendsto_const_nhds.sub (((cc.comp jc).sub tendsto_const_nhds).mul tendsto_const_nhds))
        (kernel_den A hl hz)
    rw [A.kernel_eq_recenter hK ha hl hz] at h
    exact h.congr (fun j => A.kernel_eq_recenter hK ha (cin (J j)) hz)
  have hm : ∀ᶠ j : ℕ in atTop, b j*b j≤(1-‖w j‖)*(G j (w j)).re := by
    apply Eventually.of_forall
    intro j
    rw [nw]
    simpa only [G,w,A.kernel_eq_recenter hK ha (cin (J j)) (wi j)] using peak j
  have atom := harnack_boundary_atom hη wi wc (fun j => (A.recenter hK ha (cin (J j))).logDerivative_diff)
    (fun j _ hz => (A.recenter hK ha (cin (J j))).logDerivative_pos hK hk (cin (J j)) hz) lim
    (by simpa using bc.mul bc : Tendsto (fun j => b j*b j) atTop (𝓝 1)) hm
  have coeff := coefficient_boundary_atom (A.recenter hK ha hl).logDerivative_diff
    (A.recenter hK ha hl).logDerivative_zero hη atom n
  rw [A.faberPolynomial_eval]
  have eq : A.kernel l =ᶠ[𝓝 0] Q :=
    Filter.Eventually.mono (ball_mem_nhds (0:ℂ) zero_lt_one) fun z hz => A.kernel_eq_recenter hK ha hl hz
  have ccq : scalarCoeff (A.kernel l) n=scalarCoeff Q n := by
    obtain ⟨p,pf⟩ := A.kernel_analytic l
    rw [scalarCoeff_eq pf,scalarCoeff_eq (pf.congr eq)]
  rwa [ccq]

end QuadraticRate.ExteriorChart
