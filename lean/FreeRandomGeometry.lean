import DynamicIsotropy
import DynamicReplica
import Mathlib.MeasureTheory.Integral.Prod

/-! Quantitative geometry and de-randomization of a coupled transcript. The
row law can be singular. There is no boundedness assumption on the algorithm's
loss in the nonnegative Fubini step. -/
open scoped BigOperators InnerProductSpace ENNReal
open MeasureTheory Set
namespace FiniteHorizon.Dynamic
noncomputable section

variable {s M J : ℕ}
abbrev Multiplicity (M : ℕ) := EuclideanSpace ℝ (Fin M)
def rowLeak (i : Fin M) (w : ColumnSample M J) : ℝ :=
  ‖(rowSpace w).starProjection ((EuclideanSpace.basisFun (Fin M) ℝ) i)‖^2

theorem rowLeak_bounds (i : Fin M) (w : ColumnSample M J) : rowLeak i w ∈ Icc (0:ℝ) 1 := by
  have h := (rowSpace w).norm_starProjection_apply_le ((EuclideanSpace.basisFun (Fin M) ℝ) i)
  rw [(EuclideanSpace.basisFun (Fin M) ℝ).orthonormal.norm_eq_one] at h
  exact ⟨sq_nonneg _,(pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (one_pow 2)⟩

theorem rowLeak_compl (i : Fin M) (w : ColumnSample M J) :
    ‖(rowSpace w)ᗮ.starProjection ((EuclideanSpace.basisFun (Fin M) ℝ) i)‖^2=1-rowLeak i w := by
  have h := (rowSpace w).norm_sq_eq_add_norm_sq_starProjection ((EuclideanSpace.basisFun (Fin M) ℝ) i)
  rw [(EuclideanSpace.basisFun (Fin M) ℝ).orthonormal.norm_eq_one,one_pow] at h
  unfold rowLeak
  linarith

theorem measurable_rowLeak (i : Fin M) : Measurable (rowLeak (J:=J) i) := by
  have hc (j : Fin J) : Continuous (fun w : ColumnSample M J => rowsOf w j) :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => (continuous_apply j).comp (continuous_apply k))
  have h := (row_distance_usc rowsOf hc ((EuclideanSpace.basisFun (Fin M) ℝ) i)).measurable.pow_const 2
  have e (w : ColumnSample M J) : rowLeak i w =
      1-‖(rowSpace w)ᗮ.starProjection ((EuclideanSpace.basisFun (Fin M) ℝ) i)‖^2 := by
    rw [rowLeak_compl]; ring
  rw [show rowLeak (J:=J) i = _ from funext e]
  exact measurable_const.sub h

theorem integrable_rowLeak {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (W : Ω → ColumnSample M J) (hw : Measurable W) (i : Fin M) :
    Integrable (fun a => rowLeak i (W a)) ρ := by
  apply Integrable.mono' (integrable_const (1:ℝ))
    ((measurable_rowLeak i).comp hw).aestronglyMeasurable
  filter_upwards with a
  change ‖rowLeak i (W a)‖ ≤ 1
  rw [Real.norm_eq_abs,abs_of_nonneg (rowLeak_bounds i (W a)).1]
  exact (rowLeak_bounds i (W a)).2

/-- A realized output in the enlarged revealed space obeys the exact
pointwise bound in the same loss as the fixed-instance game. -/
theorem replica_loss_floor (K : Submodule ℝ (EuclideanSpace ℝ (Fin s)))
    (v : EuclideanSpace ℝ (Fin s)) (i : Fin M) (w : ColumnSample M J)
    {x : Replica s (Multiplicity M)}
    (hx : x∈revealedSpace K ((EuclideanSpace.basisFun (Fin M) ℝ) i) (rowSpace w)) :
    ‖Kᗮ.starProjection v‖^2*(1-rowLeak i w) ≤
      ‖signal v ((EuclideanSpace.basisFun (Fin M) ℝ) i)+x‖^2 := by
  let e := (EuclideanSpace.basisFun (Fin M) ℝ) i
  let D := revealedSpace K e (rowSpace w)
  have h := Dᗮ.norm_starProjection_apply_le (signal v e+x)
  rw [map_add,Submodule.starProjection_orthogonal_apply_eq_zero hx,add_zero] at h
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [show D = revealedSpace K e (rowSpace w) from rfl,replica_distance_sq] at h2
  exact (rowLeak_compl i w) ▸ h2

/-- Mean-square risk under a raw row law with the required leakage bound. -/
theorem replica_coupled_mean {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (W : Ω → ColumnSample M J) (hw : Measurable W)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin s))) (v : EuclideanSpace ℝ (Fin s))
    (i : Fin M) (hleak : (∫ a,rowLeak i (W a) ∂ρ) ≤ (J:ℝ)/M) (L : Ω → ℝ) (hint : Integrable L ρ)
    (hex : ∀ᵐ a ∂ρ, ∃ x ∈ revealedSpace K ((EuclideanSpace.basisFun (Fin M) ℝ) i) (rowSpace (W a)),
      ‖signal v ((EuclideanSpace.basisFun (Fin M) ℝ) i)+x‖^2 ≤ L a) :
    (1-(J:ℝ)/M)*‖Kᗮ.starProjection v‖^2 ≤ ∫ a,L a ∂ρ := by
  let h := ‖Kᗮ.starProjection v‖^2
  have H := integrable_rowLeak ρ W hw i
  have t := integral_mono_ae (((integrable_const (1:ℝ)).sub H).const_mul h) hint (by
    filter_upwards [hex] with a ha
    obtain ⟨x,hx,loss⟩ := ha
    exact (replica_loss_floor K v i (W a) hx).trans loss)
  simp only [Pi.sub_apply,integral_const_mul,integral_sub (integrable_const _) H,
    integral_const,measureReal_univ_eq_one,one_smul] at t
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hleak 1) (sq_nonneg _)).trans t

/-- If the algorithm attains squared loss below (1-c)d², the raw rows
capture at least c of the target multiplicity coordinate. -/
theorem replica_coupled_success {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω)
    [IsProbabilityMeasure ρ] (W : Ω → ColumnSample M J) (hw : Measurable W)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin s))) (v : EuclideanSpace ℝ (Fin s))
    (i : Fin M) (hleak : (∫ a,rowLeak i (W a) ∂ρ) ≤ (J:ℝ)/M) (L : Ω → ℝ) {c : ℝ} (hc : 0<c)
    (hex : ∀ᵐ a ∂ρ, ∃ x ∈ revealedSpace K ((EuclideanSpace.basisFun (Fin M) ℝ) i) (rowSpace (W a)),
      ‖signal v ((EuclideanSpace.basisFun (Fin M) ℝ) i)+x‖^2 ≤ L a) :
    ρ.real {a | L a < (1-c)*‖Kᗮ.starProjection v‖^2} ≤ ((J:ℝ)/M)/c := by
  have mark := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun a => (rowLeak_bounds i (W a)).1)
    (integrable_rowLeak ρ W hw i) c
  apply (ENNReal.toReal_mono (measure_ne_top ρ {a | c≤rowLeak i (W a)}) (measure_mono_ae ?_)).trans
      ((le_div_iff₀ hc).mpr (by rw [mul_comm]; exact mark.trans hleak))
  filter_upwards [hex] with a ex
  intro ha
  obtain ⟨x,hx,loss⟩ := ex
  have h := (replica_loss_floor K v i (W a) hx).trans_lt (loss.trans_lt ha)
  change c ≤ rowLeak i (W a)
  by_contra! h'
  have bound := mul_le_mul_of_nonneg_right (sub_le_sub_left h'.le (1:ℝ)) (sq_nonneg ‖Kᗮ.starProjection v‖)
  nlinarith only [h,bound]

end
end FiniteHorizon.Dynamic
