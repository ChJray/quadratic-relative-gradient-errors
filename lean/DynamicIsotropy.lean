import DynamicHaar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open scoped BigOperators InnerProductSpace
open MeasureTheory Set
namespace FiniteHorizon.Dynamic
noncomputable section
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {J M : ℕ}

/-- Loss of a fixed vector after fitting continuous row features is upper
semicontinuous, including where their span loses dimension. -/
theorem row_distance_usc {X : Type*} [TopologicalSpace X] (rows : X → Fin J → V)
    (hc : ∀ j, Continuous (fun x => rows x j)) (v : V) :
    UpperSemicontinuous (fun x => ‖(Submodule.span ℝ (Set.range (rows x)))ᗮ.starProjection v‖) := by
  apply upperSemicontinuous_iff_isOpen_preimage.mpr
  intro a
  let D := fun x => Submodule.span ℝ (Set.range (rows x))
  let g := fun (c : Fin J → ℝ) x => ‖v-∑ j, c j • rows x j‖
  have heq : (fun x => ‖(D x)ᗮ.starProjection v‖) ⁻¹' Iio a = ⋃ c, (g c) ⁻¹' Iio a := by
    ext x
    simp only [mem_preimage,mem_Iio,mem_iUnion]
    constructor
    · intro h
      obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
        (show (D x).starProjection v ∈ Submodule.span ℝ (Set.range (rows x)) from ((D x).orthogonalProjection v).prop)
      refine ⟨c,?_⟩
      dsimp only [g]
      rw [hc,← Submodule.starProjection_orthogonal_val]
      exact h
    · rintro ⟨c,h⟩
      have hw : ∑ j, c j • rows x j ∈ D x :=
        (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c,rfl⟩
      have hl := (D x)ᗮ.norm_starProjection_apply_le (v-∑ j, c j • rows x j)
      rw [map_sub,Submodule.starProjection_orthogonal_apply_eq_zero hw,sub_zero] at hl
      exact hl.trans_lt h
  rw [show (fun x => ‖(Submodule.span ℝ (Set.range (rows x)))ᗮ.starProjection v‖) ⁻¹' Iio a
      = _ from heq]
  apply isOpen_iUnion
  intro c
  exact isOpen_Iio.preimage ((continuous_const.sub (continuous_finset_sum _ (fun j _ =>
    continuous_const.smul (hc j)))).norm)

abbrev ColumnSample (M J : ℕ) := Fin M → Fin J → ℝ
def rowsOf {M J : ℕ} (ω : ColumnSample M J) (j : Fin J) : EuclideanSpace ℝ (Fin M) :=
  WithLp.toLp 2 (fun i => ω i j)
def rowSpace {M J : ℕ} (ω : ColumnSample M J) := Submodule.span ℝ (Set.range (rowsOf ω))

/-- For independent identically distributed columns of the J-by-M matrix,
the squared projection of any coordinate unit vector onto its row span is
at most J/M in expectation. The column distribution can be any probability
measure, in particular the product of J standard real Gaussians. -/
theorem iid_column_projection_bound (ν : Measure (Fin J → ℝ)) [IsProbabilityMeasure ν] (i : Fin M) :
    (∫ ω, ‖(rowSpace ω).starProjection ((EuclideanSpace.basisFun (Fin M) ℝ) i)‖^2
      ∂(Measure.pi (fun _ : Fin M => ν))) ≤ (J:ℝ)/M := by
  let b := EuclideanSpace.basisFun (Fin M) ℝ
  let ρ := Measure.pi (fun _ : Fin M => ν)
  haveI : IsProbabilityMeasure ρ := by dsimp [ρ]; infer_instance
  apply exchangeable_rows_mean_projection ρ b rowsOf i (D:=rowSpace) (hD:=fun _ => rfl)
  · intro k
    have hc (j : Fin J) : Continuous (fun ω : ColumnSample M J => rowsOf ω j) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi (fun i => (continuous_apply j).comp (continuous_apply i)))
    have hm := (row_distance_usc rowsOf hc (b k)).measurable.pow_const 2
    have eq (ω : ColumnSample M J) : ‖(rowSpace ω).starProjection (b k)‖^2 =
        1-‖(rowSpace ω)ᗮ.starProjection (b k)‖^2 := by
      have hh := (rowSpace ω).norm_sq_eq_add_norm_sq_starProjection (b k)
      rw [b.orthonormal.norm_eq_one, one_pow] at hh
      linarith
    apply Integrable.mono' (integrable_const (1:ℝ))
    · simp_rw [eq]
      exact (measurable_const.sub hm).aestronglyMeasurable
    · filter_upwards with ω
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),eq]
      linarith [sq_nonneg ‖(rowSpace ω)ᗮ.starProjection (b k)‖]
  · intro j
    let swap := Equiv.swap i j
    let U := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ swap
    let σ := MeasurableEquiv.piCongrLeft (fun _ : Fin M => Fin J → ℝ) swap
    refine ⟨U,σ,measurePreserving_piCongrLeft (fun _ : Fin M => ν) swap,?_,?_⟩
    · simp only [b,EuclideanSpace.basisFun_apply,U,EuclideanSpace.piLpCongrLeft_single]
      rw [show swap i=j from Equiv.swap_apply_left i j]
    · intro ω
      rw [rowSpace,Submodule.map_span,← Set.range_comp]
      change Submodule.span ℝ (Set.range (fun k => U (rowsOf ω k))) =
        Submodule.span ℝ (Set.range (rowsOf (σ ω)))
      congr 2
      funext k
      ext l
      obtain ⟨l,rfl⟩ := swap.surjective l
      change ω (swap.symm (swap l)) k = (σ ω (swap l)) k
      rw [swap.symm_apply_apply,show σ ω (swap l)=ω l from MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin M => Fin J → ℝ) swap ω l]

end
end FiniteHorizon.Dynamic
