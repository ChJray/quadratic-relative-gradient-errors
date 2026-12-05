import FreeRandomPointwise
open MeasureTheory Filter
open scoped InnerProductSpace BigOperators ENNReal
namespace FiniteHorizon.Dynamic
open ICML.FirstImprovement ICML.Plateau
noncomputable section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- With coincident spectral endpoints the Hessian equals a scalar multiple of the identity. -/
theorem equal_scalar_hessian {μ : ℝ} (A : Module.End ℝ V) (hs : A.IsSymmetric)
    (hc : ∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ μ*‖x‖^2) (x : V) : A x=μ • x := by
  let D := A - μ • (LinearMap.id : Module.End ℝ V)
  have sym : D.IsSymmetric := hs.sub (LinearMap.IsSymmetric.smul (c:=μ) rfl LinearMap.IsSymmetric.id)
  have zero := sym.inner_map_self_eq_zero.mp (fun y => by
    change ⟪A y-μ • y,y⟫_ℝ=0
    rw [inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,hs y y,
      le_antisymm (hc y).2 (hc y).1,sub_self])
  exact sub_eq_zero.mp (show D x=0 from congrArg (fun B : Module.End ℝ V => B x) zero)

/-- Displacement from the starting point after subtracting all observed
reports with the fixed step size 1/μ. -/
def equalStep (μ : ℝ) {j : ℕ} (d : Fin j→V) : V := (-μ⁻¹) • ∑ i, d i

def equalSpanPolicy (μ : ℝ) (T : ℕ) : Rule V T where
  ask _ := equalStep μ
  finish := equalStep μ
  ask_mem j d := (replies d j).smul_mem _ ((replies d j).sum_mem
    (fun i _ => Submodule.subset_span ⟨i.val,i.isLt,rfl⟩))
  finish_mem d := (replies d T).smul_mem _ ((replies d T).sum_mem
    (fun i _ => Submodule.subset_span ⟨i.val,i.isLt,rfl⟩))

def equalFreePolicy [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] (μ : ℝ) (T : ℕ) :
    MeasurableFreePolicy Unit V T where
  rule _ := ⟨fun _ => equalStep μ,equalStep μ⟩
  ask_meas _ := (continuous_const.smul (continuous_finset_sum _ (fun i _ =>
    (continuous_apply i).comp continuous_snd))).measurable
  finish_meas := (continuous_const.smul (continuous_finset_sum _ (fun i _ =>
    (continuous_apply i).comp continuous_snd))).measurable

private theorem scaled_lintegral {Ω : Type} [MeasurableSpace Ω] (ρ : Measure Ω)
    (f : Ω→ℝ) {t : ℝ} (ht : 0≤t) :
    (∫⁻ w, ENNReal.ofReal (t * f w) ∂ρ) = ENNReal.ofReal t * ∫⁻ w, ENNReal.ofReal (f w) ∂ρ := by
  simp_rw [ENNReal.ofReal_mul ht]
  exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- Conditional budgets imply geometric decay without assuming independence,
an unbiased oracle, or prior integrability of the squared errors. -/
theorem equalStep_rms {T : ℕ} {μ δ : ℝ} (hm : 0<μ) (hd : 0≤δ)
    {Ω : Type} [mΩ : MeasurableSpace Ω] (ρ : Measure Ω) [IsProbabilityMeasure ρ]
    (hist : ℕ → {m : MeasurableSpace Ω // m≤mΩ})
    (A : Module.End ℝ V) (v : V) (d : Ω→ℕ→V) (hs : A.IsSymmetric)
    (hc : ∀ x, μ*‖x‖^2 ≤ ⟪x,A x⟫_ℝ ∧ ⟪x,A x⟫_ℝ ≤ μ*‖x‖^2)
    (hme : ∀ j<T, AEStronglyMeasurable (fun w => d w j) ρ)
    (hbud : ∀ j<T, ∀ E : Set Ω, MeasurableSet[(hist j).val] E →
      let g := fun w => A (v+equalStep μ (fun i : Fin j => d w i.val))
      (∫⁻ w in E, ENNReal.ofReal (‖d w j-g w‖^2) ∂ρ) ≤ ∫⁻ w in E, ENNReal.ofReal (δ^2*‖g w‖^2) ∂ρ) :
    Integrable (fun w => ‖v+equalStep μ (fun i : Fin T => d w i.val)‖^2) ρ ∧
      ∫ w, ‖v+equalStep μ (fun i : Fin T => d w i.val)‖^2 ∂ρ ≤ δ^(2*T)*‖v‖^2 := by
  let x := fun j (w : Ω) => v+equalStep μ (fun i : Fin j => d w i.val)
  let f := fun j (w : Ω) => ‖x j w‖^2
  let M := fun j => ∫⁻ w, ENNReal.ofReal (f j w) ∂ρ
  have xm (j : ℕ) (h : j≤T) : AEStronglyMeasurable (x j) ρ :=
    aestronglyMeasurable_const.add ((Finset.aestronglyMeasurable_fun_sum (Finset.univ : Finset (Fin j)) (fun i _ => hme i.val (by omega))).const_smul _)
  have step (j : ℕ) (w : Ω) : x (j+1) w=x j w + (-μ⁻¹) • d w j := by
    simp only [x,equalStep,Fin.sum_univ_castSucc,smul_add,add_assoc]; rfl
  have er (j : ℕ) (w : Ω) : d w j-A (x j w) = (-μ) • x (j+1) w := by
    rw [step,smul_add,smul_smul,neg_mul_neg,mul_inv_cancel₀ hm.ne',one_smul,equal_scalar_hessian A hs hc]
    simp [sub_eq_add_neg,add_comm]
  have advance (j : ℕ) (hj : j<T) : M (j+1)≤ENNReal.ofReal (δ^2)*M j := by
    have b := hbud j hj Set.univ MeasurableSet.univ
    simp only [Measure.restrict_univ] at b
    change (∫⁻ w, ENNReal.ofReal (‖d w j-A (x j w)‖^2) ∂ρ) ≤ ∫⁻ w, ENNReal.ofReal (δ^2*‖A (x j w)‖^2) ∂ρ at b
    have a1 (w : Ω) : ‖d w j-A (x j w)‖^2=μ^2*f (j+1) w := by
      rw [er,norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos hm,mul_pow]
    have a2 (w : Ω) : δ^2*‖A (x j w)‖^2=μ^2*(δ^2*f j w) := by
      rw [equal_scalar_hessian A hs hc,norm_smul,Real.norm_eq_abs,abs_of_pos hm,mul_pow]
      dsimp only [f]; ring
    simp_rw [a1,a2] at b
    rw [scaled_lintegral ρ _ (sq_nonneg μ),scaled_lintegral ρ _ (sq_nonneg μ),
      scaled_lintegral ρ _ (sq_nonneg δ)] at b
    exact (ENNReal.mul_le_mul_left (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_of_pos hm)) ENNReal.ofReal_ne_top).mp b
  have bnd (j : ℕ) (hj : j≤T) : M j ≤ ENNReal.ofReal (δ^(2*j)*‖v‖^2) := by
    induction j with
    | zero => simp [M,f,x,equalStep]
    | succ j ih =>
      apply (advance j hj).trans
      rw [Nat.mul_succ,pow_add,show δ^(2*j)*δ^2*‖v‖^2 = δ^2*(δ^(2*j)*‖v‖^2) by ring,ENNReal.ofReal_mul (sq_nonneg δ)]
      exact mul_le_mul_left' (ih (by omega)) _
  have fin := (bnd T le_rfl).trans_lt ENNReal.ofReal_lt_top
  have fm : AEStronglyMeasurable (f T) ρ := (xm T le_rfl).norm.pow 2
  have fn : 0≤ᵐ[ρ] f T := Eventually.of_forall (fun w => sq_nonneg _)
  refine ⟨(lintegral_ofReal_ne_top_iff_integrable fm fn).mp fin.ne,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae fn fm]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (bnd T le_rfl)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg (pow_nonneg hd _) (sq_nonneg _)))

theorem equal_conditional_span (T : ℕ) {μ δ : ℝ} (hm : 0<μ) (hd : 0≤δ) :
    δ^(2*T) ∈ conditionalSpanGuarantees T μ μ δ := by
  intro V _ _ _
  refine ⟨equalSpanPolicy μ T,?_⟩
  intro Ω _ ρ _ h A v d hs hc dm db
  exact equalStep_rms hm hd ρ h A v d hs hc dm db

theorem equal_random_conditional (T : ℕ) {μ δ : ℝ} (hm : 0<μ) (hd : 0≤δ) :
    δ^(2*T) ∈ randomFreeConditional T μ μ δ := by
  intro V _ _ _ _ _
  refine ⟨Unit,inferInstance,Measure.dirac (),inferInstance,equalFreePolicy μ T,?_⟩
  intro Ω _ ρ _ _ _ h A v d hs hc dm db
  exact equalStep_rms hm hd ρ h A v d hs hc dm db

/-- The same predetermined method witnesses the upper rate in all eight
squared-loss games, including methods with a free final output. -/
theorem equal_steps_all_upper (T : ℕ) {μ δ : ℝ} (hm : 0<μ) (hd : 0≤δ) :
    let r := δ^(2*T)
    r∈conditionalSpanGuarantees T μ μ δ ∧ r∈changingGuarantees T μ μ δ ∧ r∈fixedGuarantees T μ μ δ ∧
    r∈freeChangingGuarantees T μ μ δ ∧ r∈freeFixedGuarantees T μ μ δ ∧
    r∈randomFreeConditional T μ μ δ ∧ r∈randomFreeChanging T μ μ δ ∧ r∈randomFreeFixed T μ μ δ := by
  intro r
  have cs := equal_conditional_span T hm hd
  have ch := conditional_span_subset_changing μ μ δ cs
  have cf := changing_subset_fixed T μ μ δ hd ch
  have free : r∈freeChangingGuarantees T μ μ δ := by
    intro V _ _ _
    obtain ⟨a,ha⟩ := ch V
    exact ⟨⟨a.ask,a.finish⟩,ha⟩
  have rc := equal_random_conditional T hm hd
  have rr := randomFreeConditional_subset_changing rc
  exact ⟨cs,ch,cf,free,free_changing_subset_fixed hd free,rc,rr,randomFreeChanging_subset_fixed hd rr⟩

#print axioms equal_steps_all_upper
end
end FiniteHorizon.Dynamic
