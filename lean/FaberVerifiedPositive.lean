import FaberVerifiedWeakEnvelope
import FaberVerifiedRemainder
import FaberVerifiedRay
import FaberVerifiedRealPolynomial
import FreeRandomComplexification
import FaberOperatorPolynomial
import GreenUniformBudget

noncomputable section
namespace QuadraticRate.ExteriorChart
open Set Metric Polynomial Filter Topology FiniteHorizon.Dynamic

/-- From the raw two disks, construct all the real polynomial and operator
data for the three-times-modulus Faber envelope. -/
def physicalWeakInputs {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) (hd1 : δ<1) :
    WeakFaberInputs μ L δ (greenRate hm hg hd) := by
  let K := diskHull μ L δ
  let A := markedEndpointChart hm hg hd hd1
  let r := greenRate hm hg hd
  have compact := diskHull_compact (δ:=δ) hm hg
  have conv : Convex ℝ K := convex_convexHull ℝ _
  have anchor : (L:ℂ)∈K := interior_subset (diskHull_interior (hm.trans hg) hd)
  have out := zero_outside_diskHull hm hg hd1
  have mark := markedEndpointChart_zero hm hg hd hd1
  choose F deg eqF using A.real_faberPolynomial compact (diskHull_conj hm hg) anchor out mark
  have op (j : ℕ) : ConvexFaberBound K (F j) := by
    apply Complexification.convexFaberBound_of_complex
    intro Z _ _ _ C hr
    rw [eqF j]
    exact A.faber_operator_bound compact conv anchor C hr j
  have rem (j : ℕ) (x : ℝ) (hx : (x:ℂ)∉K) :
      ‖A.reciprocal x‖⁻¹^j-3 ≤ |(F j).eval x| ∧ |(F j).eval x| ≤ ‖A.reciprocal x‖⁻¹^j+3 := by
    have R := A.faber_remainder_bound compact conv anchor j hx
    rw [← eqF j] at R
    have E : ((F j).map (algebraMap ℝ ℂ)).eval (x:ℂ) = (((F j).eval x:ℝ):ℂ) := by
      change ((F j).map Complex.ofRealHom).eval (Complex.ofRealHom x) = _
      rw [eval_map,eval₂_at_apply]; rfl
    rw [E] at R
    let v := (((F j).eval x:ℝ):ℂ)
    have p := (norm_sub_norm_le v ((A.reciprocal x)⁻¹^j)).trans R
    have q := (norm_sub_norm_le ((A.reciprocal x)⁻¹^j) v).trans (by simpa only [norm_sub_rev _ v] using R)
    have l := mem_ball_zero_iff.mp (A.reciprocal_mem hx)
    have m : ‖v‖=|(F j).eval x| := by change ‖(((F j).eval x:ℝ):ℂ)‖=_; rw [Complex.norm_real,Real.norm_eq_abs]
    rw [m,norm_pow,norm_inv] at p q
    constructor <;> linarith
  have hr := greenRate_bounds hm hg hd hd1
  have rad : ‖A.reciprocal 0‖ = r := by rw [show A.reciprocal 0=-(r:ℂ) from mark, norm_neg,Complex.norm_of_nonneg hr.1.le]
  have near (j : ℕ) : (r^j)⁻¹-3 ≤ |(F j).eval 0| ∧ |(F j).eval 0| ≤ (r^j)⁻¹+3 := by
    simpa only [Complex.ofReal_zero,rad,inv_pow] using rem j 0 out
  refine ⟨F,deg,fun j => energyFaber_of_convex hm hg hd.le (op j),
    fun j => (near j).1,similarity_from_segment_weak hm hg hd.le hr.1 hr.2 F deg op (fun j => (near j).1),?_⟩
  intro large
  let R := endpoint_faberRay hm hg hd hd1
  have pos := mul_pos hm (sub_pos.mpr hd1)
  have sc := ray_scale_bound R.P R.h R.d R.holomorphic R.positive_real R.normalization
    pos large.le hr.2 R.derivative R.logarithmic R.height_nonnegative R.far_value R.near_value
  refine ⟨R.s,R.shift_pos,sc,?_⟩
  intro n
  have outside : ((-R.s:ℝ):ℂ)∉K := by
    intro inside
    have b := diskHull_right_half_plane hg.le hd1.le inside
    change μ*(1-δ)≤(-R.s:ℝ) at b
    linarith [R.shift_pos]
  have far := (rem n (-R.s) outside).1
  have hf := R.far_radius
  change ‖(A.reciprocal (-(R.s:ℂ)))⁻¹‖=(r⁻¹)^3 at hf
  rw [norm_inv] at hf
  rw [Complex.ofReal_neg,hf] at far
  have pn : ((r⁻¹)^3)^n=((r^n)⁻¹)^3 := by rw [←inv_pow,←pow_mul,←pow_mul,Nat.mul_comm]
  exact ⟨(near n).2,pn ▸ far⟩

/-- Actual physical games at every horizon, with an absolute prefactor
independent of μ,L,δ. The same real polynomial works over all finite dimensions. -/
theorem physical_green_envelope {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) (hd1 : δ<1) (T : ℕ) :
    let r := greenRate hm hg hd
    FixedPolynomialCap T μ L δ (24*r^T) ∧
    (r^(2*T)≤sInf (fixedGuarantees T μ L δ) ∧ sInf (fixedGuarantees T μ L δ)≤(24*r^T)^2) ∧
    (r^(2*T)≤sInf (changingGuarantees T μ L δ) ∧ sInf (changingGuarantees T μ L δ)≤(24*r^T)^2) ∧
    (r^(2*T)≤sSup (primalValues T μ L δ) ∧ sSup (primalValues T μ L δ)≤(24*r^T)^2) := by
  intro r
  have hr := greenRate_bounds hm hg hd hd1
  have cap := weak_faber_envelope hm hg hd1 hr.1 hr.2 (physicalWeakInputs hm hg hd hd1) T
  obtain ⟨p,p0,deg,ub⟩ := cap
  have up := ICML.PolynomialPolicy.value_upper_of_fixed hm hg hd
    (ICML.PolynomialPolicy.fixed_polynomial_guarantee p deg p0 ub)
  have lo := (normal_lower_greenRate hm hg hd hd1 T).2
  exact ⟨⟨p,p0,deg,ub⟩,⟨lo.1,up.1⟩,⟨lo.2.1,up.2.1⟩,lo.2.2,up.2.2⟩

/-- Sharp root factor, with all quantification over the physical games and
no conformal or polynomial hypotheses. -/
theorem physical_green_root {μ L δ : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) (hd1 : δ<1) :
    let r := greenRate hm hg hd
    let R := fun T => Real.sqrt (sInf (changingGuarantees T μ L δ))
    (∀ T : ℕ, r^T ≤ R T ∧ R T≤24*r^T) ∧
      Tendsto (fun T : ℕ => (R T)^((T:ℝ)⁻¹)) atTop (𝓝 r) := by
  intro r R
  have hr := (greenRate_bounds hm hg hd hd1).1
  have cover (T : ℕ) : r^T≤R T ∧ R T≤24*r^T := by
    obtain ⟨lo,hi⟩ := (physical_green_envelope hm hg hd hd1 T).2.2.1
    have l := Real.sqrt_le_sqrt lo
    have u := Real.sqrt_le_sqrt hi
    rw [Nat.mul_comm,pow_mul,Real.sqrt_sq (pow_nonneg hr.le T)] at l
    rw [Real.sqrt_sq (show 0≤24*(greenRate hm hg hd)^T from mul_nonneg (by norm_num) (pow_nonneg hr.le T))] at u
    exact ⟨l,u⟩
  exact ⟨cover,ICML.NoiselessRate.root_sandwich hr.le (k:=24) (by norm_num) R
    (fun n => (cover n).1) (fun n => (cover n).2)⟩

/-- Uniform Green corner bound converted into a physical minimax budget;
ε=1/2 simultaneously certifies halving and first strict improvement. -/
theorem physical_green_budget {μ L δ ε : ℝ} (hm : 0<μ) (hg : μ<L) (hd : 0<δ) (hd1 : δ<1)
    (he : 0<ε) (he1 : ε≤1) :
    let d := Real.log 2/192*((μ/L)*(1-δ))^(ICML.PlateauSharp.exponent δ)
    let T := ⌈Real.log (24/ε)/d⌉₊
    sInf (changingGuarantees T μ L δ) ≤ ε^2 := by
  intro d T
  have h := ICML.GreenCorner.green_budget hm hg hd hd1
    (show 0<(14/24:ℝ)*ε from mul_pos (by norm_num) he) (show (14/24:ℝ)*ε≤1 by linarith)
  have e : (14:ℝ)/((14/24)*ε)=24/ε := by field_simp
  rw [e] at h
  change 14*(greenRate hm hg hd)^T≤14/24*ε at h
  have p := (physical_green_envelope hm hg hd hd1 T).2.2.1.2
  exact p.trans (pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg (greenRate_bounds hm hg hd hd1).1.le T))
    (by linarith only [h] : 24*(greenRate hm hg hd)^T≤ε) 2)

#print axioms physical_green_envelope
#print axioms physical_green_root
#print axioms physical_green_budget
end QuadraticRate.ExteriorChart
