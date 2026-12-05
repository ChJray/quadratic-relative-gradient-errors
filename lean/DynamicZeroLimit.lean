import DynamicZeroCompact

open scoped BigOperators Matrix Topology
open Set Filter
namespace FiniteHorizon.Dynamic
noncomputable section

private theorem psd_limit {ι : Type} [Fintype ι] {g : ℕ → Matrix ι ι ℝ} {G : Matrix ι ι ℝ}
    (ht : Tendsto g atTop (𝓝 G)) (hp : ∀ n, (g n).PosSemidef) : G.PosSemidef := by
  constructor
  · ext i j
    change G j i=G i j
    have ht' (i j : ι) := ((continuous_apply j).comp (continuous_apply i)).continuousAt.tendsto.comp ht
    apply tendsto_nhds_unique (ht' j i)
    have he : (fun n => g n j i) = (fun n => g n i j) := by
      funext n
      exact congrFun (congrFun (hp n).1 i) j
    simpa only [Function.comp_def,he] using ht' i j
  · intro x
    simp only [star_trivial]
    have hc : Continuous (fun A : Matrix ι ι ℝ => x ⬝ᵥ (A *ᵥ x)) := by fun_prop
    exact le_of_tendsto_of_tendsto' tendsto_const_nhds (hc.continuousAt.tendsto.comp ht)
      (fun n => by simpa only [star_trivial] using (hp n).2 x)

set_option maxHeartbeats 1000000 in
theorem standard_feasible_limit_varying {T : ℕ} {μ L h δ : ℝ} {p : ℕ → MomentTriple T} {x : MomentTriple T}
    {d t : ℕ → ℝ} (hm : Tendsto p atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 δ))
    (ht : Tendsto t atTop (𝓝 h))
    (hf : ∀ n, (standardPrimal (p n).1 (p n).2.1 (p n).2.2).Feasible μ L (d n) (t n)) :
    (standardPrimal x.1 x.2.1 x.2.2).Feasible μ L δ h := by
  let B := fun z : MomentTriple T => Matrix.fromBlocks z.1 z.2.1 z.2.1 z.2.2
  let Q := fun z : MomentTriple T => (L+μ) • z.2.1 - z.2.2 - (μ*L) • z.1
  have cB : Continuous B := continuous_fst.matrix_fromBlocks (continuous_fst.comp continuous_snd)
    (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)
  have cQ : Continuous Q := by unfold Q; fun_prop
  have cl (a b : Fin (T+1) → ℝ) (g : MomentTriple T → MomentMatrix T) (hg : Continuous g) :
      Continuous (fun z => a ⬝ᵥ (g z *ᵥ b)) := by fun_prop
  refine ⟨?_,psd_limit (cB.continuousAt.tendsto.comp hm) (fun n => (hf n).2.1),
    psd_limit (cQ.continuousAt.tendsto.comp hm) (fun n => (hf n).2.2.1),?_,?_,?_⟩
  · intro i j
    have c (i j : Fin (T+1)) : Continuous (fun z : MomentTriple T => z.2.1 i j) := by fun_prop
    exact tendsto_nhds_unique ((c i j).continuousAt.tendsto.comp hm)
      (((c j i).continuousAt.tendsto.comp hm).congr (fun n => (hf n).1 j i))
  · let e : Fin (T+1) → ℝ := Pi.single 0 1
    have hh := (cl e e Prod.fst continuous_fst).continuousAt.tendsto.comp hm
    exact tendsto_nhds_unique hh (tendsto_const_nhds.congr (fun n => (hf n).2.2.2.1.symm))
  · intro a
    exact le_of_tendsto_of_tendsto' (ht.mul_const ((a 0)^2)) ((cl a a Prod.fst continuous_fst).continuousAt.tendsto.comp hm)
      (fun n => (hf n).2.2.2.2.1 a)
  · intro c
    let u := monoS T c
    let w := monoM T c
    let f := fun z : ℝ × MomentTriple T => w ⬝ᵥ (z.2.1 *ᵥ w) - 2 * (w ⬝ᵥ (z.2.2.1 *ᵥ u)) +
      (1-z.1^2) * (u ⬝ᵥ (z.2.2.2 *ᵥ u))
    have cf : Continuous f := by unfold f; fun_prop
    have ht : Tendsto (fun n => f (d n,p n)) atTop (𝓝 (f (δ,x))) :=
      (cf.tendsto (δ,x)).comp (hd.prodMk_nhds hm)
    change f (δ,x) ≤ 0
    exact le_of_tendsto' ht (fun n => (hf n).2.2.2.2.2 c)

theorem standard_feasible_limit {T : ℕ} {μ L h δ : ℝ} {p : ℕ → MomentTriple T} {x : MomentTriple T}
    {d : ℕ → ℝ} (hm : Tendsto p atTop (𝓝 x)) (hd : Tendsto d atTop (𝓝 δ))
    (hf : ∀ n, (standardPrimal (p n).1 (p n).2.1 (p n).2.2).Feasible μ L (d n) h) :
    (standardPrimal x.1 x.2.1 x.2.2).Feasible μ L δ h :=
  standard_feasible_limit_varying hm hd tendsto_const_nhds hf

/-- A common lower target attainable for arbitrarily small positive errors is
attainable at exactly zero, including singular limiting moment matrices. -/
theorem primal_at_zero_from_positive {T : ℕ} {μ L h : ℝ} (hm : 0≤μ) (hl : μ<L)
    (hp : ∀ δ : ℝ, 0<δ → δ≤1 → h ∈ primalValues T μ L δ) : h ∈ primalValues T μ L 0 := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have hd : ∀ n, 0<d n := by intro n; positivity
  have hu (n : ℕ) : d n≤1 := by dsimp [d]; apply (div_le_one (by positivity)).mpr; linarith
  choose G K H hf using fun n => hp (d n) (hd n) (hu n)
  obtain ⟨x,φ,hφ,hconv⟩ := feasible_moments_cluster hm hl d (fun _ => h)
    G K H (fun n => (hd n).le) hu hf
  exact ⟨x.1,x.2.1,x.2.2,standard_feasible_limit hconv
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop)
    (fun n => hf (φ n))⟩

end
end FiniteHorizon.Dynamic
