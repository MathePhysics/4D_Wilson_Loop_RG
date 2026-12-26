module

public import CoreLean.WilsonLoop.Core.BlockStepSymbol
public import CoreLean.WilsonLoop.Core.LandauSystemOne
public import CoreLean.WilsonLoop.Core.SeqCompSymbolBound
public import CoreLean.WilsonLoop.Core.TowerAverageSymbol

/-!
# The symbols of the averages of the levels at `U = 1`, and their bounds

Along the chain of tori, the steps `Q̃_j(1)` of the averages of the bond fields and `P̃_j(1)` of
those of the gauge parameters have the explicit symbols `levelStepSymbol` and
`levelGaugeStepSymbol`: the symbols of their stencils on the cells of `T^{(n+1)}` in the levels `j`
and `j + 1`, boxes of the sides `L^{n+1-j}` and `L^{n-j}` (`Core/BlockStepSymbol.lean`). So the
averages `Q_j(1)`, `P_j(1)` have the composites `levelAverageSymbol`, `levelGaugeAverageSymbol` as
symbols.

These are contractions in the `ℓ²` norms of the cells. On the periodic parts of the Bloch fields the
derivative of the step `i` is at most `4 / L^{n-i}`, a geometric sequence, so that of the average is
at most `6 / L^{n+1-j}`, uniformly in the number of the levels. The gradient of the level `j` and
the curvature are bounded in the same way.

## Main definitions

* `ZeroCouplingSetting.levelStepSymbol`, `ZeroCouplingSetting.levelGaugeStepSymbol`,
  `ZeroCouplingSetting.levelAverageSymbol`, `ZeroCouplingSetting.levelGaugeAverageSymbol`.

## Main statements

* `hasFibreSymbol_funLeft_comp_stencilOp`: the symbol of a decimated stencil in box charts.
* `ZeroCouplingSetting.hasFibreSymbol_seqComp_chainLevelStep_one`,
  `ZeroCouplingSetting.hasFibreSymbol_seqComp_chainLevelGaugeAverage_one`: the symbols of the
  averages.
* `ZeroCouplingSetting.norm_cellL_levelAverageSymbol_le`,
  `ZeroCouplingSetting.differentiableAt_phaseTwist_levelAverageSymbol`,
  `ZeroCouplingSetting.norm_fderiv_phaseTwist_levelAverageSymbol_le`, and the same for
  the gauge parameters: the bounds.
* `ZeroCouplingSetting.norm_cellL_levelGaugeSymbol_le`,
  `ZeroCouplingSetting.norm_fderiv_phaseTwist_levelGaugeSymbol_le`,
  `ZeroCouplingSetting.norm_cellL_curvatureSymbol_le`,
  `ZeroCouplingSetting.norm_fderiv_phaseTwist_curvatureSymbol_le`: those of the gradient of a level
  and of the curvature.

## References

* Supplement `S-sec:symbols` ("Symbols"), the proof of `S-prop:current-terms` (d) ("bounded with
  bounded `q`-derivatives uniformly in `k`").
* Core `prop:momentum-space`(i).
-/

@[expose] public section

open Filter Finset Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

section Stencil

attribute [local instance] AddAction.prodSnd

variable {α : Type*} {l : Filter α} {d : ℕ} {K N : α → ℕ} [∀ m, NeZero (K m)] [∀ m, NeZero (N m)]
  {s : ℕ} [NeZero s] {ι ι' D' R V W : Type*} [Fintype ι] [Fintype R] [Finite D'] [AddCommGroup V]
  [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- **The symbol of a decimated stencil in box charts is `boxStencilSymbol`**: the fibres of the
stencil of the shifts `v r` with the coefficients `A r`, read at the points `g`, whose integer
representatives are `y_b + c`, `c` the corner of the box `0`
(`hasLimitKernel_funLeft_comp_stencilOp`, `kernelSymbol_stencilKernel_eq_boxStencilSymbol`). -/
theorem hasFibreSymbol_funLeft_comp_stencilOp (hK : Tendsto K l atTop) (hN : ∀ m, s * K m = N m)
    {o : (Fin d → Fin s) → Fin d → ℤ} {c₀ : Fin d → ℤ} (ho : ∀ t μ, o t μ = t μ + c₀ μ)
    [∀ m, AddAction (Fin d → ZMod (K m)) (Fin d → ZMod (N m))]
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) (Fin d → Fin s) (Fin d → ZMod (N m))}
    (hc : ∀ m, (c m).IsAffineIntChart s o) {Y : α → Type*}
    [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    (g : ∀ m, Y m → ι' × (Fin d → ZMod (N m))) {pr : D' → ι'} {y : D' → Fin d → ℤ}
    (hg : ∀ m b, g m ((c' m).equiv (0, b)) = (pr b, fun μ ↦ ((y b μ + c₀ μ : ℤ) : ZMod (N m))))
    (v : R → Fin d → ℤ) (A : R → ι' → ι → V →ₗ[ℂ] W) :
    HasFibreSymbol l (fun m ↦ (c m).prodSnd ι) c'
      (fun m ↦ LinearMap.funLeft ℂ W (g m) ∘ₗ stencilOp (fun r μ ↦ (v r μ : ZMod (N m))) A)
      (boxStencilSymbol s pr y v A) := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_stencilKernel_eq_zero (NeZero.ne s) o pr
    (o' := fun b μ ↦ y b μ + c₀ μ) (Set.finite_range _) v A
  rw [← kernelSymbol_stencilKernel_eq_boxStencilSymbol ho pr y (fun _ _ ↦ rfl) v A hS]
  exact (hasLimitKernel_funLeft_comp_stencilOp hK hN hc g hg (Set.finite_range _) v
    A).hasFibreSymbol hK hS

/-- The symbol of a decimated stencil on the fields on the sites, read as the fields with one
component. -/
theorem hasFibreSymbol_funLeft_comp_stencilOp_comp_funLeft_snd (hK : Tendsto K l atTop)
    (hN : ∀ m, s * K m = N m) {o : (Fin d → Fin s) → Fin d → ℤ} {c₀ : Fin d → ℤ}
    (ho : ∀ t μ, o t μ = t μ + c₀ μ) [∀ m, AddAction (Fin d → ZMod (K m)) (Fin d → ZMod (N m))]
    {c : ∀ m, FundamentalChart (Fin d → ZMod (K m)) (Fin d → Fin s) (Fin d → ZMod (N m))}
    (hc : ∀ m, (c m).IsAffineIntChart s o) {Y : α → Type*}
    [∀ m, AddAction (Fin d → ZMod (K m)) (Y m)]
    {c' : ∀ m, FundamentalChart (Fin d → ZMod (K m)) D' (Y m)}
    (g : ∀ m, Y m → ι' × (Fin d → ZMod (N m))) {pr : D' → ι'} {y : D' → Fin d → ℤ}
    (hg : ∀ m b, g m ((c' m).equiv (0, b)) = (pr b, fun μ ↦ ((y b μ + c₀ μ : ℤ) : ZMod (N m))))
    (v : R → Fin d → ℤ) (A : R → ι' → Unit → V →ₗ[ℂ] W) :
    HasFibreSymbol l c c' (fun m ↦ LinearMap.funLeft ℂ W (g m) ∘ₗ
        stencilOp (fun r μ ↦ (v r μ : ZMod (N m))) A ∘ₗ LinearMap.funLeft ℂ V Prod.snd)
      fun p ↦ boxStencilSymbol s pr y v A p ∘ₗ LinearMap.funLeft ℂ V Prod.snd := by
  classical
  obtain ⟨S, hS⟩ := exists_finset_stencilKernel_eq_zero (NeZero.ne s) o pr
    (o' := fun b μ ↦ y b μ + c₀ μ) (Set.finite_range _) v A
  rw [← kernelSymbol_stencilKernel_eq_boxStencilSymbol ho pr y (fun _ _ ↦ rfl) v A hS]
  simp only [← kernelSymbol_comp_funLeft_snd]
  exact (hasLimitKernel_funLeft_comp_stencilOp hK hN hc g hg (Set.finite_range _) v
    A).comp_funLeft_snd.hasFibreSymbol hK fun k hk ↦ funext₂ fun _ _ ↦ by rw [hS k hk]; rfl

variable (s) in
/-- The symbol of a stencil on boxes is that of a kernel of finite range. -/
theorem exists_boxStencilSymbol_eq_kernelSymbol (pr : D' → ι') (y : D' → Fin d → ℤ)
    (v : R → Fin d → ℤ) (A : R → ι' → ι → V →ₗ[ℂ] W) : ∃ S : Finset (Fin d → ℤ),
    boxStencilSymbol s pr y v A =
      kernelSymbol S (stencilKernel s (fun (t : Fin d → Fin s) μ ↦ (t μ : ℤ)) pr y v A) := by
  obtain ⟨S, hS⟩ := exists_finset_stencilKernel_eq_zero (NeZero.ne s)
    (fun (t : Fin d → Fin s) μ ↦ (t μ : ℤ)) pr (Set.finite_range y) v A
  exact ⟨S, (kernelSymbol_stencilKernel_eq_boxStencilSymbol (c := 0) (fun _ _ ↦ by simp) pr y
    (fun _ _ ↦ by simp) v A hS).symm⟩

/-- The symbol of a stencil on boxes is periodic. -/
theorem momentumPeriodic_boxStencilSymbol (pr : D' → ι') (y : D' → Fin d → ℤ)
    (v : R → Fin d → ℤ) (A : R → ι' → ι → V →ₗ[ℂ] W) :
    MomentumPeriodic (boxStencilSymbol s pr y v A) := fun ℓ hℓ p ↦ by
  obtain ⟨S, hS⟩ := exists_boxStencilSymbol_eq_kernelSymbol s pr y v A
  rw [hS, kernelSymbol_add_of_mem_cubicLattice _ _ _ hℓ]

/-- The symbol of a stencil on boxes is continuous. -/
theorem continuous_boxStencilSymbol [TopologicalSpace ((ι × (Fin d → Fin s) → V) →ₗ[ℂ] (D' → W))]
    [ContinuousAdd ((ι × (Fin d → Fin s) → V) →ₗ[ℂ] (D' → W))]
    [ContinuousSMul ℂ ((ι × (Fin d → Fin s) → V) →ₗ[ℂ] (D' → W))] (pr : D' → ι')
    (y : D' → Fin d → ℤ) (v : R → Fin d → ℤ) (A : R → ι' → ι → V →ₗ[ℂ] W) :
    Continuous (boxStencilSymbol s pr y v A) := by
  obtain ⟨S, hS⟩ := exists_boxStencilSymbol_eq_kernelSymbol s pr y v A
  rw [hS]
  exact continuous_kernelSymbol S _

theorem momentumPeriodic_boxStepSymbol (h s' : ℕ) : MomentumPeriodic (boxStepSymbol V h s s') := by
  unfold boxStepSymbol
  exact momentumPeriodic_boxStencilSymbol _ _ _ _

theorem momentumPeriodic_boxGaugeStepSymbol (h s' : ℕ) :
    MomentumPeriodic (boxGaugeStepSymbol V h s s') := fun ℓ hℓ p ↦ by
  rw [boxGaugeStepSymbol, momentumPeriodic_boxStencilSymbol _ _ _ _ ℓ hℓ p, boxGaugeStepSymbol]

section Continuity

open scoped LinearMap.ModuleTopology

theorem continuous_boxStepSymbol (h s' : ℕ) : Continuous (boxStepSymbol V h s s') := by
  unfold boxStepSymbol
  exact continuous_boxStencilSymbol _ _ _ _

theorem continuous_boxGaugeStepSymbol [Module.Finite ℂ V] (h s' : ℕ) :
    Continuous (boxGaugeStepSymbol V h s s') := by
  unfold boxGaugeStepSymbol
  exact (continuous_boxStencilSymbol _ _ _ _).linearMap_comp continuous_const

end Continuity

end Stencil

/-- The sum of the bounds of the derivatives of the steps is geometric. -/
theorem sum_four_div_pow_le {L : ℕ} (hL : 3 ≤ L) {n : ℕ} : ∀ {j : ℕ}, j ≤ n + 1 →
    ∑ i ∈ range j, 4 / ((L ^ (n + 1 - (i + 1)) : ℕ) : ℝ) ≤ 6 / ((L ^ (n + 1 - j) : ℕ) : ℝ)
  | 0, _ => by
    rw [sum_range_zero]
    positivity
  | j + 1, hj => by
    have hL' : (3 : ℝ) ≤ L := by exact_mod_cast hL
    have h : L ^ (n + 1 - j) = L * L ^ (n + 1 - (j + 1)) := by
      rw [← pow_succ']
      congr 1
      omega
    rw [sum_range_succ]
    refine (add_le_add_left (sum_four_div_pow_le hL (Nat.le_of_succ_le hj)) _).trans ?_
    rw [h]
    generalize n + 1 - (j + 1) = k
    push_cast
    calc 6 / ((L : ℝ) * L ^ k) + 4 / (L : ℝ) ^ k = (6 / L + 4) / (L : ℝ) ^ k := by field_simp
      _ ≤ 6 / (L : ℝ) ^ k := by
          gcongr
          have : 6 / (L : ℝ) ≤ 2 := (div_le_iff₀ (by linarith)).2 (by linarith)
          linarith

namespace ZeroCouplingSetting

open GaugeGroup MultiscaleAverages
open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

include P in
/-- The radius of the blocks is `(L - 1)/2`, `L` being odd. -/
theorem two_mul_half_add_one : 2 * ((L - 1) / 2) + 1 = L := by
  obtain ⟨k, rfl⟩ := P.odd_L
  omega

/-- **The symbol of the step `Q̃_j(1)`** on the cells of the levels `j` and `j + 1`. -/
def levelStepSymbol (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → 𝔤ᶜ) :=
  haveI := P.neZero_pow (n + 1 - j)
  boxStepSymbol 𝔤ᶜ ((L - 1) / 2) (L ^ (n + 1 - j)) (L ^ (n + 1 - (j + 1))) p

/-- **The symbol of the step `P̃_j(1)`** of the gauge parameters. -/
def levelGaugeStepSymbol (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
      ((Fin 4 → Fin (L ^ (n + 1 - (j + 1)))) → 𝔤ᶜ) :=
  haveI := P.neZero_pow (n + 1 - j)
  boxGaugeStepSymbol 𝔤ᶜ ((L - 1) / 2) (L ^ (n + 1 - j)) (L ^ (n + 1 - (j + 1))) p

include P in
/-- The sides of the cells of two levels. -/
theorem pow_sub_eq_mul {n j : ℕ} (hj : j ≤ n) :
    L ^ (n + 1 - j) = (2 * ((L - 1) / 2) + 1) * L ^ (n + 1 - (j + 1)) := by
  rw [P.two_mul_half_add_one, ← pow_succ']
  congr 1
  omega

include P in
/-- The point `L o'(t')` of the finer level, `o'` the offset of the cells of the coarser one, is the
centre of the block of `t'`, from the corner of the cell of the finer level. -/
theorem mul_blockOffset_eq {n j : ℕ} (hj : j ≤ n) (t : Fin 4 → Fin (L ^ (n + 1 - (j + 1))))
    (μ : Fin 4) : (L : ℤ) * blockOffset _ (t μ) =
      blockCentre ((L - 1) / 2) t μ + -(((L ^ (n + 1 - j) - 1) / 2 : ℕ) : ℤ) := by
  have h1 := P.two_mul_half_add_one
  have h2 := P.pow_sub_eq_mul hj
  obtain ⟨a, ha⟩ := P.odd_L.pow (n := n + 1 - (j + 1))
  obtain ⟨b, hb⟩ := P.odd_L.pow (n := n + 1 - j)
  rw [h1] at h2
  have e1 : (L ^ (n + 1 - (j + 1)) - 1) / 2 = a := by omega
  have e2 : (L ^ (n + 1 - j) - 1) / 2 = b := by omega
  rw [blockCentre, h1, blockOffset, e1, e2]
  have h3 : (2 * b + 1 : ℤ) = L * (2 * a + 1) := by
    have : (2 * b + 1 : ℕ) = L * (2 * a + 1) := by rw [← ha, ← hb, h2]
    exact_mod_cast this
  have h4 : (2 * (((L - 1) / 2 : ℕ) : ℤ) + 1) = L := by exact_mod_cast h1
  linarith

/-- **The fibres of the step `Q̃_j(1)` are `levelStepSymbol`** (Supplement `S-sec:symbols`,
"Symbols"). -/
theorem hasFibreSymbol_chainLevelStep_one (n j : ℕ) (hj : j ≤ n) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j (by omega))
      (fun m ↦ P.towerBondChart n m (j + 1) (by omega))
      (fun m ↦ P.complexChainLevelStep n m 1 j) (P.levelStepSymbol n j) := by
  have := P.neZero_pow (n + 1 - j)
  simp only [P.complexChainLevelStep_one (show j ≤ n + 1 by omega), stepStencil,
    scalarStencilOp_eq_stencilOp]
  refine hasFibreSymbol_funLeft_comp_stencilOp (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j (by omega))
    (o := fun (t : Fin 4 → Fin (L ^ (n + 1 - j))) μ ↦ blockOffset _ (t μ))
    (c₀ := fun _ ↦ -(((L ^ (n + 1 - j) - 1) / 2 : ℕ) : ℤ))
    (fun t μ ↦ by simp [blockOffset, sub_eq_add_neg])
    (fun m ↦ P.towerChart_isAffineIntChart n m j (by omega))
    (c' := fun m ↦ P.towerBondChart n m (j + 1) (by omega)) _ (pr := Prod.fst)
    (y := fun b ↦ blockCentre ((L - 1) / 2) b.2) (fun m b ↦ ?_) (stepShift ((L - 1) / 2))
    fun r μ' μ ↦ stepCoeff ((L - 1) / 2) r μ' μ • (LinearMap.id : 𝔤ᶜ →ₗ[ℂ] 𝔤ᶜ)
  rw [towerBondChart, FundamentalChart.prodSnd_equiv_apply,
    (P.towerChart_isAffineIntChart n m (j + 1) (by omega)).equiv_zero, Prod.map_apply,
    MultiscaleAverages.up_intCast (by rw [chainScales_k]; omega),
    ← (P.chainScales n m).L_eq_two_mul_blockRadius_add_one, chainScales_L]
  simp only [P.mul_blockOffset_eq hj]
  rfl

/-- **The fibres of the step `P̃_j(1)` are `levelGaugeStepSymbol`** (Supplement `S-sec:symbols`,
"Symbols"). -/
theorem hasFibreSymbol_chainLevelGaugeAverage_one (n j : ℕ) (hj : j ≤ n) :
    HasFibreSymbol atTop (fun m ↦ P.towerChart n m j (by omega))
      (fun m ↦ P.towerChart n m (j + 1) (by omega))
      (fun m ↦ (cellForm (Site (P.levelSize n m j))).extendHom
        (cellForm (Site (P.levelSize n m (j + 1)))) (P.chainLevelGaugeAverage n m 1 j))
      (P.levelGaugeStepSymbol n j) := by
  have := P.neZero_pow (n + 1 - j)
  simp only [P.complexChainLevelGaugeAverage_one (show j ≤ n + 1 by omega), gaugeStepStencil,
    scalarStencilOp_eq_stencilOp]
  refine hasFibreSymbol_funLeft_comp_stencilOp_comp_funLeft_snd
    (P.tendsto_chainScales_cellNum n (n + 1))
    (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j (by omega))
    (o := fun (t : Fin 4 → Fin (L ^ (n + 1 - j))) μ ↦ blockOffset _ (t μ))
    (c₀ := fun _ ↦ -(((L ^ (n + 1 - j) - 1) / 2 : ℕ) : ℤ))
    (fun t μ ↦ by simp [blockOffset, sub_eq_add_neg])
    (fun m ↦ P.towerChart_isAffineIntChart n m j (by omega))
    (c' := fun m ↦ P.towerChart n m (j + 1) (by omega)) _ (pr := fun _ ↦ ())
    (y := blockCentre ((L - 1) / 2)) (fun m b ↦ ?_) (BlockPaths.offP ((L - 1) / 2))
    fun _ _ _ ↦ (((2 * ((L - 1) / 2) + 1 : ℕ) : ℝ) ^ 2)⁻¹ • (LinearMap.id : 𝔤ᶜ →ₗ[ℂ] 𝔤ᶜ)
  rw [(P.towerChart_isAffineIntChart n m (j + 1) (by omega)).equiv_zero,
    MultiscaleAverages.up_intCast (by rw [chainScales_k]; omega),
    ← (P.chainScales n m).L_eq_two_mul_blockRadius_add_one, chainScales_L]
  simp only [P.mul_blockOffset_eq hj]

/-- **The symbol of the average `Q_j(1)`**: the composite of those of the steps. -/
def levelAverageSymbol (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) :=
  seqComp (E := fun j ↦ Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)
    (fun i ↦ P.levelStepSymbol n i p) j

/-- **The symbol of the average `P_j(1)`** of the gauge parameters. -/
def levelGaugeAverageSymbol (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ] ((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) :=
  seqComp (E := fun j ↦ (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ)
    (fun i ↦ P.levelGaugeStepSymbol n i p) j

/-- **The fibres of the average `Q_j(1)` are `levelAverageSymbol`** (Supplement `S-sec:symbols`,
"Symbols"). -/
theorem hasFibreSymbol_seqComp_chainLevelStep_one (n j : ℕ) (hj : j ≤ n + 1) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Fin 4 × Site (P.levelSize n m j))) (seqComp (P.chainLevelStep n m 1) j))
      (P.levelAverageSymbol n j) :=
  HasFibreSymbol.seqComp (LieSpace.realForm G.lieInput_of_compactSpace)
    (T := fun m i ↦ P.chainLevelStep n m 1 i) (c := fun m i hi ↦ P.towerBondChart n m i hi)
    (.of_forall fun _ _ hi ↦ P.isIntertwiningMap_chainLevelStep_one (AddMonoidHom.id _)
      (Nat.le_of_lt_succ hi))
    (fun i hi ↦ P.hasFibreSymbol_chainLevelStep_one n i (Nat.le_of_lt_succ hi)) j hj

/-- **The fibres of the average `P_j(1)` are `levelGaugeAverageSymbol`** (Supplement
`S-sec:symbols`, "Symbols"). -/
theorem hasFibreSymbol_seqComp_chainLevelGaugeAverage_one (n j : ℕ) (hj : j ≤ n + 1) :
    HasFibreSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m j hj)
      (fun m ↦ (cellForm (Site (P.levelSize n m 0))).extendHom
        (cellForm (Site (P.levelSize n m j))) (seqComp (P.chainLevelGaugeAverage n m 1) j))
      (P.levelGaugeAverageSymbol n j) :=
  HasFibreSymbol.seqComp (LieSpace.realForm G.lieInput_of_compactSpace)
    (T := fun m i ↦ P.chainLevelGaugeAverage n m 1 i) (c := fun m i hi ↦ P.towerChart n m i hi)
    (.of_forall fun _ _ hi ↦ P.isIntertwiningMap_chainLevelGaugeAverage_one
      (Nat.le_of_lt_succ hi))
    (fun i hi ↦ P.hasFibreSymbol_chainLevelGaugeAverage_one n i (Nat.le_of_lt_succ hi)) j hj

theorem momentumPeriodic_levelAverageSymbol (n j : ℕ) :
    MomentumPeriodic (P.levelAverageSymbol n j) :=
  MomentumPeriodic.seqComp (D := fun j ↦ Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))
    (σ := P.levelStepSymbol n) (fun i ↦
      haveI := P.neZero_pow (n + 1 - i)
      momentumPeriodic_boxStepSymbol _ _) j

theorem momentumPeriodic_levelGaugeAverageSymbol (n j : ℕ) :
    MomentumPeriodic (P.levelGaugeAverageSymbol n j) :=
  MomentumPeriodic.seqComp (D := fun j ↦ Fin 4 → Fin (L ^ (n + 1 - j)))
    (σ := P.levelGaugeStepSymbol n) (fun i ↦
      haveI := P.neZero_pow (n + 1 - i)
      momentumPeriodic_boxGaugeStepSymbol _ _) j

section Continuity

open scoped LinearMap.ModuleTopology

theorem continuous_levelAverageSymbol (n j : ℕ) : Continuous (P.levelAverageSymbol n j) :=
  Continuous.seqComp (D := fun j ↦ Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))
    (σ := P.levelStepSymbol n) (fun i ↦
      haveI := P.neZero_pow (n + 1 - i)
      continuous_boxStepSymbol _ _) j

theorem continuous_levelGaugeAverageSymbol (n j : ℕ) :
    Continuous (P.levelGaugeAverageSymbol n j) :=
  Continuous.seqComp (D := fun j ↦ Fin 4 → Fin (L ^ (n + 1 - j)))
    (σ := P.levelGaugeStepSymbol n) (fun i ↦
      haveI := P.neZero_pow (n + 1 - i)
      continuous_boxGaugeStepSymbol _ _) j

end Continuity

/-! ### The bounds -/

variable (p u : EuclideanSpace ℝ (Fin 4)) {n j : ℕ}

local notation "e₀" => LieSpace.realForm G.lieInput_of_compactSpace

/-- The symbol of the step `Q̃_j(1)` is a contraction. -/
theorem norm_cellL_levelStepSymbol_le (hj : j ≤ n) :
    ‖(e₀).cellL e₀ (P.levelStepSymbol n j p)‖ ≤ 1 :=
  haveI := P.neZero_pow (n + 1 - j)
  norm_cellL_boxStepSymbol_le _ (P.pow_sub_eq_mul hj) p

/-- The symbol of the step `P̃_j(1)` is a contraction. -/
theorem norm_cellL_levelGaugeStepSymbol_le (hj : j ≤ n) :
    ‖(e₀).cellL e₀ (P.levelGaugeStepSymbol n j p)‖ ≤ 1 :=
  haveI := P.neZero_pow (n + 1 - j)
  norm_cellL_boxGaugeStepSymbol_le _ (P.pow_sub_eq_mul hj) p

/-- **The symbol of the average `Q_j(1)` is a contraction.** -/
theorem norm_cellL_levelAverageSymbol_le (hj : j ≤ n + 1) :
    ‖(e₀).cellL e₀ (P.levelAverageSymbol n j p)‖ ≤ 1 :=
  norm_cellL_seqComp_le (D := fun j ↦ Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) e₀
    (σ := fun i p ↦ P.levelStepSymbol n i p) fun _ hi ↦
      P.norm_cellL_levelStepSymbol_le p (Nat.le_of_lt_succ (hi.trans_le hj))

/-- **The symbol of the average `P_j(1)` is a contraction.** -/
theorem norm_cellL_levelGaugeAverageSymbol_le (hj : j ≤ n + 1) :
    ‖(e₀).cellL e₀ (P.levelGaugeAverageSymbol n j p)‖ ≤ 1 :=
  norm_cellL_seqComp_le (D := fun j ↦ Fin 4 → Fin (L ^ (n + 1 - j))) e₀
    (σ := fun i p ↦ P.levelGaugeStepSymbol n i p) fun _ hi ↦
      P.norm_cellL_levelGaugeStepSymbol_le p (Nat.le_of_lt_succ (hi.trans_le hj))

private theorem differentiableAt_and_norm_fderiv_phaseTwist_levelAverageSymbol_le (hj : j ≤ n + 1) :
    DifferentiableAt ℝ (phaseTwist
        (fun b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) ↦ boxPosition _ b.2)
        (fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ a.2)
        fun p ↦ (e₀).cellL e₀ (P.levelAverageSymbol n j p)) p ∧
      ‖fderiv ℝ (phaseTwist
        (fun b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) ↦ boxPosition _ b.2)
        (fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ a.2)
        fun p ↦ (e₀).cellL e₀ (P.levelAverageSymbol n j p)) p u‖ ≤
          6 / ((L ^ (n + 1 - j) : ℕ) : ℝ) * ‖u‖ := by
  have h := differentiableAt_and_norm_fderiv_phaseTwist_seqComp_le
    (D := fun j ↦ Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) e₀ (p := p) (j := j)
    (σ := fun i p ↦ P.levelStepSymbol n i p) (x := fun i b ↦ boxPosition (L ^ (n + 1 - i)) b.2)
    (b := fun i ↦ 4 / ((L ^ (n + 1 - (i + 1)) : ℕ) : ℝ) * ‖u‖) u
    (fun i hi ↦ P.norm_cellL_levelStepSymbol_le p (Nat.le_of_lt_succ (hi.trans_le hj)))
    (fun i _ ↦
      haveI := P.neZero_pow (n + 1 - i)
      differentiable_phaseTwist_boxStepSymbol e₀ p)
    fun i hi ↦
      haveI := P.neZero_pow (n + 1 - i)
      haveI := P.neZero_pow (n + 1 - (i + 1))
      norm_fderiv_phaseTwist_boxStepSymbol_le e₀
        (P.pow_sub_eq_mul (Nat.le_of_lt_succ (hi.trans_le hj))) p u
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_four_div_pow_le P.three_le_L hj) (norm_nonneg u)

/-- The symbol of the average `Q_j(1)` on the periodic parts of the fields is differentiable. -/
theorem differentiableAt_phaseTwist_levelAverageSymbol (hj : j ≤ n + 1) :
    DifferentiableAt ℝ (phaseTwist
        (fun b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) ↦ boxPosition _ b.2)
        (fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ a.2)
        fun p ↦ (e₀).cellL e₀ (P.levelAverageSymbol n j p)) p :=
  (P.differentiableAt_and_norm_fderiv_phaseTwist_levelAverageSymbol_le p 0 hj).1

/-- **The derivative of the symbol of the average `Q_j(1)` on the periodic parts of the fields** is
at most `6 L^{-(n+1-j)}`, uniformly in the number of the levels. -/
theorem norm_fderiv_phaseTwist_levelAverageSymbol_le (hj : j ≤ n + 1) :
    ‖fderiv ℝ (phaseTwist
        (fun b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) ↦ boxPosition _ b.2)
        (fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ a.2)
        fun p ↦ (e₀).cellL e₀ (P.levelAverageSymbol n j p)) p u‖ ≤
      6 / ((L ^ (n + 1 - j) : ℕ) : ℝ) * ‖u‖ :=
  (P.differentiableAt_and_norm_fderiv_phaseTwist_levelAverageSymbol_le p u hj).2

private theorem differentiableAt_and_norm_fderiv_phaseTwist_levelGaugeAverageSymbol_le
    (hj : j ≤ n + 1) :
    DifferentiableAt ℝ (phaseTwist (boxPosition (L ^ (n + 1 - j))) (boxPosition (L ^ (n + 1)))
        fun p ↦ (e₀).cellL e₀ (P.levelGaugeAverageSymbol n j p)) p ∧
      ‖fderiv ℝ (phaseTwist (boxPosition (L ^ (n + 1 - j))) (boxPosition (L ^ (n + 1)))
        fun p ↦ (e₀).cellL e₀ (P.levelGaugeAverageSymbol n j p)) p u‖ ≤
          6 / ((L ^ (n + 1 - j) : ℕ) : ℝ) * ‖u‖ := by
  have h := differentiableAt_and_norm_fderiv_phaseTwist_seqComp_le
    (D := fun j ↦ Fin 4 → Fin (L ^ (n + 1 - j))) e₀ (p := p) (j := j)
    (σ := fun i p ↦ P.levelGaugeStepSymbol n i p) (x := fun i ↦ boxPosition (L ^ (n + 1 - i)))
    (b := fun i ↦ 4 / ((L ^ (n + 1 - (i + 1)) : ℕ) : ℝ) * ‖u‖) u
    (fun i hi ↦ P.norm_cellL_levelGaugeStepSymbol_le p (Nat.le_of_lt_succ (hi.trans_le hj)))
    (fun i _ ↦
      haveI := P.neZero_pow (n + 1 - i)
      differentiable_phaseTwist_boxGaugeStepSymbol e₀ p)
    fun i hi ↦
      haveI := P.neZero_pow (n + 1 - i)
      haveI := P.neZero_pow (n + 1 - (i + 1))
      norm_fderiv_phaseTwist_boxGaugeStepSymbol_le e₀
        (P.pow_sub_eq_mul (Nat.le_of_lt_succ (hi.trans_le hj))) p u
  refine ⟨h.1, h.2.trans ?_⟩
  rw [← sum_mul]
  exact mul_le_mul_of_nonneg_right (sum_four_div_pow_le P.three_le_L hj) (norm_nonneg u)

/-- The symbol of the average `P_j(1)` on the periodic parts of the fields is differentiable. -/
theorem differentiableAt_phaseTwist_levelGaugeAverageSymbol (hj : j ≤ n + 1) :
    DifferentiableAt ℝ (phaseTwist (boxPosition (L ^ (n + 1 - j))) (boxPosition (L ^ (n + 1)))
        fun p ↦ (e₀).cellL e₀ (P.levelGaugeAverageSymbol n j p)) p :=
  (P.differentiableAt_and_norm_fderiv_phaseTwist_levelGaugeAverageSymbol_le p 0 hj).1

/-- **The derivative of the symbol of the average `P_j(1)` on the periodic parts of the fields** is
at most `6 L^{-(n+1-j)}`. -/
theorem norm_fderiv_phaseTwist_levelGaugeAverageSymbol_le (hj : j ≤ n + 1) :
    ‖fderiv ℝ (phaseTwist (boxPosition (L ^ (n + 1 - j))) (boxPosition (L ^ (n + 1)))
        fun p ↦ (e₀).cellL e₀ (P.levelGaugeAverageSymbol n j p)) p u‖ ≤
      6 / ((L ^ (n + 1 - j) : ℕ) : ℝ) * ‖u‖ :=
  (P.differentiableAt_and_norm_fderiv_phaseTwist_levelGaugeAverageSymbol_le p u hj).2

/-- **The symbol of the gradient `D̄_j(1)` of the level `j`** is at most `4 L^{-j}`. -/
theorem norm_cellL_levelGaugeSymbol_le (n j : ℕ) :
    ‖(e₀).cellL e₀ (P.levelGaugeSymbol n j p)‖ ≤ 4 * ((L : ℝ) ^ j)⁻¹ := by
  have := P.neZero_pow (n + 1 - j)
  have h := norm_cellL_boxGradientSymbol_le (s := L ^ (n + 1 - j)) e₀ ((L : ℝ) ^ j) p
  rwa [abs_of_nonneg (by positivity)] at h

/-- **Its derivative on the periodic parts of the fields** is at most `8 L^{-(n+1)}`, for every
level. -/
theorem norm_fderiv_phaseTwist_levelGaugeSymbol_le (hj : j ≤ n + 1) :
    ‖fderiv ℝ (phaseTwist
        (fun b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) ↦ boxPosition _ b.2) (boxPosition _)
        fun p ↦ (e₀).cellL e₀ (P.levelGaugeSymbol n j p)) p u‖ ≤
      8 * ((L : ℝ) ^ (n + 1))⁻¹ * ‖u‖ := by
  have := P.neZero_pow (n + 1 - j)
  have h := norm_fderiv_phaseTwist_boxGradientSymbol_le (s := L ^ (n + 1 - j)) e₀ ((L : ℝ) ^ j) p u
  refine h.trans_eq ?_
  rw [abs_of_nonneg (by positivity), Nat.cast_pow, div_eq_mul_inv, mul_assoc 8, ← mul_inv,
    ← pow_add, Nat.add_sub_cancel' hj]

/-- **The symbol of the curvature** is at most `8`. -/
theorem norm_cellL_curvatureSymbol_le (n : ℕ) :
    ‖(e₀).cellL e₀ (P.curvatureSymbol n p)‖ ≤ 8 :=
  haveI := P.neZero_pow (n + 1)
  norm_cellL_boxCurvatureSymbol_le e₀ p

/-- **Its derivative on the periodic parts of the fields** is at most `16 L^{-(n+1)}`. -/
theorem norm_fderiv_phaseTwist_curvatureSymbol_le (n : ℕ) :
    ‖fderiv ℝ (phaseTwist
        (fun b : (Fin 4 × Fin 4) × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ b.2)
        (fun a : Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) ↦ boxPosition _ a.2)
        fun p ↦ (e₀).cellL e₀ (P.curvatureSymbol n p)) p u‖ ≤
      16 / ((L ^ (n + 1) : ℕ) : ℝ) * ‖u‖ :=
  haveI := P.neZero_pow (n + 1)
  norm_fderiv_phaseTwist_boxCurvatureSymbol_le e₀ p u

end ZeroCouplingSetting

end CoreLean.WilsonLoop
