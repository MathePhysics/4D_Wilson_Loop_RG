module

public import CoreLean.WilsonLoop.Core.BoxStencilSymbol
public import CoreLean.WilsonLoop.Core.TowerFibresAdjoint

/-!
# The symbol of the coarse gauge action at `U = 1`

Supplement `S-sec:symbols`, "Symbols", and `S-prop:top-level`: at `U = 1` the coarse gauge action
`D̄_j(1)` of the level `j` is the gradient of the `0`-forms at the spacing `L^j`
(`chainLevelGaugeAction_one`), and along the chain its fibres, read on the cells
`{0, …, L^{n+1-j} - 1}^4` of the top lattice `T^{(n+1)}` (`towerChart`, `towerBondChart`), are its
explicit symbol (`levelGaugeSymbol`, `hasFibreSymbol_chainLevelGaugeAction_one`):
`(σ(p) w)(μ, t) = L^{-j} (e^{ip_μ [t_μ = L^{n+1-j} - 1]} w(t + e_μ mod L^{n+1-j}) - w(t))`, the
forward difference in the cell with the phase `e^{ip_μ}` where it wraps (`boxGradientSymbol`).
It is injective at the momenta `p ≢ 0` (`levelGaugeSymbol_injective`), so that the Laplacian
`D̄_jᵀ D̄_j` of the level, with the symbol `σ(p)^* σ(p)`
(`hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one`), is invertible there: the propagator of
the cosets off `ℤp`.

## Main definitions

* `ZeroCouplingSetting.levelGaugeSymbol P n j p`: the symbol of `D̄_j(1)` on the cells of
  `T^{(n+1)}`.

## Main statements

* `boxStencilSymbol_unitShift_d0Coeff`: the symbol of the gradient stencil on boxes is
  `boxGradientSymbol`.
* `ZeroCouplingSetting.hasFibreSymbol_chainLevelGaugeAction_one`: `D̄_j(1)` has the fibre symbol
  `levelGaugeSymbol` along the chain.
* `ZeroCouplingSetting.levelGaugeSymbol_injective`: it is injective at `p ≢ 0`.
* `ZeroCouplingSetting.ker_levelGaugeSymbol_zero`: at `p = 0` its kernel is the constants.
* `ZeroCouplingSetting.hasFibreSymbol_adjoint_chainLevelGaugeAction_one`,
  `ZeroCouplingSetting.hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one`: `D̄_j(1)ᵀ` and
  `D̄_j(1)ᵀ D̄_j(1)` have the symbols `σ(p)^*` and `σ(p)^* σ(p)`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Symbols"), `S-prop:top-level`;
  Core `def:differences`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The symbol of the gradient stencil on boxes is the gradient symbol**: the stencil
`λ ↦ a⁻¹ (λ(· + e_μ) - λ)` of the gradient (`unitShift`, `d0Coeff`), read on the fields with one
component, has on the boxes of side `s` the symbol `boxGradientSymbol s a`. -/
theorem boxStencilSymbol_unitShift_d0Coeff {V : Type*} [AddCommGroup V] [Module ℂ V] (s : ℕ)
    [NeZero s] (a : ℝ) (p : EuclideanSpace ℝ (Fin 4)) :
    boxStencilSymbol s Prod.fst (fun (b : Fin 4 × (Fin 4 → Fin s)) μ ↦ (b.2 μ : ℤ)) (unitShift 1)
        (fun r μ i ↦ (a⁻¹ • d0Coeff) r μ i • (LinearMap.id : V →ₗ[ℂ] V)) p ∘ₗ
      LinearMap.funLeft ℂ V Prod.snd = boxGradientSymbol s (a : ℂ) p := by
  refine LinearMap.ext fun w ↦ funext fun b ↦ ?_
  have h0 : (fun μ ↦ (b.2 μ : ℤ)) + unitShift 1 none = fun μ ↦ (b.2 μ : ℤ) := by
    simp [unitShift]
  simp only [LinearMap.comp_apply, boxStencilSymbol_apply, boxGradientSymbol_apply,
    LinearMap.funLeft_apply, Fintype.sum_option, h0, boxDiv_natCast, boxMod_natCast]
  have hite (c : Prop) [Decidable c] (f : V →ₗ[ℂ] V) (v : V) :
      (if c then f else 0) v = if c then f v else 0 := by
    split_ifs <;> rfl
  simp [unitShift, d0Coeff, ← Complex.coe_smul, smul_comm _ (Complex.exp _), sub_eq_neg_add,
    ite_smul, hite, smul_ite, Finset.sum_ite_eq']

namespace ZeroCouplingSetting

open GaugeGroup
open scoped TowerAction

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm" D =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

include P in
/-- The cells of the levels are not empty: `L` is odd. -/
theorem neZero_pow (k : ℕ) : NeZero (L ^ k) :=
  ⟨pow_ne_zero _ P.odd_L.pos.ne'⟩

/-- **The symbol of the coarse gauge action `D̄_j(1)`** (Supplement `S-sec:symbols`, "Symbols"),
on the cells `{0, …, L^{n+1-j} - 1}^4` of the top lattice `T^{(n+1)}` in the level `j`: the
gradient symbol at the spacing `L^j` (`boxGradientSymbol`),
`(σ(p) w)(μ, t) = L^{-j} (e^{ip_μ [t_μ = L^{n+1-j} - 1]} w(t + e_μ mod L^{n+1-j}) - w(t))`. -/
def levelGaugeSymbol (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    ((Fin 4 → Fin (L ^ (n + 1 - j))) → G.lieCSubmodule G.lieInput_of_compactSpace) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → G.lieCSubmodule G.lieInput_of_compactSpace) :=
  haveI := P.neZero_pow (n + 1 - j)
  boxGradientSymbol (L ^ (n + 1 - j)) (((L : ℝ) ^ j : ℝ) : ℂ) p

/-- **The symbol of `D̄_j(1)` is injective at the momenta `p ≢ 0`**
(`boxGradientSymbol_injective`). -/
theorem levelGaugeSymbol_injective (n j : ℕ) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : p ∉ EuclideanSpace.cubicLattice (Fin 4) Real.pi) :
    Function.Injective (P.levelGaugeSymbol n j p) :=
  haveI := P.neZero_pow (n + 1 - j)
  boxGradientSymbol_injective (Complex.ofReal_ne_zero.2 (pow_ne_zero _
    (Nat.cast_ne_zero.2 P.odd_L.pos.ne'))) hp

/-- **At `p = 0` the kernel of the symbol of `D̄_j(1)` is the constants** (Supplement
`S-sec:symbols`, "Cosets"; `ker_boxGradientSymbol_of_mem`): the symbol is injective only off the
periods (`levelGaugeSymbol_injective`), and the conditions on the kernels of a setting of the
Landau operators at `p = 0` hold without injectivity
(`landauKernelConditions_levelSymbols_zero`). -/
theorem ker_levelGaugeSymbol_zero (n j : ℕ) :
    LinearMap.ker (P.levelGaugeSymbol n j 0) =
      LinearMap.range (LinearMap.pi fun _ : Fin 4 → Fin (L ^ (n + 1 - j)) ↦
        (LinearMap.id : G.lieCSubmodule G.lieInput_of_compactSpace →ₗ[ℂ] _)) :=
  haveI := P.neZero_pow (n + 1 - j)
  ker_boxGradientSymbol_of_mem (Complex.ofReal_ne_zero.2 (pow_ne_zero _
    (Nat.cast_ne_zero.2 P.odd_L.pos.ne'))) (zero_mem _)

/-- **The symbol of `D̄_j(1)` is the symbol of the limit kernel of the gradient** of the level
(`kernelSymbol_stencilKernel_eq_boxStencilSymbol`, `boxStencilSymbol_unitShift_d0Coeff`), in the
charts of the cells, whose offsets are `t - (L^{n+1-j} - 1)/2` (`towerChart_isAffineIntChart`),
summed over a finite set of translations off which the kernel vanishes. -/
theorem exists_levelGaugeSymbol_eq_kernelSymbol (n j : ℕ) :
    ∃ S : Finset (Fin 4 → ℤ),
      (∀ k ∉ S, stencilKernel (L ^ (n + 1 - j))
        (fun (t : Fin 4 → Fin (L ^ (n + 1 - j))) μ ↦ blockOffset _ (t μ)) Prod.fst
        (fun (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) μ ↦ blockOffset _ (b.2 μ))
        (unitShift 1) (fun r μ i ↦ (((L : ℝ) ^ j)⁻¹ • d0Coeff) r μ i •
          (LinearMap.id : G.lieCSubmodule G.lieInput_of_compactSpace →ₗ[ℂ] _)) k = 0) ∧
      P.levelGaugeSymbol n j = kernelSymbol S fun k d' (d : Fin 4 → Fin (L ^ (n + 1 - j))) ↦
        stencilKernel (L ^ (n + 1 - j)) (fun t μ ↦ blockOffset _ (t μ)) Prod.fst
          (fun (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) μ ↦ blockOffset _ (b.2 μ))
          (unitShift 1) (fun r μ i ↦ (((L : ℝ) ^ j)⁻¹ • d0Coeff) r μ i •
            (LinearMap.id : G.lieCSubmodule G.lieInput_of_compactSpace →ₗ[ℂ] _)) k d' ((), d) := by
  have := P.neZero_pow (n + 1 - j)
  -- the offsets of the cells are `t - (L^{n+1-j} - 1)/2`
  have ho (t : Fin 4 → Fin (L ^ (n + 1 - j))) (μ : Fin 4) : blockOffset _ (t μ) =
      (t μ : ℤ) + (fun _ ↦ -(((L ^ (n + 1 - j) - 1) / 2 : ℕ) : ℤ)) μ := by
    simp [blockOffset, sub_eq_add_neg]
  obtain ⟨S, hS : ∀ k ∉ S, stencilKernel _ _ _
      (fun (b : Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) μ ↦ blockOffset _ (b.2 μ)) _ _ k = 0⟩ :=
    exists_finset_stencilKernel_eq_zero (NeZero.ne (L ^ (n + 1 - j)))
    (fun (t : Fin 4 → Fin (L ^ (n + 1 - j))) μ ↦ blockOffset _ (t μ)) Prod.fst
    ((Set.finite_range _).subset (Set.range_comp_subset_range Prod.snd
      fun (t : Fin 4 → Fin (L ^ (n + 1 - j))) μ ↦ blockOffset _ (t μ))) (unitShift 1)
    (fun r μ i ↦ (((L : ℝ) ^ j)⁻¹ • d0Coeff) r μ i •
      (LinearMap.id : G.lieCSubmodule G.lieInput_of_compactSpace →ₗ[ℂ] _))
  refine ⟨S, hS, funext fun p ↦ ?_⟩
  rw [kernelSymbol_comp_funLeft_snd, kernelSymbol_stencilKernel_eq_boxStencilSymbol ho _
    (fun b μ ↦ (b.2 μ : ℤ)) (fun b μ ↦ ho b.2 μ) _ _ hS, boxStencilSymbol_unitShift_d0Coeff]
  rfl

/-- **The symbol of `D̄_j(1)` is periodic** modulo `2πℤ^4`
(`exists_levelGaugeSymbol_eq_kernelSymbol`, `kernelSymbol_add_of_mem_cubicLattice`). -/
theorem levelGaugeSymbol_add_of_mem_cubicLattice (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4))
    {ℓ : EuclideanSpace ℝ (Fin 4)} (hℓ : ℓ ∈ EuclideanSpace.cubicLattice (Fin 4) Real.pi) :
    P.levelGaugeSymbol n j (p + ℓ) = P.levelGaugeSymbol n j p := by
  obtain ⟨S, -, hsym⟩ := P.exists_levelGaugeSymbol_eq_kernelSymbol n j
  rw [hsym, kernelSymbol_add_of_mem_cubicLattice _ _ _ hℓ]

/-- **The symbol of `D̄_j(1)` is continuous**, for every topology on the operators on the cells
for which the addition and the scalar multiplication are continuous
(`exists_levelGaugeSymbol_eq_kernelSymbol`, `continuous_kernelSymbol`). -/
theorem continuous_levelGaugeSymbol (n j : ℕ)
    [TopologicalSpace (((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))]
    [ContinuousAdd (((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))]
    [ContinuousSMul ℂ (((Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) →ₗ[ℂ]
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))] :
    Continuous (P.levelGaugeSymbol n j) := by
  obtain ⟨S, -, hsym⟩ := P.exists_levelGaugeSymbol_eq_kernelSymbol n j
  rw [hsym]
  exact continuous_kernelSymbol S _

/-- **The fibres of the coarse gauge action `D̄_j(1)` are its symbol** (Supplement
`S-sec:symbols`, "Symbols": "for `N` larger than the ranges of the local operators the fibre of
each operator at `U = 1` is its infinite-volume symbol"): along the chain, the fibre of the
complex extension of `D̄_j(1)` at the plane wave of a label `q` is eventually `levelGaugeSymbol`
at the momentum of `q`.  `D̄_j(1)` is the gradient of the level (`chainLevelGaugeAction_one`,
`extend_covariantDerivative_one`), a stencil whose limit kernel in the charts of the cells
(`hasLimitKernel_stencilOp`) has the explicit symbol of the gradient on boxes
(`kernelSymbol_stencilKernel_eq_boxStencilSymbol`, `boxStencilSymbol_unitShift_d0Coeff`). -/
theorem hasFibreSymbol_chainLevelGaugeAction_one (n j : ℕ) (hj : j ≤ n + 1) :
    HasFibreSymbol atTop (fun m ↦ P.towerChart n m j hj) (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ P.complexChainLevelGaugeAction n m 1 j) (P.levelGaugeSymbol n j) := by
  have := P.neZero_pow (n + 1 - j)
  simp only [complexChainLevelGaugeAction, P.chainLevelGaugeAction_one hj,
    extend_covariantDerivative_one]
  have hK := P.tendsto_chainScales_cellNum n (n + 1)
  obtain ⟨S, hS, hsym⟩ := P.exists_levelGaugeSymbol_eq_kernelSymbol n j
  rw [hsym]
  exact (hasLimitKernel_stencilOp (ι := Unit) hK (fun m ↦ P.pow_mul_cellNum_eq_levelSize n m j hj)
    (fun m ↦ P.towerChart_isAffineIntChart n m j hj)
    (fun m ↦ P.towerChart_isAffineIntChart n m j hj) _ _).comp_funLeft_snd.hasFibreSymbol hK
    fun k hk ↦ funext₂ fun _ _ ↦ by rw [hS k hk]; rfl

/-- **The fibres of `D̄_j(1)ᵀ` are the adjoint of its symbol** (Supplement `S-sec:symbols`,
"Symbols"): along the chain, the fibre of the complex extension of the transpose of the coarse
gauge action at the plane wave of a label `q` is eventually `σ(p)^*`, the adjoint of
`σ = levelGaugeSymbol` for the extended inner products of the cells (`HasFibreSymbol.adjoint`,
`hasFibreSymbol_chainLevelGaugeAction_one`). -/
theorem hasFibreSymbol_adjoint_chainLevelGaugeAction_one (n j : ℕ) (hj : j ≤ n + 1) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ P.towerChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m j))).extendHom
        (cellForm (Site (P.levelSize n m j))) (P.chainLevelGaugeAction n m 1 j).adjoint)
      fun p ↦ (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))).adjoint
        (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n j p) :=
  (P.hasFibreSymbol_chainLevelGaugeAction_one n j hj).adjoint _ _
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one hj)

/-- **The fibres of the Laplacian `D̄_j(1)ᵀ D̄_j(1)` of the level are `σ(p)^* σ(p)`** (Supplement
`S-sec:symbols`, "Symbols"; the operator `Γ₀(1) = D̄_jᵀ D̄_j + P₀` of the cosets off the coset `ℤp`,
`cosetLevelLaplacian`), `σ = levelGaugeSymbol` (`hasFibreSymbol_adjoint_chainLevelGaugeAction_one`,
`HasFibreSymbol.comp`). -/
theorem hasFibreSymbol_adjoint_comp_chainLevelGaugeAction_one (n j : ℕ) (hj : j ≤ n + 1) :
    HasFibreSymbol atTop (fun m ↦ P.towerChart n m j hj) (fun m ↦ P.towerChart n m j hj)
      (fun m ↦ (cellForm (Site (P.levelSize n m j))).extend
        ((P.chainLevelGaugeAction n m 1 j).adjoint ∘ₗ P.chainLevelGaugeAction n m 1 j))
      fun p ↦ (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))).adjoint
          (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n j p) ∘ₗ
        P.levelGaugeSymbol n j p := by
  simpa only [← RealForm.extendHom_comp, RealForm.extendHom_self,
    complexChainLevelGaugeAction] using (P.hasFibreSymbol_chainLevelGaugeAction_one n j hj).comp
      (P.hasFibreSymbol_adjoint_chainLevelGaugeAction_one n j hj)
      (.of_forall fun _ ↦ P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one hj)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
