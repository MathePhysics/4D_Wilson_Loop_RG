module

public import CoreLean.WilsonLoop.Core.TowerPropagatorSymbol
public import CoreLean.WilsonLoop.Core.VertexCalculus
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormRangeProj

/-!
# The symbol of the projection of the cosets onto the gauge directions at `U = 1`

Supplement `S-sec:symbols` ("Cosets", "Symbols") and `S-prop:top-level` (a): the projection of the
cosets of the level `j` onto the gauge directions, `Q(1) = D̄_j(1) Γ₀(1)⁻¹ D̄_j(1)ᵀ`
(`cosetLevelRangeProj`), has along the chain the symbol `σ(p) (σ(p)^* σ(p))⁻¹ σ(p)^*` at the plane
waves `ψ_{q'}`, `q' ∉ ℤq`, `σ` the symbol of `D̄_j(1)` (`levelGaugeSymbol`): the fibres of a
composite of operators commuting with the translations are the composites of the fibres
(`IsTorusSymbolAlong.blochFibre_comp`), with the symbol of the propagator `Γ₀(1)⁻¹`
(`isTorusSymbolAlong_blochFibre_extend_ringInverse_cosetLevelLaplacian_one`).  It is idempotent
and self-adjoint for the extended inner product of the cells, and at `p ≢ 0` onto the range of
`σ(p)` (`RealForm.rangeProj`): the orthogonal projection onto that range, so that `P_T = 1 - Q(1)`
is the orthogonal projection of `S-prop:top-level` (a) onto the transverse fields.

## Main definitions

* `ZeroCouplingSetting.levelRangeProjSymbol P n j p`: `σ(p) (σ(p)^* σ(p))⁻¹ σ(p)^*`.

## Main statements

* `ZeroCouplingSetting.levelRangeProjSymbol_comp_self`,
  `ZeroCouplingSetting.adjoint_levelRangeProjSymbol`,
  `ZeroCouplingSetting.range_levelRangeProjSymbol`: it is an orthogonal projection, onto the range
  of `σ(p)` off the periods.
* `ZeroCouplingSetting.isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one`: it is the
  symbol of `Q(1)` along the chain.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("Cosets", "Symbols"),
  `S-prop:top-level`.
-/

@[expose] public section

open Filter Representation AddAction

noncomputable section

namespace CoreLean.WilsonLoop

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

/-- **The symbol of the projection of the cosets onto the gauge directions**:
`σ(p) (σ(p)^* σ(p))⁻¹ σ(p)^*`, `σ` the symbol of `D̄_j(1)` (`levelGaugeSymbol`), the orthogonal
projection onto the range of `σ(p)` for the extended inner product of the cells
(`RealForm.rangeProj`). -/
def levelRangeProjSymbol (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ) :=
  (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))).rangeProj
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n j p)

/-- **The symbol of `Q(1)` is idempotent** (`RealForm.rangeProj_comp_self`). -/
theorem levelRangeProjSymbol_comp_self (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    P.levelRangeProjSymbol n j p ∘ₗ P.levelRangeProjSymbol n j p =
      P.levelRangeProjSymbol n j p :=
  RealForm.rangeProj_comp_self _ _ _

/-- **The symbol of `Q(1)` is self-adjoint** for the extended inner product of the cells
(`RealForm.adjoint_rangeProj`). -/
@[simp]
theorem adjoint_levelRangeProjSymbol (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelRangeProjSymbol n j p) =
      P.levelRangeProjSymbol n j p :=
  RealForm.adjoint_rangeProj _ _ _

/-- **Off the periods the symbol of `Q(1)` is onto the range of `σ(p)`**: `σ(p)^* σ(p)` is
invertible there (`isUnit_levelLaplacianSymbol`, `RealForm.range_rangeProj`). -/
theorem range_levelRangeProjSymbol (n j : ℕ) {p : EuclideanSpace ℝ (Fin 4)}
    (hp : 0 < momentumDist p) :
    LinearMap.range (P.levelRangeProjSymbol n j p) = LinearMap.range (P.levelGaugeSymbol n j p) :=
  RealForm.range_rangeProj _ _ (P.isUnit_levelLaplacianSymbol n j hp)

open scoped LinearMap.ModuleTopology in
/-- **The symbol of `Q(1)`** (Supplement `S-sec:symbols`, "Cosets" and "Symbols";
`S-prop:top-level` (a)): along the chain, the fibre of the complex extension of
`Q(1) = D̄_j(1) Γ₀(1)⁻¹ D̄_j(1)ᵀ` at the label `q` (`cosetLevelRangeProj`), at the plane wave of a
label `q' ∉ ℤq`, is eventually `σ(p') (σ(p')^* σ(p'))⁻¹ σ(p')^*` at the momentum `p'` of `q'`: the
composite of the symbols of `D̄_j(1)`, of the propagator
(`isTorusSymbolAlong_blochFibre_extend_ringInverse_cosetLevelLaplacian_one`) and of `D̄_j(1)ᵀ`
(`IsTorusSymbolAlong.blochFibre_comp`). -/
theorem isTorusSymbolAlong_blochFibre_extend_cosetLevelRangeProj_one (n j : ℕ) (hj : j ≤ n + 1)
    [TopologicalSpace (Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))]
    [IsModuleTopology ℂ (Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))) → 𝔤ᶜ))] :
    IsTorusSymbolAlong atTop (fun m ↦ (P.chainScales n m).cellNum (n + 1)) {0}
      (fun m q' q ↦ blochFibre (P.towerBondChart n m j hj) (P.towerBondChart n m j hj)
        (planeWave q') ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
          (P.cosetLevelRangeProj n m (AddMonoidHom.id _) (planeWave q) 1 j)))
      fun p' _ ↦ P.levelRangeProjSymbol n j p' := by
  -- the symbols of `D̄_j(1)`, `Γ₀(1)⁻¹` and `D̄_j(1)ᵀ`
  have hD := (P.hasFibreSymbol_chainLevelGaugeAction_one n j hj).isTorusSymbolAlong
    (fun ℓ hℓ p ↦ P.levelGaugeSymbol_add_of_mem_cubicLattice n j p hℓ)
    (P.continuous_levelGaugeSymbol n j).continuousOn
  have hDa := (P.hasFibreSymbol_adjoint_chainLevelGaugeAction_one n j hj).isTorusSymbolAlong
    (fun ℓ hℓ p ↦ by simp only [P.levelGaugeSymbol_add_of_mem_cubicLattice n j p hℓ])
    (P.continuous_adjoint_levelGaugeSymbol n j).continuousOn
  have hΓ := P.isTorusSymbolAlong_blochFibre_extend_ringInverse_cosetLevelLaplacian_one n j hj
  -- they commute with the translations
  have hΓi (m : ℕ) (q : Site ((P.chainScales n m).cellNum (n + 1))) :=
    ((isComplexification_siteTranslationRep _ _).isIntertwiningMap_extend
      (isIntertwiningMap_cosetLevelLaplacian_one (P := P) (AddMonoidHom.id _) (planeWave q)
        hj).ringInverse)
  have h₁ := hΓ.blochFibre_comp_of_isIntertwiningMap (.of_forall hΓi) hD
  have h₂ := hDa.blochFibre_comp_of_isIntertwiningMap (.of_forall fun m _ ↦
    P.isIntertwiningMap_translation_complexAdjointChainLevelGaugeAction_one hj (m := m)) h₁
  refine (h₂.mono (S' := {0}) (by decide)).congr (fun m q' q ↦ ?_) fun p' p ↦ ?_
  · simp only [cosetLevelRangeProj, ← RealForm.extendHom_self, complexChainLevelGaugeAction,
      ← RealForm.extendHom_comp, LinearMap.comp_assoc]
  · simp only [levelRangeProjSymbol, RealForm.rangeProj,
      levelLaplacianSymbol, LinearMap.comp_assoc]

end ZeroCouplingSetting

end CoreLean.WilsonLoop
