module

public import CoreLean.WilsonLoop.Core.LandauOperatorPositive
public import CoreLean.WilsonLoop.Core.LevelLinearSetting

/-!
# The operators of a level at `U = 1` on the tori of the chain

The operators `Δ'_𝖺(1)`, `R(1)`, `Δ_𝖺(1)` of Core `def:operators` and the block operator
`(Q G_1 Q^*)⁻¹ - 𝖺` of Core `eq:unit-form`, written in the operators of the chain at `U = 1` and in
the units of the levels, in which `a₀ = 1` and `a_i = L^i`.  That they are the operators of the old
sequence of the level is proved in `Core/LevelOperatorsChainOne.lean`.

## Main definitions

* `ZeroCouplingSetting.levelDeltaPOne`, `ZeroCouplingSetting.levelROne`,
  `ZeroCouplingSetting.levelDeltaAOne`, `ZeroCouplingSetting.levelBlockOperatorOne`: the operators
  `D̄_0ᵀD̄_0 + 𝖺_j L^{-2j} P̃ᵀP̃`, `1 - G'P̃ᵀ(P̃G'²P̃ᵀ)⁻¹P̃G'`,
  `h + D̄_0 R D̄_0ᵀ + L^{-2j} Q̃ᵀQ̃` and `(Q̃ Δ⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` of the chain at `U = 1` in the
  units of the levels, with `Q̃ = Q̃_{j-1}(1) ⋯ Q̃_0(1)` and `P̃ = P̃_{j-1}(1) ⋯ P̃_0(1)`; the
  first three are the abstract operators `constraintLaplacian`, `landauProjection` and
  `landauOperator` of these maps (`Core/LandauOperatorPositive.lean`).

## Main statements

* `ZeroCouplingSetting.towerConfig_one`: the configuration `1` read on `T^{(0)}` is `1`.

## References

* Core `def:operators`, `eq:unit-form`; Supplement `S-sec:symbols` ("The operators").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup SequenceOperators MultiscaleAverages
open scoped _root_.CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The Lie input of the compact group. -/
local notation "hG" => G.lieInput_of_compactSpace

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The configuration `1` of the fine lattice of the chain is `1` on `T^{(0)}`.** -/
@[simp]
theorem towerConfig_one (n m : ℕ) : P.towerConfig n m 1 = 1 :=
  Config.cast_one _

/-- **`Δ'_𝖺(1) = D̄_0ᵀD̄_0 + 𝖺_j L^{-2j} P̃ᵀP̃` of the level `j` in the units of the levels** (Core
`def:operators`(ii)) in the operators of the chain at `U = 1`, with `𝖺 = 1`, the coarse gauge
action `D̄_0(1)` of the level `0` and the composite `P̃ = P̃_{j-1}(1) ⋯ P̃_0(1)` of the coarse gauge
averages, `D̄_0ᵀD̄_0` being the Laplacian `chainLaplacianOne`: `a₀⁻²` times it is `Δ'_𝖺(1)`
(`compressL2_DeltaP_levelSeq_one`). -/
def levelDeltaPOne (n m j : ℕ) : Module.End ℝ (LieSpace.L2 hG (Site (P.levelSize n m 0))) :=
  constraintLaplacian (P.chainLevelGaugeAction n m 1 0) (seqComp (P.chainLevelGaugeAverage n m 1) j)
    (aseq 1 L j / (L : ℝ) ^ (2 * j))

/-- **`R(1) = 1 - G'P̃ᵀ(P̃G'²P̃ᵀ)⁻¹P̃G'` of the level `j`** (Core `def:operators`(iii)) in the
operators of the chain at `U = 1`, with `G' = Δ'_𝖺(1)⁻¹` in the units of the levels
(`levelDeltaPOne`); `R` does not depend on the units
(`LinearMap.ringInverse_smul_comp_adjoint_comp_ringInverse_averageInverseSq_smul`). -/
def levelROne (n m j : ℕ) : Module.End ℝ (LieSpace.L2 hG (Site (P.levelSize n m 0))) :=
  landauProjection (P.chainLevelGaugeAction n m 1 0) (seqComp (P.chainLevelGaugeAverage n m 1) j)
    (aseq 1 L j / (L : ℝ) ^ (2 * j))

/-- **`Δ_𝖺(1) = h(1) + D̄_0 R(1) D̄_0ᵀ + L^{-2j} Q̃ᵀQ̃` of the level `j` in the units of the
levels** (Core `def:operators`(iv)) in the operators of the chain at `U = 1`, with `𝖺 = 1`, the
gauge invariant Hessian `h(1) = 𝐇(1)`, `R(1)` (`levelROne`) and the composite
`Q̃ = Q̃_{j-1}(1) ⋯ Q̃_0(1)` of the steps: `a₀⁻²` times it is `Δ_𝖺(1)`
(`compressL2_DeltaA_levelSeq_one`). -/
def levelDeltaAOne (n m j : ℕ) :
    Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (P.levelSize n m 0))) :=
  landauOperator (P.chainGaugeInvariantHessian n m 1) (P.chainLevelGaugeAction n m 1 0)
    (seqComp (P.chainLevelStep n m 1) j) (seqComp (P.chainLevelGaugeAverage n m 1) j)
    (aseq 1 L j / (L : ℝ) ^ (2 * j)) ((L : ℝ) ^ (2 * j))⁻¹

/-- **The block operator `(Q̃ Δ_𝖺(1)⁻¹ Q̃ᵀ)⁻¹ - L^{-2j}` of the level `j` in the units of the
levels** (Core `eq:unit-form`; `LinearMap.blockFormInverse`) in the operators of the chain at
`U = 1`, on the bonds of `T^{(j)}`, with `Δ_𝖺(1)` the operator `levelDeltaAOne` and
`Q̃ = Q̃_{j-1}(1) ⋯ Q̃_0(1)`:
`a₀⁻²` times it is `(Q G_1 Q^*)⁻¹ - 𝖺`
(`compressL2_blockOperator_levelUnitData_one_eq_levelBlockOperatorOne`). -/
def levelBlockOperatorOne (n m j : ℕ) :
    Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (P.levelSize n m j))) :=
  LinearMap.blockFormInverse (P.levelDeltaAOne n m j) (seqComp (P.chainLevelStep n m 1) j) -
    ((L : ℝ) ^ (2 * j))⁻¹ • LinearMap.id

end ZeroCouplingSetting

end CoreLean.WilsonLoop
