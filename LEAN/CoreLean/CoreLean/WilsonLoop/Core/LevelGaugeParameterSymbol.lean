module

public import CoreLean.WilsonLoop.Core.LevelLandauSymbols

/-!
# The symbol of the gauge parameter of the Landau gauge of a level

The gauge parameter `λ = G' R Dᵀ` of the level `j` at `U = 1` (Core `def:landau-operators`(i)) has
on the cells of the top lattice the explicit symbol `G'(p) R(p) D(p)^*`, made of the symbols of
`Core/LevelLandauSymbols.lean`.  It is continuous and periodic on the whole torus: the inverses are
those of the operators of a setting of the Landau operators, at every momentum.

## Main definitions

* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelLandauGaugeParameterOne`: the operator `λ`, the
  gauge parameter `landauGaugeParameter` of the level at `U = 1`.
* `CoreLean.WilsonLoop.ZeroCouplingSetting.levelLandauGaugeParameterSymbol`: the symbol of `λ`.

## Main statements

* `continuous_levelLandauGaugeParameterSymbol`, `momentumPeriodic_levelLandauGaugeParameterSymbol`.
* `hasFibreSymbol_levelLandauGaugeParameterOne`: it is the symbol of `λ`.

## References

Core `def:landau-operators`(i), `def:operators`(iii).  Supplement `S-sec:symbols` ("Symbols").
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup SequenceOperators
open scoped TowerAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- **The gauge parameter `λ = G' R Dᵀ` of the Landau gauge** of the level `j` at `U = 1` (Core
`def:landau-operators`(i); `landauGaugeParameter`), in the units of the fine lattice, with the
constraint coefficient `𝖺_j L^{-2j}`.  It is not the gauge parameter `φ = (Dᵀ D)⁻¹ Dᵀ` of
Supplement `S-lem:gauge-parameter`. -/
def levelLandauGaugeParameterOne (n m j : ℕ) :
    LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
      LieSpace.L2 G.lieInput_of_compactSpace (Site (P.levelSize n m 0)) :=
  landauGaugeParameter (P.chainLevelGaugeAction n m 1 0)
    (seqComp (P.chainLevelGaugeAverage n m 1) j) (aseq 1 L j / (L : ℝ) ^ (2 * j))

/-- `λ = G' R Dᵀ` with `G' = Δ'_𝖺(1)⁻¹` (`levelDeltaPOne`) and `R(1)` (`levelROne`). -/
theorem levelLandauGaugeParameterOne_eq (n m j : ℕ) :
    P.levelLandauGaugeParameterOne n m j = Ring.inverse (P.levelDeltaPOne n m j) ∘ₗ
      P.levelROne n m j ∘ₗ (P.chainLevelGaugeAction n m 1 0).adjoint :=
  rfl

/-- **The symbol of the gauge parameter `λ = G' R Dᵀ` of the Landau gauge** of the level `j` at
`U = 1` (Core `def:landau-operators`(i)), in the units of the fine lattice.  It is not that of the
gauge parameter `φ` of Supplement `S-lem:gauge-parameter`. -/
def levelLandauGaugeParameterSymbol (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) →ₗ[ℂ] ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) :=
  Ring.inverse (P.levelDeltaPSymbol n j p) ∘ₗ
    (cellForm (Fin 4 → Fin (L ^ (n + 1)))).landauProjection
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))) (cellForm (Fin 4 → Fin (L ^ (n + 1 - j))))
      (P.levelGaugeSymbol n 0 p) (P.levelGaugeAverageSymbol n j p)
      (aseq 1 L j / (L : ℝ) ^ (2 * j)) ∘ₗ
    (cellForm (Fin 4 → Fin (L ^ (n + 1)))).adjoint
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))) (P.levelGaugeSymbol n 0 p)

theorem momentumPeriodic_levelLandauGaugeParameterSymbol (n j : ℕ) :
    MomentumPeriodic (P.levelLandauGaugeParameterSymbol n j) := fun ℓ hℓ p ↦ by
  simp only [levelLandauGaugeParameterSymbol, P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 p hℓ,
    P.momentumPeriodic_levelGaugeAverageSymbol n j ℓ hℓ p,
    P.momentumPeriodic_levelDeltaPSymbol n j ℓ hℓ p]

variable {n j : ℕ} (hj : j ≤ n + 1)
include hj

/-- **The symbol of the gauge parameter is continuous** on the whole torus. -/
theorem continuous_levelLandauGaugeParameterSymbol :
    Continuous (P.levelLandauGaugeParameterSymbol n j) := by
  have hD := P.continuous_levelGaugeSymbol n 0
  have hM (p) := (P.isLandauGaugeSetting_levelAverageSymbol hj p).isUnit_averageInverseSq
    (P.aseq_div_L_pow_pos j)
  exact ((P.continuous_levelDeltaPSymbol n j).continuousOn.moduleEnd_ringInverse
    fun p _ ↦ P.isUnit_levelDeltaPSymbol hj p).linearMap_comp
      ((hD.continuousOn.realFormLandauProjection
        (P.continuous_levelGaugeAverageSymbol n j).continuousOn
        (fun p _ ↦ P.isUnit_levelDeltaPSymbol hj p) fun p _ ↦ hM p).linearMap_comp
          ((RealForm.continuous_adjoint _ _).comp hD).continuousOn) |> continuousOn_univ.1

/-- **The symbol of the gauge parameter `λ = G' R Dᵀ`** of the level at `U = 1` (Core
`def:landau-operators`(i), Supplement `S-sec:symbols`, "Symbols"). -/
theorem hasFibreSymbol_levelLandauGaugeParameterOne :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extendHom
        (cellForm (Site (P.levelSize n m 0)))
        (P.levelLandauGaugeParameterOne n m j))
      (P.levelLandauGaugeParameterSymbol n j) := by
  set e₀ := LieSpace.realForm G.lieInput_of_compactSpace
  have hDi := Eventually.of_forall (f := atTop) fun m ↦
    P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one (n := n) (m := m) (j := 0)
      (Nat.zero_le _)
  have hPi := Eventually.of_forall (f := atTop) fun m ↦
    (P.isIntertwiningMap_seqComp_chainLevelGaugeAverage_one (m := m) hj).extendHom_translationL2
      e₀ e₀
  have hD := P.hasFibreSymbol_chainLevelGaugeAction_one n 0 (Nat.zero_le _)
  have hR := hD.realFormLandauProjection e₀
    (P.hasFibreSymbol_seqComp_chainLevelGaugeAverage_one n j hj) hDi hPi
    (a := aseq 1 L j / (L : ℝ) ^ (2 * j)) (.of_forall fun m ↦ by
      rw [← RealForm.extend_constraintLaplacian, ← RealForm.extendAlgHom_apply]
      exact (P.isUnit_levelDeltaPOne n m j).map _) (.of_forall fun m ↦ by
      rw [← RealForm.extend_constraintLaplacian, ← RealForm.extend_averageInverseSq,
        ← RealForm.extendAlgHom_apply]
      exact (isSymmetric_constraintLaplacian.isUnit_averageInverseSq
        (P.isUnit_levelDeltaPOne n m j)
        (P.isLandauGaugeSetting_one (m := m) hj).surjective_P).map _)
  have hG := (P.hasFibreSymbol_levelDeltaPOne hj).ringInverse
    (.of_forall fun m ↦ P.isIntertwiningMap_translation_extend_levelDeltaPOne hj m)
    (.of_forall fun m ↦ (P.isUnit_levelDeltaPOne n m j).map (RealForm.extendAlgHom _))
  have hDai := hDi.mono fun _ h ↦ h.realFormAdjoint_translation e₀ e₀
  have hRi := (hDi.and hPi).mono fun _ h ↦ h.1.realFormLandauProjection_translation e₀ h.2
    (aseq 1 L j / (L : ℝ) ^ (2 * j))
  have h := ((hD.realFormAdjoint e₀ e₀ hDi).comp hR hDai).comp hG
    ((hRi.and hDai).mono fun _ h ↦ h.1.comp h.2)
  refine h.mono fun m hm q ↦ ?_
  beta_reduce
  rw [levelLandauGaugeParameterOne_eq,
    RealForm.extendHom_comp _ (cellForm (Site (P.levelSize n m 0))),
    RealForm.extendHom_comp _ (cellForm (Site (P.levelSize n m 0))), RealForm.extendHom_self,
    RealForm.extendHom_self, RealForm.extend_ringInverse, levelROne,
    RealForm.extend_landauProjection (cellForm (Fin 4 × Site (P.levelSize n m 0))) _
      (cellForm (Site (P.levelSize n m j))), ← RealForm.adjoint_extendHom]
  exact hm q

end CoreLean.WilsonLoop.ZeroCouplingSetting
