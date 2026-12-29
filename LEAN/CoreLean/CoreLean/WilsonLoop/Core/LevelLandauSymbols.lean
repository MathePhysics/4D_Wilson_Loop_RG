module

public import CoreLean.WilsonLoop.Core.FibreSymbolBlockFormInverse
public import CoreLean.WilsonLoop.Core.LevelDeltaAOneSymbol
public import CoreLean.WilsonLoop.Core.TowerCurvatureSymbol
public import CoreLean.WilsonLoop.Core.TowerStepSymbol

/-!
# The explicit symbols of the Landau operators of a level at `U = 1`

The operators `Δ'_𝖺(1)`, `Δ_𝖺(1)`, `P_j G'² P_jᵀ` and `Q_j Δ_𝖺(1)⁻¹ Q_jᵀ` of the level `j` have as
symbols the same operators of the explicit symbols of the curvature, of the gradient and of the
averages (Supplement `S-sec:symbols`, "Symbols"). `Core/LevelDeltaAOneSymbol.lean` has the symbol of
`Δ_𝖺(1)` for any symbols of the averages; here the symbols are functions which one can
differentiate and bound (`Core/TowerStepSymbol.lean`, `Core/TowerCurvatureSymbol.lean`).

## Main definitions

* `ZeroCouplingSetting.levelDeltaPSymbol`, `ZeroCouplingSetting.levelDeltaASymbol`.

## Main statements

* `ZeroCouplingSetting.isLandauGaugeSetting_levelAverageSymbol`: at every momentum the symbols form
  a setting of the Landau operators.
* `ZeroCouplingSetting.hasFibreSymbol_levelDeltaPOne`,
  `ZeroCouplingSetting.hasFibreSymbol_levelDeltaAOne`,
  `ZeroCouplingSetting.hasFibreSymbol_averageInverseSq_levelDeltaPOne`,
  `ZeroCouplingSetting.hasFibreSymbol_averageCovariance_levelDeltaAOne`.

## References

* Supplement `S-sec:symbols` ("The operators", "Symbols"); Core `def:operators`(ii)–(iv).
-/

@[expose] public section

open Filter

noncomputable section

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting

open GaugeGroup SequenceOperators
open scoped TowerAction LinearMap.ModuleTopology

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

/-- The real form `PiLp 2 (D → 𝔤)` of the `𝔤^c`-valued functions on a cell `D`. -/
local notation "cellForm " D:max =>
  RealForm.piLp (fun _ : D ↦ LieSpace.realForm G.lieInput_of_compactSpace) 2

/-- The complexified Lie algebra `𝔤^c`, the values of the complex fields. -/
local notation "𝔤ᶜ" => G.lieCSubmodule G.lieInput_of_compactSpace

/-- **The symbol of `Δ'_𝖺(1)`** of the level `j`, in the units of the levels. -/
def levelDeltaPSymbol (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ ((Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) :=
  (cellForm (Fin 4 → Fin (L ^ (n + 1)))).constraintLaplacian
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))) (cellForm (Fin 4 → Fin (L ^ (n + 1 - j))))
    (P.levelGaugeSymbol n 0 p) (P.levelGaugeAverageSymbol n j p) (aseq 1 L j / (L : ℝ) ^ (2 * j))

/-- **The symbol of `Δ_𝖺(1)`** of the level `j`, in the units of the levels. -/
def levelDeltaASymbol (n j : ℕ) (p : EuclideanSpace ℝ (Fin 4)) :
    Module.End ℂ (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))) → 𝔤ᶜ) :=
  (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).landauOperator
    (cellForm (Fin 4 → Fin (L ^ (n + 1)))) (cellForm (Fin 4 → Fin (L ^ (n + 1 - j))))
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.hessianSymbol n p)
    (P.levelGaugeSymbol n 0 p) (P.levelAverageSymbol n j p) (P.levelGaugeAverageSymbol n j p)
    (aseq 1 L j / (L : ℝ) ^ (2 * j)) ((L : ℝ) ^ (2 * j))⁻¹

theorem hasFibreSymbol_chainGaugeInvariantHessian_one (n : ℕ) :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.complexChainGaugeInvariantHessian n m 1) (P.hessianSymbol n) := by
  simpa only [complexChainGaugeInvariantHessian, chainGaugeInvariantHessian_one_eq_levelHessian,
    RealForm.extendHom_self] using P.hasFibreSymbol_levelHessian_one n

variable {n j : ℕ} (hj : j ≤ n + 1)
include hj

/-- **At every momentum the explicit symbols form a setting of the Landau operators.** -/
theorem isLandauGaugeSetting_levelAverageSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).IsLandauGaugeSetting
      (cellForm (Fin 4 → Fin (L ^ (n + 1)))) (cellForm (Fin 4 → Fin (L ^ (n + 1 - j))))
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelGaugeSymbol n 0 p)
      (P.hessianSymbol n p) (P.levelAverageSymbol n j p) (P.levelGaugeAverageSymbol n j p)
      (P.levelGaugeSymbol n j p) :=
  P.isLandauGaugeSetting_levelSymbols n j hj (P.hasFibreSymbol_chainGaugeInvariantHessian_one n)
    (P.hasFibreSymbol_seqComp_chainLevelStep_one n j hj)
    (P.hasFibreSymbol_seqComp_chainLevelGaugeAverage_one n j hj) (P.continuous_hessianSymbol n)
    (P.continuous_levelAverageSymbol n j) (P.continuous_levelGaugeAverageSymbol n j)
    (fun _ hℓ p ↦ P.hessianSymbol_add_of_mem_cubicLattice n p hℓ)
    (P.momentumPeriodic_levelAverageSymbol n j) (P.momentumPeriodic_levelGaugeAverageSymbol n j) p

theorem isUnit_levelDeltaPSymbol (p : EuclideanSpace ℝ (Fin 4)) :
    IsUnit (P.levelDeltaPSymbol n j p) :=
  (P.isLandauGaugeSetting_levelAverageSymbol hj p).isUnit_constraintLaplacian
    (P.aseq_div_L_pow_pos j)

theorem isPosDef_levelDeltaASymbol (p : EuclideanSpace ℝ (Fin 4)) :
    (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).IsPosDef (P.levelDeltaASymbol n j p) :=
  (P.isLandauGaugeSetting_levelAverageSymbol hj p).isPosDef_landauOperator
    (P.aseq_div_L_pow_pos j) (inv_pos.2 (P.L_pow_pos _))

omit hj in
theorem momentumPeriodic_levelDeltaPSymbol (n j : ℕ) :
    MomentumPeriodic (P.levelDeltaPSymbol n j) := fun ℓ hℓ p ↦ by
  simp only [levelDeltaPSymbol, P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 p hℓ,
    P.momentumPeriodic_levelGaugeAverageSymbol n j ℓ hℓ p]

omit hj in
theorem momentumPeriodic_levelDeltaASymbol (n j : ℕ) :
    MomentumPeriodic (P.levelDeltaASymbol n j) := fun ℓ hℓ p ↦ by
  simp only [levelDeltaASymbol, P.levelGaugeSymbol_add_of_mem_cubicLattice n 0 p hℓ,
    P.hessianSymbol_add_of_mem_cubicLattice n p hℓ,
    P.momentumPeriodic_levelAverageSymbol n j ℓ hℓ p,
    P.momentumPeriodic_levelGaugeAverageSymbol n j ℓ hℓ p]

omit hj in
theorem continuous_levelDeltaPSymbol (n j : ℕ) : Continuous (P.levelDeltaPSymbol n j) := by
  have hD := P.continuous_levelGaugeSymbol n 0
  have hP := P.continuous_levelGaugeAverageSymbol n j
  exact (((RealForm.continuous_adjoint _ _).comp hD).linearMap_comp hD).add
    ((((RealForm.continuous_adjoint _ _).comp hP).linearMap_comp hP).const_smul
      ((aseq 1 L j / (L : ℝ) ^ (2 * j) : ℝ) : ℂ))

theorem continuous_levelDeltaASymbol : Continuous (P.levelDeltaASymbol n j) :=
  (P.continuous_hessianSymbol n).realFormLandauOperator (P.continuous_levelGaugeSymbol n 0)
    (P.continuous_levelAverageSymbol n j) (P.continuous_levelGaugeAverageSymbol n j)
    (P.isUnit_levelDeltaPSymbol hj) (fun p ↦ (P.isLandauGaugeSetting_levelAverageSymbol hj
      p).isUnit_averageInverseSq (P.aseq_div_L_pow_pos j)) _

theorem continuous_averageInverseSq_levelDeltaPSymbol :
    Continuous fun p ↦ (cellForm (Fin 4 → Fin (L ^ (n + 1)))).averageInverseSq
      (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))) (P.levelDeltaPSymbol n j p)
      (P.levelGaugeAverageSymbol n j p) :=
  continuousOn_univ.1 ((P.continuous_levelDeltaPSymbol n j).continuousOn.realFormAverageInverseSq
    (P.continuous_levelGaugeAverageSymbol n j).continuousOn
      fun p _ ↦ P.isUnit_levelDeltaPSymbol hj p)

theorem continuous_averageCovariance_levelDeltaASymbol :
    Continuous fun p ↦ (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).averageCovariance
      (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelDeltaASymbol n j p)
      (P.levelAverageSymbol n j p) :=
  (P.continuous_levelDeltaASymbol hj).realFormAverageCovariance
    (P.continuous_levelAverageSymbol n j) fun p ↦ (P.isPosDef_levelDeltaASymbol hj p).isUnit

/-! ### The fibres -/

theorem isIntertwiningMap_translation_extend_levelDeltaPOne (m : ℕ) :
    (Representation.translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Site (P.levelSize n m 0))).IsIntertwiningMap
      (Representation.translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Site (P.levelSize n m 0)))
      ((cellForm (Site (P.levelSize n m 0))).extend (P.levelDeltaPOne n m j)) := by
  rw [levelDeltaPOne, RealForm.extend_constraintLaplacian
    (cellForm (Fin 4 × Site (P.levelSize n m 0))) _ (cellForm (Site (P.levelSize n m j)))]
  exact (P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one
    (Nat.zero_le _)).realFormConstraintLaplacian_translation _
    ((P.isIntertwiningMap_seqComp_chainLevelGaugeAverage_one hj).extendHom_translationL2 _ _) _

/-- **The symbol of `Δ'_𝖺(1)`.** -/
theorem hasFibreSymbol_levelDeltaPOne :
    HasFibreSymbol atTop (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Site (P.levelSize n m 0))).extend (P.levelDeltaPOne n m j))
      (P.levelDeltaPSymbol n j) := by
  have h := (P.hasFibreSymbol_chainLevelGaugeAction_one n 0
      (Nat.zero_le _)).realFormConstraintLaplacian
    (LieSpace.realForm G.lieInput_of_compactSpace)
    (P.hasFibreSymbol_seqComp_chainLevelGaugeAverage_one n j hj)
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_complexChainLevelGaugeAction_one
      (Nat.zero_le _))
    (.of_forall fun _ ↦
      (P.isIntertwiningMap_seqComp_chainLevelGaugeAverage_one hj).extendHom_translationL2 _ _)
    (aseq 1 L j / (L : ℝ) ^ (2 * j))
  refine h.mono fun m hm q ↦ ?_
  beta_reduce
  rw [levelDeltaPOne, RealForm.extend_constraintLaplacian
    (cellForm (Fin 4 × Site (P.levelSize n m 0))) _ (cellForm (Site (P.levelSize n m j)))]
  exact hm q

/-- **The symbol of `Δ_𝖺(1)`.** -/
theorem hasFibreSymbol_levelDeltaAOne :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m 0))).extend (P.levelDeltaAOne n m j))
      (P.levelDeltaASymbol n j) :=
  P.hasFibreSymbol_levelDeltaAOne_of_symbols hj (P.hasFibreSymbol_chainGaugeInvariantHessian_one n)
    (P.hasFibreSymbol_seqComp_chainLevelStep_one n j hj)
    (P.hasFibreSymbol_seqComp_chainLevelGaugeAverage_one n j hj)

theorem isIntertwiningMap_translation_extend_averageInverseSq (m : ℕ) :
    (Representation.translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Site (P.levelSize n m j))).IsIntertwiningMap
      (Representation.translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Site (P.levelSize n m j)))
      ((cellForm (Site (P.levelSize n m j))).extend ((P.levelDeltaPOne n m j).averageInverseSq
        (seqComp (P.chainLevelGaugeAverage n m 1) j))) := by
  rw [RealForm.extend_averageInverseSq (cellForm (Site (P.levelSize n m 0)))]
  have hQ := (P.isIntertwiningMap_seqComp_chainLevelGaugeAverage_one
    (m := m) hj).extendHom_translationL2 (LieSpace.realForm G.lieInput_of_compactSpace)
    (LieSpace.realForm G.lieInput_of_compactSpace)
  have hΔ := (P.isIntertwiningMap_translation_extend_levelDeltaPOne hj m).ringInverse
  exact hQ.comp (hΔ.comp (hΔ.comp (hQ.realFormAdjoint_translation _ _)))

theorem isIntertwiningMap_translation_extend_averageCovariance (m : ℕ) :
    (Representation.translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m j))).IsIntertwiningMap
      (Representation.translation ℂ 𝔤ᶜ (Site ((P.chainScales n m).cellNum (n + 1)))
        (Fin 4 × Site (P.levelSize n m j)))
      ((cellForm (Fin 4 × Site (P.levelSize n m j))).extend
        ((P.levelDeltaAOne n m j).averageCovariance (seqComp (P.chainLevelStep n m 1) j))) := by
  rw [RealForm.extend_averageCovariance (cellForm (Fin 4 × Site (P.levelSize n m 0)))]
  have hQ := P.isIntertwiningMap_translation_complexSeqComp_chainLevelStep_one (m := m) hj
  exact hQ.comp ((P.isIntertwiningMap_translation_extend_levelDeltaAOne hj).ringInverse.comp
    (hQ.realFormAdjoint_translation _ _))

/-- **The symbol of `P_j G'(1)² P_jᵀ`.** -/
theorem hasFibreSymbol_averageInverseSq_levelDeltaPOne :
    HasFibreSymbol atTop (fun m ↦ P.towerChart n m j hj) (fun m ↦ P.towerChart n m j hj)
      (fun m ↦ (cellForm (Site (P.levelSize n m j))).extend
        ((P.levelDeltaPOne n m j).averageInverseSq (seqComp (P.chainLevelGaugeAverage n m 1) j)))
      fun p ↦ (cellForm (Fin 4 → Fin (L ^ (n + 1)))).averageInverseSq
        (cellForm (Fin 4 → Fin (L ^ (n + 1 - j)))) (P.levelDeltaPSymbol n j p)
        (P.levelGaugeAverageSymbol n j p) := by
  have h := (P.hasFibreSymbol_levelDeltaPOne hj).realFormAverageInverseSq
    (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
    (P.hasFibreSymbol_seqComp_chainLevelGaugeAverage_one n j hj)
    (.of_forall fun m ↦ P.isIntertwiningMap_translation_extend_levelDeltaPOne hj m)
    (.of_forall fun _ ↦
      (P.isIntertwiningMap_seqComp_chainLevelGaugeAverage_one hj).extendHom_translationL2 _ _)
    (.of_forall fun m ↦ (P.isUnit_levelDeltaPOne n m j).map (RealForm.extendAlgHom _))
  refine h.mono fun m hm q ↦ ?_
  beta_reduce
  rw [RealForm.extend_averageInverseSq (cellForm (Site (P.levelSize n m 0)))]
  exact hm q

/-- **The symbol of `Q_j Δ_𝖺(1)⁻¹ Q_jᵀ`.** -/
theorem hasFibreSymbol_averageCovariance_levelDeltaAOne :
    HasFibreSymbol atTop (fun m ↦ P.towerBondChart n m j hj) (fun m ↦ P.towerBondChart n m j hj)
      (fun m ↦ (cellForm (Fin 4 × Site (P.levelSize n m j))).extend
        ((P.levelDeltaAOne n m j).averageCovariance (seqComp (P.chainLevelStep n m 1) j)))
      fun p ↦ (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1))))).averageCovariance
        (cellForm (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j))))) (P.levelDeltaASymbol n j p)
        (P.levelAverageSymbol n j p) := by
  have h := (P.hasFibreSymbol_levelDeltaAOne hj).realFormAverageCovariance
    (LieSpace.realForm G.lieInput_of_compactSpace) (LieSpace.realForm G.lieInput_of_compactSpace)
    (P.hasFibreSymbol_seqComp_chainLevelStep_one n j hj)
    (.of_forall fun m ↦ P.isIntertwiningMap_translation_extend_levelDeltaAOne hj)
    (.of_forall fun _ ↦ P.isIntertwiningMap_translation_complexSeqComp_chainLevelStep_one hj)
    (.of_forall fun m ↦ (P.isUnit_levelDeltaAOne (m := m) hj).map (RealForm.extendAlgHom _))
  refine h.mono fun m hm q ↦ ?_
  beta_reduce
  rw [RealForm.extend_averageCovariance (cellForm (Fin 4 × Site (P.levelSize n m 0)))]
  exact hm q

end ZeroCouplingSetting

end CoreLean.WilsonLoop
