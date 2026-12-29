module

public import CoreLean.WilsonLoop.Core.LevelCurrentTermBridge
public import CoreLean.WilsonLoop.Core.LevelGammaCurrentOne
public import CoreLean.WilsonLoop.Core.RegularGaugeParameterOne

/-!
# The step operator in a free current as the sum of the three terms

`Γ̃^{(j)}(1, c)` (`levelRegularGamma`), the operator of the form of the step at the trivial
configuration and a free current (Supplement `S-prop:current-terms`(b), `S-eq:step-form`), is
`levelGammaOne` for `c` near `0`, where the two operators to invert are invertible: the sum of the
three terms of Core `eq:unit-form`, each written with the operators of the level at `U = 1`.

## Main statements

* `ZeroCouplingSetting.levelRegularGamma_eq_levelGammaOne`,
  `ZeroCouplingSetting.eventually_levelRegularGamma_eq_levelGammaOne`.

## References

Core `def:unit-form`, `eq:unit-form`, `def:unit-walks`(iii); Supplement `S-prop:current-terms`(b),
(d), `S-eq:step-form`.
-/

@[expose] public section

open Filter Representation Topology
open scoped LinearMap.ModuleTopology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup PairConcrete Lattices MultiscaleAverages SequenceIndex SequenceOperators

/-- **The operator of the form of the unit lattice for operators `Bop`, `H₁` and a current `j`**
(Core `def:unit-form`(ii), `eq:unit-form`): the symmetric part of the sum of the operators of the
three terms (`UnitFormData.reFormL2Operator_unitForm` at the operators of the pair). -/
theorem UnitFormData.reFormL2Operator_unitFormWith {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)
    {L m : ℕ} [NeZero (L * m)] (d : UnitFormData N L m)
    (Bop : Module.End ℂ (LBond d.S → Matrix (Fin N) (Fin N) ℂ))
    (H₁ : (LBond d.S → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] Form1 N (SequenceAverages.N0 d.S))
    (j : Form1 N (SequenceAverages.N0 d.S)) :
    reFormL2Operator hG (unitFormWith d Bop H₁ j) = (2 : ℝ)⁻¹ •
      ((reFormL2Operator hG (unitFormBlockWith d Bop) -
          (2 : ℝ) • reFormL2Operator hG (unitFormCurrentWith d H₁ j) +
            reFormL2Operator hG (unitGaugeForm L d.config d.gaugeSites)) +
        (reFormL2Operator hG (unitFormBlockWith d Bop) -
          (2 : ℝ) • reFormL2Operator hG (unitFormCurrentWith d H₁ j) +
            reFormL2Operator hG (unitGaugeForm L d.config d.gaugeSites)).adjoint) := by
  have h2 (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) :
      reFormL2Operator hG ((2 : ℂ) • β) = (2 : ℝ) • reFormL2Operator hG β := by
    rw [← reFormL2Operator_ofReal_smul, Complex.ofReal_ofNat]
  have h2' (β : LinearMap.BilinForm ℂ (Form1 N (L * m))) :
      reFormL2Operator hG ((2 : ℂ)⁻¹ • β) = (2 : ℝ)⁻¹ • reFormL2Operator hG β := by
    rw [← reFormL2Operator_ofReal_smul, Complex.ofReal_inv, Complex.ofReal_ofNat]
  rw [unitFormWith, h2', reFormL2Operator_add, reFormL2Operator_flip, unitFormSumWith,
    reFormL2Operator_add, reFormL2Operator_sub, h2]

namespace ZeroCouplingSetting

open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L)

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- **The operator of the form of the step at a free current** (Supplement `S-eq:step-form`), where
the two operators to invert are invertible: the symmetric part of `levelUnitFormOne`. -/
theorem reFormL2Operator_levelRegularForm {n m j : ℕ} (hj : j ≤ n) {c : P.LevelCurrents n m j hj}
    (hc : IsUnit (P.levelStepOperatorOne n m j hj c))
    (hc' : IsUnit (P.levelStepCovarianceOne n m j hj c)) :
    reFormL2Operator h𝔤 (P.levelRegularForm n m j hj c) =
      (2 : ℝ)⁻¹ • (P.levelUnitFormOne n m j hj c + (P.levelUnitFormOne n m j hj c).adjoint) := by
  have hφ := PairConcrete.Data.gaugeParameterReg_eq_gaugeParameter_of_U_eq_one
    G.lieInput_of_compactSpace (d := (P.levelUnitData n m j hj 1).pair)
    (P.levelUnitData_one_U n m j hj) rfl
  have hB : reFormL2Operator h𝔤 (unitFormBlockWith (P.levelUnitData n m j hj 1)
      (blockOperatorOf h𝔤 (P.levelUnitData n m j hj 1).S (P.levelUnitData n m j hj 1).pair
        ((P.levelUnitData n m j hj 1).pair.stepG1With h𝔤
          ((P.levelUnitData n m j hj 1).pair.gaugeParameter h𝔤) (P.levelCurrentForm n m j hj c)))) =
      P.levelBlockTermOne n m j hj c :=
    P.reFormL2Operator_unitFormBlockWith_levelUnitData_one hj hc hc'
  have hC : reFormL2Operator h𝔤 (unitFormCurrentWith (P.levelUnitData n m j hj 1)
      ((P.levelUnitData n m j hj 1).pair.stepH1 h𝔤 (P.levelUnitData n m j hj 1).J)
        (P.levelCurrentForm n m j hj c)) = P.levelCurrentTermOne n m j hj c :=
    P.reFormL2Operator_unitFormCurrentWith_levelUnitData_one hj c
  have hG : reFormL2Operator h𝔤 (unitGaugeForm (P.chainScales n m).L
      (P.levelUnitData n m j hj 1).config (P.levelUnitData n m j hj 1).gaugeSites) =
      P.levelReFormOperatorAt unitFormGauge n m j hj 1 := by
    rw [levelReFormOperatorAt_def, levelUnitDataAt, Config.cast_one, unitFormGauge]
  have hM : _ = P.levelUnitFormOne n m j hj c :=
    congrArg₂ (· + ·) (congrArg₂ (· - ·) hB (congrArg ((2 : ℝ) • ·) hC)) hG
  rw [levelRegularForm, hφ]
  refine (UnitFormData.reFormL2Operator_unitFormWith h𝔤 (P.levelUnitData n m j hj 1) _ _ _).trans ?_
  exact congrArg (fun M ↦ (2 : ℝ)⁻¹ • (M + LinearMap.adjoint M)) hM

/-- **`Γ̃^{(j)}(1, c)` is `levelGammaOne`** where the two operators to invert are invertible
(Supplement `S-prop:current-terms`(b)). -/
theorem levelRegularGamma_eq_levelGammaOne {n m j : ℕ} (hj : j ≤ n) {c : P.LevelCurrents n m j hj}
    (hc : IsUnit (P.levelStepOperatorOne n m j hj c))
    (hc' : IsUnit (P.levelStepCovarianceOne n m j hj c)) :
    P.levelRegularGamma n m j hj c = P.levelGammaOne n m j hj c := by
  rw [levelRegularGamma, levelStarFormOperator, UnitFormData.starFormOperator,
    P.reFormL2Operator_levelRegularForm hj hc hc']
  have hC : P.levelStarProjAt n m j hj 1 = lieFormProj h𝔤 (P.levelUnitData n m j hj 1).proj
      (P.levelSets n m j hj).starBonds := by
    rw [levelStarProjAt_def, levelUnitDataAt, Config.cast_one]
  have hΓ : P.levelGammaOne n m j hj c = (P.levelStarProjAt n m j hj 1).adjoint ∘ₗ
      ((2 : ℝ)⁻¹ • (P.levelUnitFormOne n m j hj c + (P.levelUnitFormOne n m j hj c).adjoint)) ∘ₗ
        P.levelStarProjAt n m j hj 1 := rfl
  rw [hΓ, hC]
  rfl

/-- Invertibility is an open condition along a family of class `C²`. -/
private theorem eventually_isUnit_of_contDiffAt {Z V : Type*} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {A : Z → Module.End ℝ V}
    (hA : ContDiffAt ℝ 2 (fun z ↦ LinearMap.toContinuousLinearMap (A z)) 0) (h₀ : IsUnit (A 0)) :
    ∀ᶠ z in 𝓝 0, IsUnit (A z) := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  filter_upwards [hA.continuousAt.eventually_mem (Units.isOpen.mem_nhds
    (h₀.map (Module.End.toContinuousLinearMap V)))] with z hz
  exact IsUnit.map (Module.End.toContinuousLinearMap V).symm hz

/-- **Near the current `0`, `Γ̃^{(j)}(1, c)` is `levelGammaOne`** (Supplement
`S-prop:current-terms`(b)), on the large tori: the two operators to invert are invertible at `0`. -/
theorem eventually_levelRegularGamma_eq_levelGammaOne (n j : ℕ) (hj : j ≤ n) :
    ∀ᶠ m in atTop, ∀ᶠ c in 𝓝 (0 : Fin 4 × Site (P.levelSize n m 0) →
        LieSpace G.lieInput_of_compactSpace),
      P.levelRegularGamma n m j hj (WithLp.toLp 2 c) =
        P.levelGammaOne n m j hj (WithLp.toLp 2 c) := by
  obtain ⟨_, h₁, -⟩ := P.exists_isBondBondFamily_levelStepOperatorOne n j hj
  obtain ⟨_, h₂⟩ := P.exists_isLevelBondFamily_levelStepCovarianceOne n j hj
  filter_upwards [h₁.contDiffAt, h₂.contDiffAt] with m h₁ h₂
  have e₁ := eventually_isUnit_of_contDiffAt (h₁ 0) (by
    rw [WithLp.toLp_zero]
    exact P.isUnit_levelStepOperatorOne_zero hj)
  have e₂ := eventually_isUnit_of_contDiffAt (h₂ 0) (by
    rw [WithLp.toLp_zero, levelStepCovarianceOne_zero]
    exact P.isUnit_levelLayerCovarianceAt_one n m j hj)
  filter_upwards [e₁, e₂] with c hc hc'
  exact P.levelRegularGamma_eq_levelGammaOne hj hc hc'

end ZeroCouplingSetting

end CoreLean.WilsonLoop
