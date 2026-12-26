module

public import CoreLean.WilsonLoop.Core.LevelOneLoopLandau
public import CoreLean.WilsonLoop.Core.LevelStepOperatorAt

/-!
# The Landau operators of a level at the background, in the units of the level

The operators `λ`, `𝒫 = 1 - D λ` and `Δ_𝖺` of the old sequence of a level `j` are defined at every
configuration of the fine lattice, through the averages `Q(U)`, `Q'(U)` of the sequence.  Along the
background `U(B)` of the top lattice, for `B` near `0`, the averages are the composites of the steps
of the levels, so that these operators are those of the families of the level
(`unitGradientFamily`, `unitGaugeAverageFamily`, …), whose first orders in `B` have uniform one-loop
bounds (`exists_eventually_isOneLoopLandauData`; Supplement `S-prop:current-terms`(d)).

## Main statements

* `Lattices.SeqDom.IsFull.bondAverageL2_eq_compressForm1L2`: the average of the `1`-forms of a full
  sequence is the compression of the composite linear part of the averages.
* `ZeroCouplingSetting.eventually_isRealLevelConfig_chainLandauConfig`: the background is a real
  configuration of the levels.
* `ZeroCouplingSetting.IsRealLevelConfig.toContinuousLinearMap_levelPcalAt_towerConfig`: `𝒫` at the
  background in the units of the level.

## References

* Supplement `S-prop:current-terms`(d); Core `def:operators`(i), (iii),
  `def:landau-operators`(i), (iii).
-/

@[expose] public section

open Filter ContinuousLinearMap Representation
open scoped Topology

noncomputable section

namespace CoreLean

open GaugeGroup GaugeGroup.LieSpace MultiscaleAverages SequenceIndex SequenceAverages
  SequenceOperators WilsonLoop

/-- **The average `L^{2p} Q(U)` of a full sequence is the compression of the composite linear part
of the averages of the levels** (Core `def:operators`(i), `eq:composite-linear-part`), at every
configuration. -/
theorem Lattices.SeqDom.IsFull.bondAverageL2_eq_compressForm1L2 {N : ℕ} [NeZero N]
    {G : GaugeGroup N} {S : Lattices.SeqDom} {p : ℕ} (h : S.IsFull p) (hG : G.LieInput)
    {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
    {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
    (U : Config N (SequenceAverages.N0 S)) :
    h.bondAverageL2 hG inN log U = compressForm1L2 hG
      ((((2 * hS S + 1 : ℕ) : ℂ) ^ (2 * p) •
        Qcomp (hS S) S.mT S.k inN log U p).restrictScalars ℝ) := by
  rw [bondAverageL2, layerAverageL2, h.Qseq_eq, LinearMap.comp_assoc,
    compressL2_restrictScalars_funLeft_comp, ← L_eq, ← Nat.cast_pow, ← Nat.cast_pow,
    ← Complex.ofReal_natCast, compressForm1L2_restrictScalars_ofReal_smul]
  refine congrArg (_ • ·) (LinearMap.ext fun f ↦ ?_)
  exact (h.lbondL2 hG).apply_symm_apply _

namespace WilsonLoop.ZeroCouplingSetting

open scoped TowerAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᵣ" => LieSpace.realForm h𝔤

/-- **The background is a real configuration of the levels** for `B` near `0` (Core
`thm:landau-operators`(iv)). -/
theorem eventually_isRealLevelConfig_chainLandauConfig [ConnectedSpace G.carrier] :
    ∀ᶠ P in regime G L, ∀ n, ∀ᶠ m in atTop, ∀ (j : ℕ) (hj : j ≤ n), ∀ᶠ B in 𝓝 0,
      P.IsRealLevelConfig hj (P.towerConfig n m (P.chainLandauConfig n m B)) := by
  filter_upwards [eventually_isRealLevelConfig_expField, eventually_analyticAt_chainLogField,
    eventually_chainLogField_zero, eventually_towerConfig_chainLandauConfig_eq_expField]
    with P h hA h0 hid n
  filter_upwards [hid n] with m hm j hj
  have ht : Tendsto (P.chainLogField n m) (𝓝 0) (𝓝 0) := by
    simpa [h0 n m] using (hA n m).continuousAt.tendsto
  filter_upwards [hm, ht.eventually (h n m j hj)] with B hB hr
  exact hB ▸ hr

/-- The averages `L^{2j} Q'` of a level at the background are the composites of the coarse gauge
averages of the chain. -/
theorem IsRealLevelConfig.smul_levelSiteAverageAt_towerConfig {hj : j ≤ n}
    {U : Config N (P.chainScales n m).size} (h : P.IsRealLevelConfig hj (P.towerConfig n m U)) :
    (L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj (P.towerConfig n m U) =
      seqComp (P.chainLevelGaugeAverage n m U) j :=
  (P.isFull_levelSeq n m j hj).siteAverageL2_eq_seqComp h𝔤 fun _ hi _ hl y ↦
    h.hasTransportsIn.qpStep_mem_lie h𝔤 (P.isFull_levelSeq n m j hj) hi hl y

section Families

variable {hj : j ≤ n} {B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) →
  LieSpace G.lieInput_of_compactSpace}

/-- **The gauge parameter `λ = G' R Dᵀ` of a level at the background, in the units of the level**
(Core `def:landau-operators`(i)). -/
theorem IsRealLevelConfig.landauGaugeParameterL_unitGradientFamily
    (h : P.IsRealLevelConfig hj (P.towerConfig n m (P.chainLandauConfig n m B))) :
    landauGaugeParameterL (P.unitGradientFamily n m j B) (P.unitGaugeAverageFamily n m j B) 1 =
      ((L : ℝ) ^ j)⁻¹ • LinearMap.toContinuousLinearMap
        (P.levelGaugeParameterAt n m j hj (P.towerConfig n m (P.chainLandauConfig n m B))) := by
  have hr : (L : ℝ) ^ j ≠ 0 := (P.L_pow_pos j).ne'
  have ha : 0 < aseq 1 L j := aseq_pos one_pos L j
  have hc : √(aseq 1 L j) ^ 2 = ((L : ℝ) ^ j) ^ 2 * (aseq 1 L j / (L : ℝ) ^ (2 * j)) := by
    rw [Real.sq_sqrt ha.le, ← pow_mul, mul_comm j 2, mul_div_cancel₀ _ (P.L_pow_pos _).ne']
  refine (landauGaugeParameterL_smul_smul (𝕜 := ℝ) _ _ hr (Real.sqrt_pos.2 ha).ne' hc).trans ?_
  refine congrArg (((L : ℝ) ^ j)⁻¹ • ·) (ContinuousLinearMap.coe_injective ?_)
  rw [LinearMap.coe_toContinuousLinearMap, levelGaugeParameterAt, landauGaugeParameter,
    h.smul_levelSiteAverageAt_towerConfig, landauGaugeParameterL, toLinearMap_comp,
    toLinearMap_comp, coe_landauProjectionL, coe_ringInverse, coe_constraintLaplacianL,
    ← adjoint_toLinearMap, ← chainLevelGaugeAction_zero]
  rfl

/-- **The operator `𝒫 = 1 - D λ` of a level at the background, in the units of the level** (Core
`def:landau-operators`(iii)). -/
theorem IsRealLevelConfig.toContinuousLinearMap_levelPcalAt
    (h : P.IsRealLevelConfig hj (P.towerConfig n m (P.chainLandauConfig n m B))) :
    LinearMap.toContinuousLinearMap
        (P.levelPcalAt n m j hj (P.towerConfig n m (P.chainLandauConfig n m B))) =
      .id ℝ _ - P.unitGradientFamily n m j B ∘L
        landauGaugeParameterL (P.unitGradientFamily n m j B)
          (P.unitGaugeAverageFamily n m j B) 1 := by
  rw [h.landauGaugeParameterL_unitGradientFamily, h.levelPcalAt_eq_id_sub, unitGradientFamily,
    ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_smul,
    inv_mul_cancel₀ (P.L_pow_pos j).ne', one_smul, configFamily, chainLevelGaugeAction_zero]
  rfl

/-- The averages `L^{2j} Q` of a level, read on the lattice of the level, are the composites of the
steps of the chain where these compose (`seqComp_levelStep`). -/
theorem smul_levelLayerAverageAt_towerConfig {U : Config N (P.chainScales n m).size}
    (hU : seqComp (P.chainLevelStep n m U) j = compressForm1L2 h𝔤
      ((((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) ^ (2 * j) •
        Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
          (Average.InBall P.r) Average.logU (P.towerConfig n m U) j).restrictScalars ℝ)) :
    (L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj (P.towerConfig n m U) =
      (P.levelUnitForm1L2 n m j hj).symm.toLinearEquiv.toLinearMap ∘ₗ
        seqComp (P.chainLevelStep n m U) j := by
  have h := ((P.isFull_levelSeq n m j hj).bondAverageL2_eq_compressForm1L2 h𝔤 _).trans hU.symm
  rw [P.levelLayerAverageAt_eq hj]
  exact LinearMap.ext fun f ↦ (map_smul (P.levelUnitForm1L2 n m j hj).symm _ _).symm.trans
    (congrArg (P.levelUnitForm1L2 n m j hj).symm (LinearMap.congr_fun h f))

/-- **The operator `Δ_𝖺 = 𝐇 + D R Dᵀ + b QᵀQ` of a level at the background, in the units of the
level** (Core `def:operators`(iv)): it is the operator of the families of the level
(`exists_eventually_isOneLoopLandauData`). -/
theorem IsRealLevelConfig.landauOperatorL_unitFamilies
    (h : P.IsRealLevelConfig hj (P.towerConfig n m (P.chainLandauConfig n m B)))
    (hU : seqComp (P.chainLevelStep n m (P.chainLandauConfig n m B)) j = compressForm1L2 h𝔤
      ((((2 * (P.chainScales n m).blockRadius + 1 : ℕ) : ℂ) ^ (2 * j) •
        Qcomp (P.chainScales n m).blockRadius (P.chainScales n m).mT (P.chainScales n m).k
          (Average.InBall P.r) Average.logU
            (P.towerConfig n m (P.chainLandauConfig n m B)) j).restrictScalars ℝ)) :
    landauOperatorL (adjoint (P.unitCurvatureFamily n m j B) ∘L P.unitCurvatureFamily n m j B +
        P.unitDefectFamily n m j B) (P.unitGradientFamily n m j B) (P.levelAverageFamily n m j B)
        (P.unitGaugeAverageFamily n m j B) 1 1 =
      ((L : ℝ) ^ j) ^ 2 • LinearMap.toContinuousLinearMap
        (landauOperator (levelHessian h𝔤 (P.towerConfig n m (P.chainLandauConfig n m B)))
          (covariantDerivative h𝔤 1 (P.towerConfig n m (P.chainLandauConfig n m B)))
          ((L : ℝ) ^ (2 * j) • P.levelLayerAverageAt n m j hj
            (P.towerConfig n m (P.chainLandauConfig n m B)))
          ((L : ℝ) ^ (2 * j) • P.levelSiteAverageAt n m j hj
            (P.towerConfig n m (P.chainLandauConfig n m B)))
          (aseq 1 L j / (L : ℝ) ^ (2 * j)) (1 / (L : ℝ) ^ (2 * j))) := by
  have hr : (L : ℝ) ^ j ≠ 0 := (P.L_pow_pos j).ne'
  have ha : 0 < aseq 1 L j := aseq_pos one_pos L j
  have hc : √(aseq 1 L j) ^ 2 = ((L : ℝ) ^ j) ^ 2 * (aseq 1 L j / (L : ℝ) ^ (2 * j)) := by
    rw [Real.sq_sqrt ha.le, ← pow_mul, mul_comm j 2, mul_div_cancel₀ _ (P.L_pow_pos _).ne']
  rw [P.adjoint_unitCurvatureFamily_comp_self_add]
  refine (landauOperatorL_smul_smul (𝕜 := ℝ) _ _ _ _ hr (Real.sqrt_pos.2 ha).ne' hc).trans ?_
  refine congrArg (fun T : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →L[ℝ]
    LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) ↦ ((L : ℝ) ^ j) ^ 2 • T)
    (ContinuousLinearMap.coe_injective ?_)
  rw [coe_landauOperatorL, LinearMap.coe_toContinuousLinearMap,
    h.smul_levelSiteAverageAt_towerConfig, P.smul_levelLayerAverageAt_towerConfig hU,
    ← chainLevelGaugeAction_zero, landauOperator, landauOperator,
    LinearIsometryEquiv.adjoint_comp_self_comp, ← pow_mul, mul_comm j 2, one_div]
  rfl

end Families

end WilsonLoop.ZeroCouplingSetting

end CoreLean
