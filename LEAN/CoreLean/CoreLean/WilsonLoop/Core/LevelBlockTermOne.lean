module

public import CoreLean.WilsonLoop.Core.LevelStepOperatorBridge

/-!
# The block term of a level at the trivial configuration in a free current

The operator of the first term `(Q G₁(1, c) Q^*)⁻¹ - 𝖺` of Core `eq:unit-form` for a free current
`c` (Supplement `S-prop:current-terms`(b)), in the coordinates of the unit lattice of a level, and
the Bloch vertices in `c` of the operator `Q G₁(1, c) Q^*` to invert in it.

## Main definitions

* `ZeroCouplingSetting.levelStepCovarianceOne`: `a_j⁻² (L^j)⁴ Q G₁(1, c) Qᵀ`.
* `ZeroCouplingSetting.levelBlockTermOne`: the operator of the block term.
* `ZeroCouplingSetting.IsLevelBondFamily`: Bloch vertex families in a fine field of operators on
  the bonds of a level.

## Main statements

* `ZeroCouplingSetting.reFormL2Operator_unitFormBlockWith_levelUnitData_one`: the operator of the
  block term is `levelBlockTermOne`.
* `ZeroCouplingSetting.exists_isLevelBondFamily_levelStepCovarianceOne`: the operator to invert is a
  Bloch vertex family.

## References

Core `def:unit-form`, `eq:unit-form`, `def:landau-operators`(iv); Supplement
`S-prop:current-terms`(b), (d), `S-eq:g-one-inverse`, `S-eq:vertex-symbols`.
-/

@[expose] public section

open Filter Representation
open scoped LinearMap.ModuleTopology Ring

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup PairConcrete
open scoped TowerAction LevelAction

attribute [local instance] AddAction.prodSnd

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace
local notation "𝔤ᶜ" => G.lieCSubmodule h𝔤
local notation "cellForm " D => RealForm.piLp (fun _ : D ↦ LieSpace.realForm h𝔤) 2

/-- **A Bloch vertex family of operators on the bonds of a level** (Supplement `S-sec:symbols`,
"Symbols", `S-eq:vertex-symbols`): the operators are functions of a `𝔤`-valued field on the bonds
of the fine lattice and act on the forms of the unit lattice of the level `j`. -/
abbrev IsLevelBondFamily (n j : ℕ) (hj : j ≤ n)
    (A : ∀ m, (Fin 4 × Site (P.levelSize n m 0) → LieSpace h𝔤) →
      LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)) →L[ℝ]
        LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelFineSize n m j)))
    (s : BlochVertexSymbols (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - 0)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ
      (Fin 4 × (Fin 4 → Fin (L ^ (n + 1 - j)))) 𝔤ᶜ) : Prop :=
  IsBlochVertexFamilyAlong atTop (fun m ↦ P.levelBondChart n m j hj)
    (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
    (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
    (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
    (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
    (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelFineBondRep n m j)
    (fun m ↦ P.levelFineBondRep n m j) (fun m _ ↦ A m) s

variable (n m j) in
/-- **The operator `a_j⁻² (L^j)⁴ Q G₁(1, c) Qᵀ`** whose inverse enters the block term (Core
`eq:unit-form`, Supplement `S-prop:current-terms`(b)), on the forms of the unit lattice. -/
def levelStepCovarianceOne (hj : j ≤ n)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :=
  ((P.chainScales n m).spacing j ^ 2)⁻¹ • ((L : ℝ) ^ j) ^ 4 •
    (P.levelStepOperatorOne n m j hj c).averageCovariance (P.levelLayerAverageAt n m j hj 1)

variable (n m j) in
/-- **The operator of the block term of Core `eq:unit-form`** at the trivial configuration in a free
current `c` (Supplement `S-prop:current-terms`(b)).  The transpose comes from the convention that
the operator of a form acts on its first argument. -/
def levelBlockTermOne (hj : j ≤ n)
    (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :=
  LinearMap.adjoint (P.levelStepCovarianceOne n m j hj c)⁻¹ʳ - 1

/-- At the current `0` the operator to invert is the layer covariance at the trivial
configuration. -/
theorem levelStepCovarianceOne_zero (hj : j ≤ n) :
    P.levelStepCovarianceOne n m j hj 0 = P.levelLayerCovarianceAt n m j hj 1 := by
  have ha := (P.chainScales n m).spacing_pos 0
  have hL := P.L_pow_pos (2 * j)
  let u := (P.levelUnitForm1L2 n m j hj).symm
  let q := seqComp (P.chainLevelStep n m 1) j
  have hc : (P.levelDeltaAOne n m j).averageCovariance (P.levelLayerAverageAt n m j hj 1) =
      (((L : ℝ) ^ (2 * j))⁻¹ * ((L : ℝ) ^ (2 * j))⁻¹) •
        u.toLinearEquiv.conj ((P.levelDeltaAOne n m j).averageCovariance q) := by
    rw [levelLayerAverageAt_one, LinearMap.averageCovariance, LinearMap.averageCovariance]
    refine LinearMap.ext fun f ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearIsometryEquiv.adjoint_smul_comp]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_smul, smul_smul,
      LinearEquiv.conj_apply_apply]
    rfl
  rw [levelStepCovarianceOne, levelStepOperatorOne_zero,
    LinearMap.averageCovariance_smul (inv_ne_zero (pow_ne_zero 2 ha.ne')), hc, smul_smul, smul_smul,
    smul_smul, P.levelLayerCovarianceAt_one n m j hj, P.chainScales_spacing_sq n m j]
  refine congrArg (· • _) ?_
  field_simp
  ring

/-- **The operator of the block term** `⟨B, ((Q G₁(1, c) Q^*)⁻¹ - 𝖺) B'⟩` of Core `eq:unit-form` in
a free current `c` (Supplement `S-prop:current-terms`(b)), where the two operators to invert are
invertible. -/
theorem reFormL2Operator_unitFormBlockWith_levelUnitData_one (hj : j ≤ n)
    {c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (hc : IsUnit (P.levelStepOperatorOne n m j hj c))
    (hc' : IsUnit (P.levelStepCovarianceOne n m j hj c)) :
    reFormL2Operator h𝔤 (unitFormBlockWith (P.levelUnitData n m j hj 1)
      (blockOperatorOf h𝔤 (P.levelSeq n m j hj) (P.levelUnitData n m j hj 1).pair
        ((P.levelUnitData n m j hj 1).pair.stepG1With h𝔤
          ((P.levelUnitData n m j hj 1).pair.gaugeParameter h𝔤) (LieSpace.valForm1L2 h𝔤 _ c)))) =
      P.levelBlockTermOne n m j hj c := by
  have hsp := P.sp_levelSeq n m j hj
  have h := (P.isFull_levelSeq n m j hj).reFormL2Operator_blockOperatorOf h𝔤
    (d := (P.levelUnitData n m j hj 1).pair)
    (Gr := (P.levelStepOperatorOne n m j hj c)⁻¹ʳ) (Q := P.levelLayerAverageAt n m j hj 1)
    (PairConcrete.Data.preservesLie_qseq_of_U_eq_one h𝔤 (P.levelUnitData_one_U n m j hj)
      (by rw [levelUnitData_one_pair]; exact Average.logU_one))
    ((P.levelUnitData n m j hj 1).pair.stepG1With_piF1_univ h𝔤
      (by rw [levelUnitData_one_pair]; rfl) _ _)
    (P.stepG1With_levelUnitData_one_valForm1L2 hj hc) (P.levelSize_eq_L_mul_cellNum n m j hj)
    (by unfold levelLayerAverageAt levelUnitDataAt; rw [Config.cast_one]; rfl)
  rw [hsp] at h
  refine (h hc').trans ?_
  rw [show (P.levelUnitData n m j hj 1).pair.aa = 1 by rw [levelUnitData_one_pair]; rfl, one_smul]
  rfl

/-- **The average `Q(1)` of the old sequence as a constant Bloch vertex family** (Core
`def:operators`(i), Supplement `S-eq:vertex-symbols`). -/
theorem exists_isBlochVertexFamilyAlong_const_levelLayerAverageAt_one (n j : ℕ) (hj : j ≤ n) :
    ∃ s : BlochVertexSymbols _ 𝔤ᶜ _ 𝔤ᶜ _ 𝔤ᶜ,
      IsBlochVertexFamilyAlong atTop (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ P.levelBondChart n m j hj) (fun m ↦ P.towerBondChart n m 0 (Nat.zero_le _))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelSize n m 0)))
        (fun m ↦ cellForm (Fin 4 × Site (P.levelFineSize n m j)))
        (fun m ↦ RealForm.pi fun _ : Fin 4 × Site (P.levelSize n m 0) ↦ LieSpace.realForm h𝔤)
        (fun m ↦ P.towerFieldRep n m 0) (fun m ↦ P.levelBondRep n m (.id _) 0)
        (fun m ↦ P.levelFineBondRep n m j)
        (fun m _ _ ↦ LinearMap.toContinuousLinearMap (P.levelLayerAverageAt n m j hj 1)) s := by
  obtain ⟨q, hqc, hqp, _, hq⟩ :=
    P.exists_hasFibreSymbol_surjective_levelLayerAverageAt_one n j hj
  refine ⟨.const q, IsBlochVertexFamilyOn.const
    (C := fun m _ ↦ LinearMap.toContinuousLinearMap (P.levelLayerAverageAt n m j hj 1))
    ?_ ?_ ?_ (fun m _ ↦ ?_) ?_⟩
  · exact fun m ↦ RealForm.isComplexification_translation _ _ _
  · exact fun m ↦ isComplexification_bondTranslationRep _ _
  · exact fun m ↦ isComplexification_bondTranslationRep _ _
  · exact P.isIntertwiningMap_levelLayerAverageAt_one hj
  · exact hq.isTorusSymbolAlong_of_continuousOn hqp {0} hqc.continuousOn

/-- **The operator to invert in the block term is a Bloch vertex family** (Supplement
`S-prop:current-terms`(d)). -/
theorem exists_isLevelBondFamily_levelStepCovarianceOne (n j : ℕ) (hj : j ≤ n) :
    ∃ s, P.IsLevelBondFamily n j hj (fun m c ↦ LinearMap.toContinuousLinearMap
      (P.levelStepCovarianceOne n m j hj (WithLp.toLp 2 c))) s := by
  obtain ⟨_, hq⟩ := P.exists_isBlochVertexFamilyAlong_const_levelLayerAverageAt_one n j hj
  obtain ⟨_, hg⟩ := P.exists_isBondBondFamily_ringInverse_levelStepOperatorOne n j hj
  obtain ⟨a, ha⟩ : ∃ a, ∀ m, (P.chainScales n m).spacing j = a :=
    ⟨_, fun m ↦ P.chainScales_spacing_eq n m 0 j⟩
  have h := ((hq.comp (hg.comp hq.adjoint)).const_smul (((L : ℝ) ^ j) ^ 4)).const_smul (a ^ 2)⁻¹
  refine ⟨_, cast (congrArg (P.IsLevelBondFamily n j hj · _) (funext₂ fun m c ↦ ?_)) h⟩
  rw [levelStepCovarianceOne, ha m, map_smul, map_smul, LinearMap.averageCovariance]
  rfl

end CoreLean.WilsonLoop.ZeroCouplingSetting
