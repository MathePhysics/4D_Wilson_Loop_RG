module

public import CoreLean.WilsonLoop.Core.FullSeqBlockOperatorOf
public import CoreLean.WilsonLoop.Core.LevelLayerAverageSymbols
public import CoreLean.WilsonLoop.Core.LevelStepOperatorAt
public import CoreLean.WilsonLoop.Core.StepOperatorsWithAnalytic

/-!
# The block term of a level at a configuration near `1`, in a free current

The operator of the first term `(Q G₁(V, c) Q^*)⁻¹ - 𝖺` of Core `eq:unit-form` at a configuration
`V` near `1` and for a free current `c` (Supplement `S-prop:current-terms`(b)), in the coordinates
of the unit lattice of a level.  The case `V = 1` is `levelBlockTermOne`.  The operators to invert
are the real parts of the compressed operators of the pair, so they are invertible where these are
(`PairConcrete.Data.RegInvertible`), which is the case near `(1, 0)`.

## Main definitions

* `ZeroCouplingSetting.levelStepCovarianceAt`: `a_j⁻² (L^j)⁴ Q G₁(V, c) Qᵀ`.
* `ZeroCouplingSetting.levelBlockTermAt`: the operator of the block term.

## Main statements

* `ZeroCouplingSetting.IsRealLevelConfig.isUnit_levelStepOperatorAt`,
  `ZeroCouplingSetting.IsRealLevelConfig.isUnit_levelStepCovarianceAt`.
* `ZeroCouplingSetting.IsRealLevelConfig.reFormL2Operator_unitFormBlockWith_levelUnitDataAt`: the
  operator of the block term is `levelBlockTermAt`.

## References

* Core `def:unit-form`, `eq:unit-form`, `def:landau-operators`(iv); Supplement
  `S-prop:current-terms`(b), (d), `S-eq:g-one-inverse`.
-/

@[expose] public section

open scoped Ring RealInnerProductSpace Topology

noncomputable section

namespace CoreLean

open CompressedInverse ConcretePairing GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages
  PairConcrete SequenceIndex SequenceAverages SequenceOperators WilsonLoop

namespace WilsonLoop.ZeroCouplingSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

section Def

variable (n m j) (hj : j ≤ n) (V : Config N (P.levelSize n m 0))
  (c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))

/-- **The operator `a_j⁻² (L^j)⁴ Q G₁(V, c) Qᵀ`** whose inverse enters the block term (Core
`eq:unit-form`, Supplement `S-prop:current-terms`(b)), on the forms of the unit lattice. -/
def levelStepCovarianceAt :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :=
  ((P.chainScales n m).spacing j ^ 2)⁻¹ • ((L : ℝ) ^ j) ^ 4 •
    (P.levelStepOperatorAt n m j hj V c).averageCovariance (P.levelLayerAverageAt n m j hj V)

/-- **The operator of the block term of Core `eq:unit-form`** at `V` in a free current `c`
(Supplement `S-prop:current-terms`(b)).  The transpose comes from the convention that the operator
of a form acts on its first argument. -/
def levelBlockTermAt :
    Module.End ℝ (LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelFineSize n m j))) :=
  LinearMap.adjoint (P.levelStepCovarianceAt n m j hj V c)⁻¹ʳ - 1

end Def

namespace IsRealLevelConfig

variable {P} {hj : j ≤ n} {V : Config N (P.levelSize n m 0)} (h : P.IsRealLevelConfig hj V)
  {c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
include h

/-- **`G₁(V, c)⁻¹` is invertible on the `𝔤`-valued forms** where the compressed operator is. -/
theorem isUnit_levelStepOperatorAt [ConnectedSpace G.carrier]
    (hR : (P.levelUnitDataAt n m j hj V).pair.RegInvertible h𝔤 (valForm1L2 h𝔤 _ c)) :
    IsUnit (P.levelStepOperatorAt n m j hj V c) :=
  isUnit_of_isUnit_ckern hR.isUnit_stepG1InvWith
    (Function.LeftInverse.injective (projForm1L2_valForm1L2 (hG := h𝔤)))
    (piF1_univ_valForm1L2 (hG := h𝔤)) (h.piF1_stepG1InvWith_levelUnitDataAt c)

/-- `Q(V)` of the pair of the level preserves `𝔤`. -/
theorem preservesLie_qseq_levelUnitDataAt : PreservesLie G (Qseq (P.levelSeq n m j hj)
    (P.levelUnitDataAt n m j hj V).pair.inN (P.levelUnitDataAt n m j hj V).pair.log
      (P.levelUnitDataAt n m j hj V).pair.U ∘ₗ
        (LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
          (Site (P.levelSize n m 0))).toLinearMap) := by
  rw [P.levelUnitDataAt_pair_U n m j hj V]
  exact h.preservesLie_Qseq

/-- **`a_j⁻² (L^j)⁴ Q G₁(V, c) Qᵀ` is invertible** where the compressed operators are. -/
theorem isUnit_levelStepCovarianceAt [ConnectedSpace G.carrier]
    (hR : (P.levelUnitDataAt n m j hj V).pair.RegInvertible h𝔤 (valForm1L2 h𝔤 _ c)) :
    IsUnit (P.levelStepCovarianceAt n m j hj V c) := by
  have hN := h.isUnit_levelStepOperatorAt hR
  have hu := (P.isFull_levelSeq n m j hj).isUnit_smul_comp_comp_adjoint h𝔤
    (d := (P.levelUnitDataAt n m j hj V).pair)
    (Gr := (P.levelStepOperatorAt n m j hj V c)⁻¹ʳ) (Q := P.levelLayerAverageAt n m j hj V)
    h.preservesLie_qseq_levelUnitDataAt
    ((P.levelUnitDataAt n m j hj V).pair.stepG1With_piF1_univ h𝔤 rfl _ _)
    (h.stepG1With_levelUnitDataAt_valForm1L2 hN)
    (P.levelSize_eq_L_mul_cellNum n m j hj) rfl hR.isUnit_qseq_stepG1With_qseqStar
  rw [P.sp_levelSeq n m j hj] at hu
  exact hu

/-- **The operator of the block term** `⟨B, ((Q G₁(V, c) Q^*)⁻¹ - 𝖺) B'⟩` of Core `eq:unit-form` at
a configuration `V` near `1`, in a free current `c` and with the regular gauge parameter
(Supplement `S-prop:current-terms`(b)), where the operators to invert are invertible. -/
theorem reFormL2Operator_unitFormBlockWith_levelUnitDataAt [ConnectedSpace G.carrier]
    (hR : (P.levelUnitDataAt n m j hj V).pair.RegInvertible h𝔤 (valForm1L2 h𝔤 _ c)) :
    reFormL2Operator h𝔤 (unitFormBlockWith (P.levelUnitDataAt n m j hj V)
      (blockOperatorOf h𝔤 (P.levelSeq n m j hj) (P.levelUnitDataAt n m j hj V).pair
        ((P.levelUnitDataAt n m j hj V).pair.stepG1With h𝔤
          ((P.levelUnitDataAt n m j hj V).pair.gaugeParameterReg h𝔤) (valForm1L2 h𝔤 _ c)))) =
      P.levelBlockTermAt n m j hj V c := by
  have hsp := P.sp_levelSeq n m j hj
  have h' := (P.isFull_levelSeq n m j hj).reFormL2Operator_blockOperatorOf h𝔤
    (d := (P.levelUnitDataAt n m j hj V).pair)
    (Gr := (P.levelStepOperatorAt n m j hj V c)⁻¹ʳ) (Q := P.levelLayerAverageAt n m j hj V)
    h.preservesLie_qseq_levelUnitDataAt
    ((P.levelUnitDataAt n m j hj V).pair.stepG1With_piF1_univ h𝔤 rfl _ _)
    (h.stepG1With_levelUnitDataAt_valForm1L2 (h.isUnit_levelStepOperatorAt hR))
    (P.levelSize_eq_L_mul_cellNum n m j hj) rfl
  rw [hsp] at h'
  refine (h' (h.isUnit_levelStepCovarianceAt hR)).trans ?_
  rw [show (P.levelUnitDataAt n m j hj V).pair.aa = 1 from rfl, one_smul]
  rfl

end IsRealLevelConfig

end WilsonLoop.ZeroCouplingSetting

end CoreLean
