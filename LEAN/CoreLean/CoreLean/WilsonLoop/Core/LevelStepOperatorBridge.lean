module

public import CoreLean.WilsonLoop.Core.LevelGaugeParameterBridge
public import CoreLean.WilsonLoop.Core.LevelSecondCorrectionBridge
public import CoreLean.WilsonLoop.Core.LevelStepOperatorOne
public import CoreLean.WilsonLoop.Core.StepOperatorReal

/-!
# The step operator of the pair of a level at the trivial configuration

The operator `G₁(1, c)⁻¹` of the pair of a level (Supplement `S-eq:g-one-inverse`), with the gauge
parameter `φ = (D^*D)ᴰ D^*`, is `ZeroCouplingSetting.levelStepOperatorOne` on the `𝔤`-valued
`1`-forms.  So `G₁(1, c)` is its inverse where it is invertible, in particular near `c = 0`.

## Main statements

* `ZeroCouplingSetting.piF1_stepG1InvWith_levelUnitData_one`: `G₁(1, c)⁻¹`.
* `ZeroCouplingSetting.stepG1With_levelUnitData_one_valForm1L2`: `G₁(1, c)`.

## References

Supplement `S-prop:current-terms`(b), `S-eq:g-one-inverse`; Core `def:landau-operators`(iv).
-/

@[expose] public section

open scoped Ring RealInnerProductSpace

noncomputable section

namespace CoreLean

open CompressedInverse ConcretePairing GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages
  PairConcrete SequenceIndex SequenceAverages SequenceOperators WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- `PairConcrete.Data.piF1_hessianDifference_valForm1L2` at the trivial configuration. -/
theorem PairConcrete.Data.piF1_hessianDifference_valForm1L2_one (hG : G.LieInput) {S : SeqDom}
    {d : Data S N} (hΩ : d.ΩD = Set.univ) (hU : d.U = 1)
    (j A : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    piF1 hG d.ΩD (d.hessianDifferenceWith (d.gaugeParameter hG) (valForm1L2 hG _ j)
        (valForm1L2 hG _ A)) =
      aC S • valForm1L2 hG _ (WilsonLoop.hessianDifference hG 1 j A) := by
  rw [Data.hessianDifferenceWith_gaugeParameter,
    Data.piF1_hessianDifference_valForm1L2 hG hΩ (hU ▸ fun _ _ ↦ one_mem _), hU]

namespace WilsonLoop.ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- `Δ_𝖺(1)` of the pair of a level on the `𝔤`-valued forms, in the operators of the chain (Core
`def:operators`(iv)). -/
theorem piF1_dA_levelUnitData_one (hj : j ≤ n)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    piF1 h𝔤 (P.levelUnitData n m j hj 1).pair.ΩD (DA (P.levelSeq n m j hj) h𝔤
        (P.levelUnitData n m j hj 1).pair (valForm1L2 h𝔤 _ A)) =
      valForm1L2 h𝔤 _ ((((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j) A) := by
  have h := (P.isFull_levelSeq n m j hj).piF1_dA_valForm1L2 h𝔤
    (d := pairData (P.levelSeq n m j hj) P.r 1 0 1) rfl LatticeKappa.isGField_one
    (hasTransportsIn_one Average.logU_one) (preservesLie_Qseq_one h𝔤 _ Average.logU_one) A
  rw [levelUnitData_one_pair]
  refine h.trans (congrArg (fun T : Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site
    (P.levelSize n m 0))) ↦ valForm1L2 h𝔤 (P.levelSize n m 0) (T A)) ?_)
  exact P.compressL2_DeltaA_levelSeq_one n m j hj

/-- **`K(1, c)` of the pair of a level** (Supplement `S-eq:hessian-difference`) is `a₀` times the
real Hessian difference on the `𝔤`-valued forms. -/
theorem piF1_hessianDifferenceWith_levelUnitData_one (hj : j ≤ n)
    (c A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    piF1 h𝔤 (P.levelUnitData n m j hj 1).pair.ΩD
        ((P.levelUnitData n m j hj 1).pair.hessianDifferenceWith
          ((P.levelUnitData n m j hj 1).pair.gaugeParameter h𝔤) (valForm1L2 h𝔤 _ c)
            (valForm1L2 h𝔤 _ A)) =
      aC (P.levelSeq n m j hj) • valForm1L2 h𝔤 _
        (hessianDifference h𝔤 (1 : Config N (P.levelSize n m 0)) c A) := by
  have hΩ : (P.levelUnitData n m j hj 1).pair.ΩD = Set.univ := by
    rw [levelUnitData_one_pair]
    rfl
  have h := Data.piF1_hessianDifference_valForm1L2_one h𝔤 hΩ (P.levelUnitData_one_U n m j hj)
  refine (h c A).trans (congrArg (aC (P.levelSeq n m j hj) • ·) ?_)
  exact congrArg (fun K : LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0)) →ₗ[ℝ]
    Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site (P.levelSize n m 0))) ↦
      valForm1L2 h𝔤 (P.levelSize n m 0) (K c A)) rfl

/-- **`G₁(1, c)⁻¹` of the pair of a level** (Supplement `S-eq:g-one-inverse`) is
`levelStepOperatorOne` on the `𝔤`-valued forms. -/
theorem piF1_stepG1InvWith_levelUnitData_one (hj : j ≤ n)
    (c A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    piF1 h𝔤 (P.levelUnitData n m j hj 1).pair.ΩD
        ((P.levelUnitData n m j hj 1).pair.stepG1InvWith h𝔤
          ((P.levelUnitData n m j hj 1).pair.gaugeParameter h𝔤) (valForm1L2 h𝔤 _ c)
            (valForm1L2 h𝔤 _ A)) =
      valForm1L2 h𝔤 _ (P.levelStepOperatorOne n m j hj c A) := by
  have h₀ := P.piF1_dA_levelUnitData_one hj A
  have h₁ := P.piF1_hessianDifferenceWith_levelUnitData_one hj c A
  have h₂ := P.piF1_deltaPiAt_levelUnitData_one hj c A
  have h₃ := P.piF1_delta2piAt_levelUnitData_one hj c A
  have hU : (P.levelUnitData n m j hj 1).pair.U = 1 := P.levelUnitData_one_U n m j hj
  have hJ : (P.levelUnitData n m j hj 1).pair.J = 0 := by
    rw [levelUnitData_one_pair]
    rfl
  have hΩ : (P.levelUnitData n m j hj 1).pair.ΩD = Set.univ := by
    rw [levelUnitData_one_pair]
    rfl
  have h := Data.piF1_stepG1InvWith_valForm1L2 h𝔤 hΩ (hU ▸ fun _ _ ↦ G.complexified.one_mem)
    (fun A x ↦ Data.gaugeParameter_mem_lieC A x) (by rw [hJ, hU, current_one]) h₀
    (by rw [hJ, sub_zero]; exact h₁) h₂ h₃
  have e : P.levelStepOperatorOne n m j hj c =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹ • P.levelDeltaAOne n m j + a0 (P.levelSeq n m j hj) •
        (hessianDifference h𝔤 (1 : Config N (P.levelSize n m 0)) c - P.levelDeltaPiOne n m j c) -
          P.levelDelta2piOne n m j hj c := by
    rw [levelStepOperatorOne, levelStepDefectOne, P.a0_levelSeq n m j hj, add_sub_assoc]
  exact h.trans (congrArg (fun T : Module.End ℝ (LieSpace.L2 h𝔤 (Fin 4 × Site
    (P.levelSize n m 0))) ↦ valForm1L2 h𝔤 (P.levelSize n m 0) (T A)) e.symm)

/-- **`G₁(1, c)` of the pair of a level** (Core `def:landau-operators`(iv), Supplement
`S-prop:current-terms`(b)) is the inverse of `levelStepOperatorOne` on the `𝔤`-valued forms, where
that operator is invertible. -/
theorem stepG1With_levelUnitData_one_valForm1L2 (hj : j ≤ n)
    {c : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))}
    (hc : IsUnit (P.levelStepOperatorOne n m j hj c))
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    (P.levelUnitData n m j hj 1).pair.stepG1With h𝔤
        ((P.levelUnitData n m j hj 1).pair.gaugeParameter h𝔤) (valForm1L2 h𝔤 _ c)
          (valForm1L2 h𝔤 _ A) =
      valForm1L2 h𝔤 _ ((P.levelStepOperatorOne n m j hj c)⁻¹ʳ A) := by
  have h := P.piF1_stepG1InvWith_levelUnitData_one (m := m) hj c
  have h' := Data.stepG1With_valForm1L2 h𝔤 (d := (P.levelUnitData n m j hj 1).pair)
    (φ := (P.levelUnitData n m j hj 1).pair.gaugeParameter h𝔤) (j := valForm1L2 h𝔤 _ c)
    (T := P.levelStepOperatorOne n m j hj c) (by rw [levelUnitData_one_pair]; rfl)
  exact h' h hc A

end WilsonLoop.ZeroCouplingSetting

end CoreLean
