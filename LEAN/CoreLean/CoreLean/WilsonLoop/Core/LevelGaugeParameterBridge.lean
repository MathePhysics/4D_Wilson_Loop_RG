module

public import CoreLean.WilsonLoop.Core.CurrentOperatorsBridge
public import CoreLean.WilsonLoop.Core.LevelLandauGaugeParameter
public import CoreLean.WilsonLoop.Core.LevelLandauInvertible

/-!
# The regular insertions of a level in terms of the operators of the pair

At the trivial configuration the gauge parameter `λ_A = G' R D^* A` of the pair of a level is, on
the `𝔤`-valued forms, `a₀` times the one in the units of the fine lattice
(`levelLandauGaugeParameterOne`).  So `Δ'_π(1, c)` of the pair is `a₀` times
`levelDeltaPiOne`.

## Main statements

* `ZeroCouplingSetting.lamL_levelUnitData_one_valForm1L2`: the gauge parameter.
* `ZeroCouplingSetting.piF1_deltaPiAt_levelUnitData_one`: `Δ'_π(1, c)`.

## References

Core `def:operators`(ii), (iii), `def:landau-operators`(i).  Supplement `S-eq:g-one-inverse`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages PairConcrete SequenceAverages
  SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- **`λ_A = G' R D^* A` of the pair of a level at the trivial configuration** (Core
`def:landau-operators`(i)) is `a₀` times `levelLandauGaugeParameterOne` on the `𝔤`-valued forms. -/
theorem lamL_levelUnitData_one_valForm1L2 (hj : j ≤ n)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    lamL (P.levelSeq n m j hj) h𝔤 (P.levelUnitData n m j hj 1).pair
        (LieSpace.valForm1L2 h𝔤 _ A) =
      aC (P.levelSeq n m j hj) •
        LieSpace.valL2 h𝔤 _ (P.levelLandauGaugeParameterOne n m j A) := by
  have ha := (a0_pos (P.levelSeq n m j hj)).ne'
  have hU : LatticeKappa.IsGField G (1 : Config N (SequenceAverages.N0 (P.levelSeq n m j hj))) :=
    fun _ _ ↦ one_mem _
  have hG : compressL2 h𝔤 ((Gp (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU 1 1
      Set.univ).restrictScalars ℝ) =
      a0 (P.levelSeq n m j hj) ^ 2 • Ring.inverse (P.levelDeltaPOne n m j) := by
    rw [compressL2_Gp h𝔤 hU (hasTransportsIn_one Average.logU_one),
      P.compressL2_DeltaP_levelSeq_one n m j hj, a0_levelSeq]
    refine (Ring.inverse_smul (inv_ne_zero (pow_ne_zero 2
      ((P.chainScales n m).spacing_pos 0).ne')) (P.levelDeltaPOne n m j)).trans ?_
    rw [inv_inv]
  rw [levelUnitData_one_pair]
  have hD := valL2_covariantDivergence h𝔤 hU (a0 (P.levelSeq n m j hj)) A
  rw [covariantDivergence_ofReal_eq_inv_smul] at hD
  change Gp (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU 1 1 Set.univ
    (Rs (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU 1 1 Set.univ
      (Ds1L (a0 (P.levelSeq n m j hj) : ℂ) 1 (LieSpace.valForm1L2 h𝔤 _ A))) = _
  rw [← hD]
  have hR := valL2_compressL2_of_mapsTo (hG := h𝔤) (T := (Rs (P.levelSeq n m j hj) h𝔤
    (Average.InBall P.r) Average.logU 1 1 Set.univ).restrictScalars ℝ)
    fun f k ↦ preservesLie_Rs h𝔤 hU (hasTransportsIn_one Average.logU_one) 1
      (fun i _ ↦ valL2_apply_mem f i) k trivial
  have hG' := valL2_compressL2_of_mapsTo (hG := h𝔤) (T := (Gp (P.levelSeq n m j hj) h𝔤
    (Average.InBall P.r) Average.logU 1 1 Set.univ).restrictScalars ℝ)
    fun f k ↦ preservesLie_Gp h𝔤 hU (hasTransportsIn_one Average.logU_one) 1
      (fun i _ ↦ valL2_apply_mem f i) k trivial
  refine (congrArg _ (hR _).symm).trans ((hG' _).symm.trans ?_)
  rw [hG, P.compressL2_Rs_levelSeq_one n m j hj]
  refine (congrArg (LieSpace.valL2 h𝔤 _) ?_).trans
    (map_smul (LieSpace.valL2 h𝔤 (Site (P.levelSize n m 0))) (a0 (P.levelSeq n m j hj))
      (P.levelLandauGaugeParameterOne n m j A))
  change a0 (P.levelSeq n m j hj) ^ 2 • Ring.inverse (P.levelDeltaPOne n m j)
    (P.levelROne n m j ((a0 (P.levelSeq n m j hj))⁻¹ • (covariantDerivative h𝔤 1
      (1 : Config N (P.levelSize n m 0))).adjoint A)) = _
  rw [map_smul, map_smul, smul_smul, pow_two, mul_assoc, mul_inv_cancel₀ ha, mul_one,
    P.covariantDerivative_one_eq_chainLevelGaugeAction, levelLandauGaugeParameterOne_eq]
  rfl

/-- **`Δ'_π(1, c)` of the pair of a level** (Core `def:landau-operators`(i), Supplement
`S-eq:g-one-inverse`) is `a₀` times `levelDeltaPiOne` on the `𝔤`-valued forms. -/
theorem piF1_deltaPiAt_levelUnitData_one (hj : j ≤ n)
    (c A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    piF1 h𝔤 (P.levelUnitData n m j hj 1).pair.ΩD
        ((P.levelUnitData n m j hj 1).pair.deltaPiAt h𝔤 (LieSpace.valForm1L2 h𝔤 _ c)
          (LieSpace.valForm1L2 h𝔤 _ A)) =
      aC (P.levelSeq n m j hj) • LieSpace.valForm1L2 h𝔤 _
        (P.levelDeltaPiOne n m j c A) := by
  have hΛ := P.lamL_levelUnitData_one_valForm1L2 (m := m) hj
  rw [levelUnitData_one_pair] at hΛ ⊢
  exact PairConcrete.Data.piF1_deltaPiAt_valForm1L2 (S := P.levelSeq n m j hj)
    (d := pairData (P.levelSeq n m j hj) P.r 1 0 1)
    (Λ := P.levelLandauGaugeParameterOne n m j) h𝔤 rfl (fun _ _ ↦ one_mem _) hΛ c A

end CoreLean.WilsonLoop.ZeroCouplingSetting
