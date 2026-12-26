module

public import CoreLean.WilsonLoop.Core.FineLiftCritical
public import CoreLean.WilsonLoop.Core.LevelGaugeParameterBridge
public import CoreLean.WilsonLoop.Core.LevelMinimiserBridge
public import CoreLean.WilsonLoop.Core.LevelSecondCorrection
public import CoreLean.WilsonLoop.Core.SecondOrderReal

/-!
# The second correction of a level in terms of the operators of the pair

`Δ^{(2)}_π(1, c) = 𝒫^T Δ^{(2)}(1, c) 𝒫` of the pair of a level (Core `def:landau-operators`(iii))
is, on the `𝔤`-valued forms, the real operator `levelDelta2piOne`: the operators `𝒫`, `H` and
`𝖢^{(2)}(1)` preserve the values in `𝔤`, and the powers of the spacing cancel.

## Main statements

* `PairConcrete.Data.piF1_delta2piAt_valForm1L2`: for the pairs whose operators `𝒫` and
  `H 𝖢^{(2)}` have real forms.
* `ZeroCouplingSetting.piF1_delta2piAt_levelUnitData_one`: at a level.

## References

Core `def:landau-operators`(i)-(iii).  Supplement `S-eq:g-one-inverse`.
-/

@[expose] public section

open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean

open ConcretePairing GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages PairConcrete
  SequenceIndex SequenceAverages SequenceOperators WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **`Δ^{(2)}_π(U, j)` on the `𝔤`-valued forms** (Core `def:landau-operators`(iii)), for a pair
whose `Ω_D` is the whole lattice, at which the inner inverses exist, and whose operators `𝒫` and
`H 𝖢^{(2)}` have the real forms `𝒫_ℝ` and `β`: it is the operator `T` with
`⟪B, T A⟫ = ⟪β(𝒫_ℝ A, 𝒫_ℝ B), j⟫ + ⟪β(𝒫_ℝ B, 𝒫_ℝ A), j⟫`. -/
theorem PairConcrete.Data.piF1_delta2piAt_valForm1L2 (hG : G.LieInput) {S : SeqDom} {d : Data S N}
    (hΩ : d.ΩD = Set.univ) (hd : d.InnerLandauInvertible hG)
    {Pr T : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))}
    {β : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →
      LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →
      LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))}
    (hP : ∀ A, Pcal S hG d (valForm1L2 hG _ A) = valForm1L2 hG _ (Pr A))
    (hβ : ∀ A B, Hpi S hG d (C2 S d.inN d.log d.U (valForm1L2 hG _ A) (valForm1L2 hG _ B)) =
      valForm1L2 hG _ (β A B))
    (j : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))
    (hT : ∀ B A, ⟪B, T A⟫ = ⟪β (Pr A) (Pr B), j⟫ + ⟪β (Pr B) (Pr A), j⟫)
    (A : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    piF1 hG d.ΩD (d.delta2piAt hG (valForm1L2 hG _ j) (valForm1L2 hG _ A)) =
      valForm1L2 hG _ (T A) := by
  rw [hΩ, ← one_smul ℂ (valForm1L2 hG _ (T A))]
  refine piF1_univ_eq_smul_valForm1L2 hG (a0_pos S) fun B ↦ ?_
  change pairForm1 (aC S) _ _ = aC S ^ 4 * 1 * _
  rw [pairForm1_symm, delta2piAt_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    SequenceSymmetry.PcalT_transpose S hG d hd.isUnit_deltaP hd.isUnit_mop, hP, hP, delta2At,
    LinearMap.comp_apply, symOpLinear_apply, PairConcrete.symOp_spec, currentPairing_apply,
    currentPairing_apply]
  simp only [LinearMap.compr₂_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, hβ,
    pairForm1_apply, LieSpace.pair1_valForm1L2, hT]
  push_cast
  ring

omit [NeZero N] in
/-- **`𝒫 = 1 - D λ` on the `𝔤`-valued forms** (Core `def:landau-operators`(iii)) at a configuration
with values in `G`, where `λ_A = G' R D^* A` is `a₀ Λ A`: the powers of the spacing cancel. -/
theorem PairConcrete.Data.Pcal_valForm1L2 (hG : G.LieInput) {S : SeqDom} {d : Data S N}
    {Λ : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)) →ₗ[ℝ]
      LieSpace.L2 hG (Site (SequenceAverages.N0 S))} (hU : LatticeKappa.IsGField G d.U)
    (hΛ : ∀ A, lamL S hG d (valForm1L2 hG _ A) = aC S • valL2 hG _ (Λ A))
    (A : LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S))) :
    Pcal S hG d (valForm1L2 hG _ A) =
      valForm1L2 hG _ (A - covariantDerivative hG 1 d.U (Λ A)) := by
  have ha := (a0_pos S).ne'
  have hD := valForm1L2_covariantDerivative hG hU (a0 S) (Λ A)
  rw [covariantDerivative_ofReal_eq_inv_smul, LinearMap.smul_apply, map_smul] at hD
  change valForm1L2 hG _ A - D0L (aC S) d.U (lamL S hG d (valForm1L2 hG _ A)) = _
  rw [hΛ, map_smul, ← hD, map_sub]
  exact congrArg (valForm1L2 hG _ A - ·) (smul_inv_smul₀ ha _)

namespace WilsonLoop.ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- `𝒫 = 1 - D G' R D^*` of the pair of a level at the trivial configuration is `levelSliceOne` on
the `𝔤`-valued forms (Core `def:landau-operators`(iii)). -/
theorem Pcal_levelUnitData_one_valForm1L2 (hj : j ≤ n)
    (A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Pcal (P.levelSeq n m j hj) h𝔤 (P.levelUnitData n m j hj 1).pair (valForm1L2 h𝔤 _ A) =
      valForm1L2 h𝔤 _ (P.levelSliceOne n m j A) := by
  have h := P.lamL_levelUnitData_one_valForm1L2 (m := m) hj
  rw [levelUnitData_one_pair] at h ⊢
  exact PairConcrete.Data.Pcal_valForm1L2 (S := P.levelSeq n m j hj)
    (d := pairData (P.levelSeq n m j hj) P.r 1 0 1) (Λ := P.levelLandauGaugeParameterOne n m j) h𝔤
    (fun _ _ ↦ one_mem _) h A

/-- `𝖢^{(2)}(1)` of the old sequence of a level preserves the values in `𝔤` (Core
`def:landau-operators`(ii); `PairConcrete.C2_one_mem_lie`). -/
theorem C2_one_levelSeq_mem_lie (hj : j ≤ n)
    (A B : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0)))
    (c : LBond (P.levelSeq n m j hj)) :
    C2 (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU 1 (valForm1L2 h𝔤 _ A)
      (valForm1L2 h𝔤 _ B) c ∈ G.lie := by
  have hn := P.four_mul_hS_add_four_le_nn_chainTorus n m
  have he : 1 ≤ P.e := by have := P.eM₁_le; have := P.K.two_le_eM₁; omega
  have hRM := (P.chainScales n m).two_mul_L_le_mul_pow (R := P.R) (e := P.e)
    (by have := P.twentySeven_le_R; omega) (Nat.le_self_pow (by omega) _)
  exact C2_one_mem_lie h𝔤 G.isClosed_mats (P.levelSeq n m j hj) hn hRM (valForm1L2_apply_mem A)
    (valForm1L2_apply_mem B) c

/-- `H 𝖢^{(2)}` of the pair of a level at the trivial configuration, on the `𝔤`-valued forms (Core
`def:landau-operators`(ii), (iii)). -/
theorem Hpi_C2_levelUnitData_one_valForm1L2 (hj : j ≤ n)
    (A B : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    Hpi (P.levelSeq n m j hj) h𝔤 (P.levelUnitData n m j hj 1).pair
        (C2 (P.levelSeq n m j hj) (P.levelUnitData n m j hj 1).pair.inN
          (P.levelUnitData n m j hj 1).pair.log (P.levelUnitData n m j hj 1).pair.U
          (valForm1L2 h𝔤 _ A) (valForm1L2 h𝔤 _ B)) =
      valForm1L2 h𝔤 _ (P.levelMinimiserOne n m j hj (P.levelSecondOrderAt n m j hj 1 A B)) := by
  have hH := P.Hpi_levelUnitData_one_valL2 (m := m) hj
  rw [levelUnitData_one_pair] at hH ⊢
  rw [levelSecondOrderAt_eq, ← hH]
  exact congrArg _ (valL2_projL2_of_mem (P.C2_one_levelSeq_mem_lie hj A B)).symm

/-- **`Δ^{(2)}_π(1, c)` of the pair of a level** (Core `def:landau-operators`(iii), Supplement
`S-eq:g-one-inverse`) is `levelDelta2piOne` on the `𝔤`-valued forms. -/
theorem piF1_delta2piAt_levelUnitData_one (hj : j ≤ n)
    (c A : LieSpace.L2 G.lieInput_of_compactSpace (Fin 4 × Site (P.levelSize n m 0))) :
    piF1 h𝔤 (P.levelUnitData n m j hj 1).pair.ΩD
        ((P.levelUnitData n m j hj 1).pair.delta2piAt h𝔤 (valForm1L2 h𝔤 _ c)
          (valForm1L2 h𝔤 _ A)) =
      valForm1L2 h𝔤 _ (P.levelDelta2piOne n m j hj c A) := by
  have hd := P.innerLandauInvertible_levelUnitData_one n m j hj
  have hP := P.Pcal_levelUnitData_one_valForm1L2 (m := m) hj
  have hH := P.Hpi_C2_levelUnitData_one_valForm1L2 (m := m) hj
  have hΩ : (P.levelUnitData n m j hj 1).pair.ΩD = Set.univ := by
    rw [levelUnitData_one_pair]
    rfl
  have h := PairConcrete.Data.piF1_delta2piAt_valForm1L2 h𝔤 hΩ hd hP hH c
    (P.inner_levelDelta2piOne hj c) A
  exact h

end WilsonLoop.ZeroCouplingSetting

end CoreLean
