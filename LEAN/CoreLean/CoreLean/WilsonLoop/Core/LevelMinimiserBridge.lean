module

public import CoreLean.WilsonLoop.Core.FullSeqBlockFormOne
public import CoreLean.WilsonLoop.Core.LevelLandauInvertible
public import CoreLean.WilsonLoop.Core.LevelMinimiserOne
public import CoreLean.WilsonLoop.Core.LevelOperatorsChainOne
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimiserConj

/-!
# The operator `H` of a level in terms of the operators of the pair

At the trivial configuration the operator `H = G_π Q^* (Q G_π Q^*)⁻¹` of the pair of a level (Core
`def:landau-operators`(ii)) is, on the `𝔤`-valued functions, the real constrained minimiser
`levelMinimiserOne`: the powers of the spacing in `G_π` and `Q^*` cancel.

## Main statements

* `GaugeGroup.LieSpace.compressL2_Hop_piFun`: the real compression of upstream's `Hop`.
* `PairConcrete.Data.Hpi_valL2_one`: the operator `H` of a pair at `U = 1`.
* `ZeroCouplingSetting.Hpi_levelUnitData_one_valL2`: `H` at the level.

## References

Core `def:operators`(i), (iv), `def:landau-operators`(ii).
-/

@[expose] public section

open scoped Ring

noncomputable section

namespace CoreLean

open CompressedInverse GaugeGroup GaugeGroup.LieSpace Lattices MultiscaleAverages PairConcrete
  SequenceIndex SequenceAverages SequenceOperators WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "curryF" n => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

namespace GaugeGroup.LieSpace

variable (hG : G.LieInput) {ι κ : Type*} [Finite ι] [Finite κ]
  {T : Module.End ℂ (ι → Matrix (Fin N) (Fin N) ℂ)}
  {Q : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (κ → Matrix (Fin N) (Fin N) ℂ)}
  {Qs : (κ → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (ι → Matrix (Fin N) (Fin N) ℂ)}

omit [NeZero N] [Finite ι] [Finite κ] in
/-- **The real compression of a complex linear map which preserves `𝔤` is its restriction.** -/
theorem valL2_compressL2_restrictScalars
    {T : (ι → Matrix (Fin N) (Fin N) ℂ) →ₗ[ℂ] (κ → Matrix (Fin N) (Fin N) ℂ)}
    (hT : PreservesLie G T) (f : LieSpace.L2 hG ι) :
    valL2 hG κ (compressL2 hG (T.restrictScalars ℝ) f) = T (valL2 hG ι f) :=
  valL2_compressL2_of_mapsTo (T := T.restrictScalars ℝ)
    (fun f k ↦ hT (fun i _ ↦ valL2_apply_mem f i) k trivial) f

omit [NeZero N] in
/-- `H = G Q^* (Q G Q^*)⁻¹` (`CompressedInverse.Hop`) preserves `𝔤`, for `G = cinv π T` and maps
`T`, `Q`, `Q^*` preserving `𝔤`. -/
theorem preservesLie_Hop_piFun (hT : PreservesLie G T) (hQ : PreservesLie G Q)
    (hQs : PreservesLie G Qs) :
    PreservesLie G (Hop (piFun hG κ) (cinv (piFun hG ι) T) Q Qs) := by
  have hGp := hT.cinv_piFun hG
  have hM : PreservesLie G (Q ∘ₗ cinv (piFun hG ι) T ∘ₗ Qs) := hQ.comp (hGp.comp hQs)
  exact hGp.comp (hQs.comp (hM.cinv_piFun hG))

omit [NeZero N] in
/-- **The real compression of `H = G Q^* (Q G Q^*)⁻¹`** (`CompressedInverse.Hop`) for `G = cinv π T`
and maps `T`, `Q`, `Q^*` preserving `𝔤`: the same composite of the real compressions; the real form
of `compressLieC_Hop_piFun`. -/
theorem compressL2_Hop_piFun (hT : PreservesLie G T) (hQ : PreservesLie G Q)
    (hQs : PreservesLie G Qs) :
    compressL2 hG ((Hop (piFun hG κ) (cinv (piFun hG ι) T) Q Qs).restrictScalars ℝ) =
      (compressL2 hG (T.restrictScalars ℝ))⁻¹ʳ ∘ₗ compressL2 hG (Qs.restrictScalars ℝ) ∘ₗ
        (compressL2 hG (Q.restrictScalars ℝ) ∘ₗ (compressL2 hG (T.restrictScalars ℝ))⁻¹ʳ ∘ₗ
          compressL2 hG (Qs.restrictScalars ℝ))⁻¹ʳ := by
  have hGp := hT.cinv_piFun hG
  have h₁ : PreservesLie G (cinv (piFun hG ι) T ∘ₗ Qs) := hGp.comp hQs
  have hM : PreservesLie G (Q ∘ₗ cinv (piFun hG ι) T ∘ₗ Qs) := hQ.comp h₁
  have h₂ : PreservesLie G (Qs ∘ₗ cinv (piFun hG κ) (Q ∘ₗ cinv (piFun hG ι) T ∘ₗ Qs)) :=
    hQs.comp (hM.cinv_piFun hG)
  rw [Hop, compressL2_restrictScalars_comp hG _ h₂,
    compressL2_restrictScalars_comp hG _ (hM.cinv_piFun hG), compressL2_cinv_piFun hG hM,
    compressL2_restrictScalars_comp hG _ h₁, compressL2_restrictScalars_comp hG _ hQs,
    compressL2_cinv_piFun hG hT]

end GaugeGroup.LieSpace

/-- **The operator `H = G_π Q^* (Q G_π Q^*)⁻¹` at `U = 1` and the current `0`** (Core
`def:landau-operators`(ii)), on the `𝔤`-valued functions, in the real compressions of `Δ_𝖺`, `Q` and
`Q^*`. -/
theorem PairConcrete.Data.Hpi_valL2_one (hG : G.LieInput) {S : SeqDom} {d : Data S N}
    (hU : d.U = 1) (hJ : d.J = 0) (hΩ : d.ΩD = Set.univ) (hlog : d.log 1 = 0)
    (B : LieSpace.L2 hG (LBond S)) :
    let A := compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
      (DeltaA S hG d.inN d.log 1 d.aa Set.univ (aC_ne S))).restrictScalars ℝ)
    let Q := compressL2 hG ((Qseq S d.inN d.log 1 ∘ₗ
      (curryF (SequenceAverages.N0 S)).toLinearMap).restrictScalars ℝ)
    let Qs := compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ
      QseqStar S d.inN d.log 1).restrictScalars ℝ)
    Hpi S hG d (valL2 hG _ B) = valForm1L2 hG _ ((A⁻¹ʳ ∘ₗ Qs ∘ₗ (Q ∘ₗ A⁻¹ʳ ∘ₗ Qs)⁻¹ʳ) B) := by
  intro A Q Qs
  have hA := preservesLie_DeltaA_one hG S (inN := d.inN) hlog d.aa (aC_ne S)
  have hQ := preservesLie_Qseq_one hG S (inN := d.inN) hlog
  have hQs : PreservesLie G ((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ
      QseqStar S d.inN d.log 1) := preservesLie_QseqStar_one hG S hlog
  have e : Hpi S hG d (valL2 hG _ B) = (curryF (SequenceAverages.N0 S))
      (Hop (piFun hG (LBond S)) ((curryF (SequenceAverages.N0 S)).symm.conj
        (Gs S hG d.inN d.log 1 d.aa Set.univ (aC_ne S)))
        (Qseq S d.inN d.log 1 ∘ₗ (curryF (SequenceAverages.N0 S)).toLinearMap)
        ((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ QseqStar S d.inN d.log 1)
        (valL2 hG _ B)) := by
    rw [Hpi, PairConcrete.Data.gpi_eq_gs hJ, hU, hΩ]
    rfl
  rw [e, conj_Gs_univ]
  refine congrArg (curryF (SequenceAverages.N0 S)) (Eq.trans ?_ (congrArg (fun T ↦ valL2 hG _ (T B))
    (compressL2_Hop_piFun hG hA hQ hQs)))
  exact (valL2_compressL2_restrictScalars hG (preservesLie_Hop_piFun hG hA hQ hQs) B).symm

namespace WilsonLoop.ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ} (P : ZeroCouplingSetting G L) {n m j : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- **The operator `H` of the pair of a level at the trivial configuration** (Core
`def:landau-operators`(ii)) is `levelMinimiserOne` on the `𝔤`-valued functions, the bonds of the
layer read on the unit lattice of the level.

This is the case `V = 1` of `Hpi_levelUnitDataAt_valL2` with `levelMinimiserAt_one`, proved
directly: the hypotheses of `Hpi_levelUnitDataAt_valL2` at `V = 1` (`AgreesWithHolomorphic`,
`RetainedLandauRealAt`) are theorems only in the regime
(`eventually_retainedLandauRealAt_levelUnitData`), whereas this identity holds for every setting,
as its users at `U = 1` (`Core/LevelSecondCorrectionBridge.lean`) need. -/
theorem Hpi_levelUnitData_one_valL2 (hj : j ≤ n)
    (B : LieSpace.L2 G.lieInput_of_compactSpace (LBond (P.levelSeq n m j hj))) :
    Hpi (P.levelSeq n m j hj) h𝔤 (P.levelUnitData n m j hj 1).pair (valL2 h𝔤 _ B) =
      valForm1L2 h𝔤 _ (P.levelMinimiserOne n m j hj
        (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans
          (P.levelUnitForm1L2 n m j hj).symm B)) := by
  rw [levelUnitData_one_pair, PairConcrete.Data.Hpi_valL2_one h𝔤 rfl rfl rfl Average.logU_one]
  have ha := inv_ne_zero (pow_ne_zero 2 ((P.chainScales n m).spacing_pos 0).ne')
  have hc : (sp (P.levelSeq n m j hj).L (P.levelSeq n m j hj).k j /
      a0 (P.levelSeq n m j hj)) ^ 4 ≠ 0 :=
    pow_ne_zero 4 (div_ne_zero (sp_pos (P.levelSeq n m j hj).Lpos j).ne' (a0_pos _).ne')
  have h := LinearMap.constrainedMinimiser_isometry_comp (P.levelDeltaAOne n m j)
    (compressL2 h𝔤 ((Qseq (P.levelSeq n m j hj) (Average.InBall P.r) Average.logU 1 ∘ₗ
      (curryF (P.levelSize n m 0)).toLinearMap).restrictScalars ℝ))
    (((P.isFull_levelSeq n m j hj).lbondL2 h𝔤).trans (P.levelUnitForm1L2 n m j hj).symm)
  have hA : (compressL2 h𝔤 (((curryF (SequenceAverages.N0 (P.levelSeq n m j hj))).symm.conj
      (DeltaA (P.levelSeq n m j hj) h𝔤 (Average.InBall P.r) Average.logU 1 1 Set.univ
        (aC_ne _))).restrictScalars ℝ))⁻¹ʳ =
      ((P.chainScales n m).spacing 0 ^ 2)⁻¹⁻¹ • Ring.inverse (P.levelDeltaAOne n m j) :=
    (congrArg Ring.inverse (P.compressL2_DeltaA_levelSeq_one n m j hj)).trans
      (Ring.inverse_smul ha (P.levelDeltaAOne n m j))
  rw [levelMinimiserOne, levelLayerAverageAt_eq]
  refine congrArg (valForm1L2 h𝔤 _) (Eq.trans ?_ (LinearMap.congr_fun h.symm B))
  exact LinearMap.congr_fun (LinearMap.comp_ringInverse_eq_constrainedMinimiser (inv_ne_zero ha)
    hc hA ((P.isFull_levelSeq n m j hj).compressL2_QseqStar h𝔤 (inN := Average.InBall P.r)
      (log := Average.logU) 1)) B

end WilsonLoop.ZeroCouplingSetting

end CoreLean
