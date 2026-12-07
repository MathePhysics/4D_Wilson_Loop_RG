import CoreLean.RetainedBasePairSetting
import CoreLean.RetainedLandauOperatorsStatement
import CoreLean.WilsonLoop.Core.BlocksPatches

/-!
# The operators of a sequence of domains do not depend on its block size

A sequence of domains `S` (`def:sequence` of the Balaban Core) carries a block size
`M = L^{m_M}` and a separation `R`. Regarded with the smaller block size `L^m` and the separation
`R L^{M - m}` (upstream's `retainedBaseReblock`) it has the same scales, domains and product `R M`.
The Core uses this in the proof of `thm:unit-lattice` ("The background"): "the operators of
Definitions `def:operators` and `def:landau-operators` do not involve the block size, which enters
only the hypotheses of the two theorems". This file proves that remark for upstream's operators:
each operator of the Dirichlet Landau-gauge chain, and the conclusion `RetainedLandauOperatorsAt`
of `thm:landau-operators`, is the same for the sequence and for the reblocked sequence.

## Main statements

* `Lattices.SeqDom.toDomSeq_retainedBaseReblock`, `Lattices.SeqDom.toContSeq_retainedBaseReblock`:
  the fine-lattice and continuum models of the reblocked sequence are those of the sequence; they
  read the block size and the separation only through their product.
* `SFBounds.RsD_retainedBaseReblock`, `SFBounds.DeltaAD_retainedBaseReblock`,
  `SFBounds.GsD_retainedBaseReblock`, `PairConcrete.dirichletGpi_retainedBaseReblock`,
  `WalkLocal.dirichletG1_retainedBaseReblock`, `WalkLocal.dirichletHpi_retainedBaseReblock`, … :
  the operators of `def:operators` and `def:landau-operators` (Dirichlet versions).
* `WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock`,
  `WalkLocal.retainedLandauOperatorsAt_retainedBaseReblock_iff`: the conclusion of
  `thm:landau-operators` (upstream's `RetainedLandauOperatorsAt`) is the same predicate.

## Implementation notes

The reblocked sequence `T` has the fields `L`, `k`, `m_𝕋` and `Ω` of `S` definitionally, but its
fine-lattice model `T.toDomSeq` is not definitionally `S.toDomSeq`: the field `RM` is
`R L^{M - m} L^m` on one side and `R L^M` on the other. Of the constants in the closure of
`RetainedLandauOperatorsAt` that depend on the sequence, all but about thirty are defined without
`toDomSeq` and `toContSeq` and agree at `T` and `S` by unfolding; the others read them,
transitively. Asking the elaborator to compare one of those at `T` and at `S` makes it decide
`T.toDomSeq =?= S.toDomSeq` at every occurrence, which fails only after unfolding the
natural-number arithmetic of `RM`; on the larger operators this exceeds the heartbeat and recursion
limits.

The lemmas here therefore follow the dependency graph, one per constant: each unfolds one
definition, rewrites the constants below it with the lemmas already proved, and closes by `rfl`,
which then compares only constants that do not read `toDomSeq`. A few of those (`ef`, `truncD`,
`QseqStar`, the retained layer kernel and inverse) also get a lemma, proved by `rfl`, so that the
final `rfl` of a larger lemma meets equal arguments. The lemmas are equalities of partially applied
functions, so that `rw` rewrites them under binders and in dependent positions; `simp` cannot be
used, since `Config N (N0 T)` and `Config N (N0 S)` agree only at the default transparency. The
operators taking the data `d : Data S N` of a pair are compared at the data with the same fields
(`Data T N` and `Data S N` are different types).

Upstream has the special case `m = M` privately in `RetainedPlaquetteFieldsReblock.lean`
(`retained_plaquette_reblock_same_domSeq`) and `RetainedPlaquetteFields.lean`.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): `def:sequence`, `def:operators`,
  `def:landau-operators`, `thm:landau-operators`, the proof of `thm:unit-lattice` ("The
  background").
-/

open Set

noncomputable section

namespace CoreLean

open Lattices WalkLocal

variable {N : ℕ} (S : SeqDom) {m : ℕ} (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)

local notation "T" => retainedBaseReblock S m hm hC

/-! ### The models of the sequence -/

namespace Lattices.SeqDom

/-- **The fine-lattice model of the reblocked sequence is that of the sequence**: it reads the
block size and the separation only through their product `R M`. -/
theorem toDomSeq_retainedBaseReblock : (T).toDomSeq = S.toDomSeq :=
  Blocks.DomSeq.ext rfl rfl rfl rfl
    (congrArg (fun n : ℕ ↦ (n : ℝ)) (retainedBaseReblock_R_mul_pow_mM S hm hC))

/-- **The continuum model of the reblocked sequence is that of the sequence.** -/
theorem toContSeq_retainedBaseReblock : (T).toContSeq = S.toContSeq := by
  unfold SeqDom.toContSeq
  simp only [retainedBaseReblock_R_mul_pow_mM]
  rfl

/-- The embedding of the fine lattice of the reblocked sequence into the torus is that of the
sequence. -/
theorem ef_retainedBaseReblock : (T).ef = S.ef :=
  rfl

/-- The weighted distance `d_F` of the reblocked sequence is that of the sequence. -/
theorem dF_retainedBaseReblock : (T).dF = S.dF := by
  unfold SeqDom.dF
  rw [toContSeq_retainedBaseReblock]
  rfl

/-- The scale map `x ↦ j(x)` of the reblocked sequence is that of the sequence. -/
theorem toDomSeq_sc_retainedBaseReblock : (T).toDomSeq.sc = S.toDomSeq.sc := by
  rw [toDomSeq_retainedBaseReblock]
  rfl

/-- The blocks of the reblocked sequence are those of the sequence. -/
theorem blk_toDomSeq_retainedBaseReblock :
    SmallFieldBlocks.Blk (T).toDomSeq = SmallFieldBlocks.Blk S.toDomSeq := by
  rw [toDomSeq_retainedBaseReblock]
  rfl

end Lattices.SeqDom

open SeqDom

/-! ### The operators of `def:operators` with a Dirichlet domain -/

namespace SFBounds

/-- The points `𝐁_D` of the determining set whose blocks lie in `Ω_D` are those of the
sequence. -/
theorem BD_retainedBaseReblock : BD T = BD S := by
  funext ΩD
  unfold BD
  rw [toDomSeq_retainedBaseReblock]
  rfl

/-- The truncation of a field to the neighbourhood of a Dirichlet domain is that of the
sequence. -/
theorem truncD_retainedBaseReblock : truncD (N := N) T = truncD S :=
  rfl

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- The compression `π_{𝐁_D}` of the reblocked sequence is that of the sequence. -/
theorem piB_retainedBaseReblock : piB T hG = piB S hG := by
  funext ΩD
  refine LinearMap.ext fun f ↦ funext fun y ↦ ?_
  simp only [piB_apply, BD_retainedBaseReblock]
  rfl

/-- The remainder projection `R_D = 1 - P_D` of the reblocked sequence is that of the
sequence. -/
theorem RsD_retainedBaseReblock : RsD T hG = RsD S hG := by
  funext inN log U aa ΩD
  unfold RsD
  rw [piB_retainedBaseReblock]
  rfl

/-- The operator `Δ_{𝖺,D}` of the reblocked sequence is that of the sequence. -/
theorem DeltaAD_retainedBaseReblock : DeltaAD T hG = DeltaAD S hG := by
  funext inN log U aa ΩD ha
  unfold DeltaAD
  rw [RsD_retainedBaseReblock]
  rfl

/-- The Green operator `G_D` of the reblocked sequence is that of the sequence. -/
theorem GsD_retainedBaseReblock : GsD T hG = GsD S hG := by
  funext inN log U aa ΩD ha
  unfold GsD
  rw [DeltaAD_retainedBaseReblock]
  rfl

end SFBounds

open SFBounds

/-! ### The operators of `def:landau-operators` -/

namespace PairConcrete

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- The Dirichlet gauge function of the reblocked sequence is that of the sequence, at the data
with the same fields. -/
theorem dirichletGaugeFunction_retainedBaseReblock :
    dirichletGaugeFunction T hG =
      fun d ↦ dirichletGaugeFunction S hG ⟨d.inN, d.log, d.U, d.J, d.aa, d.ΩD⟩ := by
  funext d
  unfold dirichletGaugeFunction
  rw [RsD_retainedBaseReblock]
  rfl

/-- The first-order correction `Δ'_π` of the reblocked sequence is that of the sequence. -/
theorem dirichletDeltaPi_retainedBaseReblock :
    dirichletDeltaPi T hG = fun d ↦ dirichletDeltaPi S hG ⟨d.inN, d.log, d.U, d.J, d.aa, d.ΩD⟩ := by
  funext d
  unfold dirichletDeltaPi
  rw [dirichletGaugeFunction_retainedBaseReblock]
  rfl

/-- The Green operator `G_π` of the reblocked sequence is that of the sequence. -/
theorem dirichletGpi_retainedBaseReblock :
    dirichletGpi T hG = fun d ↦ dirichletGpi S hG ⟨d.inN, d.log, d.U, d.J, d.aa, d.ΩD⟩ := by
  funext d
  unfold dirichletGpi
  rw [DeltaAD_retainedBaseReblock, dirichletDeltaPi_retainedBaseReblock]
  rfl

end PairConcrete

open PairConcrete

namespace WalkLocal

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- The gauge projection `𝒫` of the reblocked sequence is that of the sequence. -/
theorem dirichletPcal_retainedBaseReblock :
    dirichletPcal (S := T) hG =
      fun d ↦ dirichletPcal (S := S) hG ⟨d.inN, d.log, d.U, d.J, d.aa, d.ΩD⟩ := by
  funext d
  unfold dirichletPcal
  rw [dirichletGaugeFunction_retainedBaseReblock]
  rfl

/-- The transpose `𝒫^T` of the gauge projection of the reblocked sequence is that of the
sequence. -/
theorem dirichletPcalT_retainedBaseReblock :
    dirichletPcalT (S := T) hG =
      fun d ↦ dirichletPcalT (S := S) hG ⟨d.inN, d.log, d.U, d.J, d.aa, d.ΩD⟩ := by
  funext d
  unfold dirichletPcalT
  rw [RsD_retainedBaseReblock]
  rfl

omit [NeZero N] in
/-- The transpose `Q^*` of the average of the reblocked sequence is that of the sequence. -/
theorem QseqStar_retainedBaseReblock :
    SequenceAverages.QseqStar (N := N) T = SequenceAverages.QseqStar S :=
  rfl

omit [NeZero N] in
/-- The kernel of the retained layer operator of the reblocked sequence is that of the
sequence. -/
theorem retainedLayerGreenKernel_retainedBaseReblock :
    @retainedLayerGreenKernel N T G hG = @retainedLayerGreenKernel N S G hG :=
  rfl

omit [NeZero N] in
/-- The retained layer inverse of the reblocked sequence is that of the sequence. -/
theorem retainedLayerInverseL_retainedBaseReblock :
    retainedLayerInverseL (S := T) hG = retainedLayerInverseL (S := S) hG :=
  rfl

/-- The minimiser `H_π` of the reblocked sequence is that of the sequence. -/
theorem dirichletHpi_retainedBaseReblock :
    dirichletHpi (S := T) hG = dirichletHpi (S := S) hG := by
  funext ΩD U J
  unfold dirichletHpi
  rw [dirichletGpi_retainedBaseReblock, QseqStar_retainedBaseReblock,
    retainedLayerInverseL_retainedBaseReblock]
  rfl

/-- The transposed current `H_π^T J` of the reblocked sequence is that of the sequence. -/
theorem dirichletHpiTransposeCurrent_retainedBaseReblock :
    dirichletHpiTransposeCurrent (S := T) hG = dirichletHpiTransposeCurrent (S := S) hG := by
  funext ΩD U J
  unfold dirichletHpiTransposeCurrent
  rw [dirichletHpi_retainedBaseReblock]
  rfl

/-- The quadratic correction `Δ''` of the reblocked sequence is that of the sequence. -/
theorem dirichletDelta2_retainedBaseReblock :
    dirichletDelta2 (S := T) hG = dirichletDelta2 (S := S) hG := by
  funext ΩD U J
  unfold dirichletDelta2
  rw [dirichletHpiTransposeCurrent_retainedBaseReblock]
  rfl

/-- The projected quadratic correction `𝒫^T Δ'' 𝒫` of the reblocked sequence is that of the
sequence. -/
theorem dirichletDelta2pi_retainedBaseReblock :
    dirichletDelta2pi (S := T) hG = dirichletDelta2pi (S := S) hG := by
  funext ΩD U J
  unfold dirichletDelta2pi
  rw [dirichletDelta2_retainedBaseReblock, dirichletPcal_retainedBaseReblock,
    dirichletPcalT_retainedBaseReblock]
  rfl

/-- The operator `Δ_{𝖺,D} - Δ'_π - 𝒫^T Δ'' 𝒫` of the reblocked sequence is that of the
sequence. -/
theorem dirichletG1Operator_retainedBaseReblock :
    dirichletG1Operator (S := T) hG = dirichletG1Operator (S := S) hG := by
  funext ΩD U J
  unfold dirichletG1Operator
  rw [DeltaAD_retainedBaseReblock, dirichletDeltaPi_retainedBaseReblock,
    dirichletDelta2pi_retainedBaseReblock]
  rfl

/-- The Green operator `G_1` of the reblocked sequence is that of the sequence. -/
theorem dirichletG1_retainedBaseReblock :
    dirichletG1 (S := T) hG = dirichletG1 (S := S) hG := by
  funext ΩD U J
  unfold dirichletG1
  rw [dirichletG1Operator_retainedBaseReblock]
  rfl

/-- The minimiser `H_1` of the reblocked sequence is that of the sequence. -/
theorem dirichletH1_retainedBaseReblock :
    dirichletH1 (S := T) hG = dirichletH1 (S := S) hG := by
  funext ΩD U J
  unfold dirichletH1
  rw [dirichletG1_retainedBaseReblock]
  rfl

/-! ### The geometry of the determining set and the bounds -/

omit [NeZero N] in
/-- The block scale `a(y) = L^{j(y)}` of the reblocked sequence is that of the sequence. -/
theorem aB_retainedBaseReblock : aB T = aB S := by
  funext y
  unfold aB
  rw [toDomSeq_sc_retainedBaseReblock]
  rfl

omit [NeZero N] in
/-- The distance `d_F` between points of the determining set of the reblocked sequence is that of
the sequence. -/
theorem dB_retainedBaseReblock : dB T = dB S := by
  funext y z
  unfold dB
  rw [dF_retainedBaseReblock]

omit [NeZero N] in
/-- The determining centre of a layer bond of the reblocked sequence is that of the sequence. -/
theorem layerInitialCenter_retainedBaseReblock :
    layerInitialCenter (S := T) = layerInitialCenter (S := S) := by
  funext c
  refine Subtype.ext ?_
  unfold layerInitialCenter
  dsimp only
  simp only [toDomSeq_retainedBaseReblock]
  rfl

omit [NeZero N] in
/-- The Hölder bounds of a cutoff output are those of the sequence. -/
theorem scalarCutoffHolderBound_retainedBaseReblock :
    ScalarCutoffHolderBound (N := N) (S := T) = ScalarCutoffHolderBound (S := S) := by
  funext U₀ V y β g H
  unfold ScalarCutoffHolderBound
  rw [toDomSeq_sc_retainedBaseReblock, aB_retainedBaseReblock]
  rfl

/-- The cutoff functions of a block of the reblocked sequence are those of the sequence. -/
theorem blockHolderCutoff_retainedBaseReblock : BlockHolderCutoff T = BlockHolderCutoff S := by
  funext y β ζ Z₀ Zβ
  refine propext ⟨fun ⟨h₁, h₂, h₃⟩ ↦ ⟨?_, h₂, ?_⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ⟨?_, h₂, ?_⟩⟩ <;>
    simpa only [toDomSeq_sc_retainedBaseReblock, aB_retainedBaseReblock] using ‹_›

/-! ### The conclusion of `thm:landau-operators` -/

/-- The invertibility hypotheses of clause (i) at the reblocked sequence are those at the
sequence. -/
theorem retainedPropagatorInvertible_retainedBaseReblock :
    RetainedPropagatorInvertible (S := T) hG = RetainedPropagatorInvertible (S := S) hG := by
  funext ΩD V
  unfold RetainedPropagatorInvertible UnitMD
  rw [piB_retainedBaseReblock, DeltaAD_retainedBaseReblock]
  rfl

/-- The gauge identities at the reblocked sequence are those at the sequence. -/
theorem retainedLandauGaugeIdentities_retainedBaseReblock :
    RetainedLandauGaugeIdentities (S := T) hG = RetainedLandauGaugeIdentities (S := S) hG := by
  funext ΩD V F H
  unfold RetainedLandauGaugeIdentities
  rw [RsD_retainedBaseReblock]
  rfl

omit [NeZero N] in
/-- The kernel bounds on the retained layer at the reblocked sequence are those at the
sequence. -/
theorem retainedLandauLayerKernelBounds_retainedBaseReblock :
    RetainedLandauLayerKernelBounds (S := T) hG = RetainedLandauLayerKernelBounds (S := S) hG := by
  funext ΩD V F δ B
  unfold RetainedLandauLayerKernelBounds
  rw [dB_retainedBaseReblock, layerInitialCenter_retainedBaseReblock]
  rfl

omit [NeZero N] in
/-- The minimiser kernel bounds at the reblocked sequence are those at the sequence. -/
theorem retainedLandauMinimiserKernelBounds_retainedBaseReblock :
    RetainedLandauMinimiserKernelBounds (S := T) (G := G) =
      RetainedLandauMinimiserKernelBounds (S := S) (G := G) := by
  funext ΩD U V H δ B Bβ
  unfold RetainedLandauMinimiserKernelBounds
  rw [blk_toDomSeq_retainedBaseReblock, toDomSeq_sc_retainedBaseReblock, aB_retainedBaseReblock,
    dB_retainedBaseReblock, layerInitialCenter_retainedBaseReblock,
    blockHolderCutoff_retainedBaseReblock, scalarCutoffHolderBound_retainedBaseReblock]
  rfl

omit [NeZero N] in
/-- The Green bounds (iv) and (v) at the reblocked sequence are those at the sequence. -/
theorem retainedLandauGreenBounds_retainedBaseReblock :
    RetainedLandauGreenBounds (N := N) (S := T) = RetainedLandauGreenBounds (S := S) := by
  funext U V F δ β₀ ε B₀ Bβ B'₀ B'β
  refine propext ⟨fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨?_, ?_, ?_, ?_⟩,
    fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp only [blk_toDomSeq_retainedBaseReblock, toDomSeq_sc_retainedBaseReblock,
      aB_retainedBaseReblock, dB_retainedBaseReblock, blockHolderCutoff_retainedBaseReblock,
      scalarCutoffHolderBound_retainedBaseReblock] at h₁ h₂ h₃ h₄ ⊢ <;>
    assumption

/-- The current identities and the variational clauses at the reblocked sequence are those at
the sequence. -/
theorem retainedLandauCurrentClauses_retainedBaseReblock :
    RetainedLandauCurrentClauses (S := T) hG = RetainedLandauCurrentClauses (S := S) hG := by
  funext ΩD V J
  unfold RetainedLandauCurrentClauses
  rw [dirichletDeltaPi_retainedBaseReblock, dirichletGpi_retainedBaseReblock,
    dirichletG1_retainedBaseReblock, dirichletHpi_retainedBaseReblock,
    dirichletH1_retainedBaseReblock, RsD_retainedBaseReblock, dirichletPcal_retainedBaseReblock,
    retainedLandauGaugeIdentities_retainedBaseReblock]
  rfl

/-- **The conclusion of `thm:landau-operators` does not depend on the block size**: it is the same
predicate for a sequence and for the sequence regarded with the smaller block size `L^m` and the
separation `R L^{M - m}` (`retainedBaseReblock`), which has the same product `R M`. The Core states
this in the proof of `thm:unit-lattice`: "the operators of Definitions `def:operators` and
`def:landau-operators` do not involve the block size, which enters only the hypotheses of the two
theorems". -/
theorem retainedLandauOperatorsAt_retainedBaseReblock :
    RetainedLandauOperatorsAt (S := T) hG = RetainedLandauOperatorsAt (S := S) hG := by
  funext ΩD U X J γ δ B Bβ Bmix
  unfold RetainedLandauOperatorsAt
  rw [retainedPropagatorInvertible_retainedBaseReblock, DeltaAD_retainedBaseReblock,
    GsD_retainedBaseReblock, dirichletDeltaPi_retainedBaseReblock,
    dirichletDelta2pi_retainedBaseReblock, dirichletGpi_retainedBaseReblock,
    dirichletG1_retainedBaseReblock, dirichletDelta2_retainedBaseReblock,
    dirichletHpi_retainedBaseReblock, dirichletH1_retainedBaseReblock,
    blk_toDomSeq_retainedBaseReblock, toDomSeq_sc_retainedBaseReblock, aB_retainedBaseReblock,
    dB_retainedBaseReblock, retainedLandauGreenBounds_retainedBaseReblock,
    retainedLandauLayerKernelBounds_retainedBaseReblock,
    retainedLandauMinimiserKernelBounds_retainedBaseReblock,
    retainedLandauCurrentClauses_retainedBaseReblock, ef_retainedBaseReblock,
    truncD_retainedBaseReblock, retainedLayerGreenKernel_retainedBaseReblock]
  rfl

variable {S} in
/-- **The conclusion of `thm:landau-operators` does not depend on the block size**, at a pair:
`retainedLandauOperatorsAt_retainedBaseReblock` evaluated. -/
theorem retainedLandauOperatorsAt_retainedBaseReblock_iff (ΩD : Set (Tor (ellT S.L S.mT)))
    (U : Config N (SequenceAverages.N0 S)) (X J : Form1 N (SequenceAverages.N0 S))
    (γ δ B : ℝ) (Bβ : ℝ → ℝ) (Bmix : ℝ → ℝ → ℝ) :
    RetainedLandauOperatorsAt (S := T) hG ΩD U X J γ δ B Bβ Bmix ↔
      RetainedLandauOperatorsAt (S := S) hG ΩD U X J γ δ B Bβ Bmix := by
  rw [retainedLandauOperatorsAt_retainedBaseReblock]

end WalkLocal

end CoreLean
