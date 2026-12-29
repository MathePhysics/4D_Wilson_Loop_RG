module

public import CoreLean.BlockFormDirichletReal
public import CoreLean.WilsonLoop.Core.CompressedDrazinReal
public import CoreLean.WilsonLoop.Core.FullSeqBlockFormOne
public import CoreLean.WilsonLoop.Core.StepForm
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.DrazinBlockFormInverse

/-!
# The block operator of an operator with a real form, on a full sequence

Supplement `S-prop:current-terms`(b) writes the first term of the form of a step at the current `0`
with the operator `G₁(U, 0) = (h + D R D^* + 𝖺 Q^*Q)⁻¹` (`PairConcrete.Data.stepG1`), the compressed
inverse of an operator which preserves `𝔤` at a configuration with values in `G`, though not the
operator `G_1` of the pair at the current `J(U) ≠ 0`.  This file computes
`(Q T^♯ Q^*)^♯ - 𝖺` (`PairConcrete.blockOperatorOf`) for the compressed inverse `T^♯` of any
operator `T` of the `1`-forms of the torus with a real form `T_ℝ`: on a full sequence of the order
`p`, where the steps of the levels preserve `𝔤` (and then so does `π Q^*`), it is
`(Q̃ T_ℝᴰ Q̃ᵀ)ᴰ - 𝖺 a_p^{-2}` read on the bonds of the layers, with the composite
`Q̃ = Q̃_{p-1}(U) ⋯ Q̃_0(U)` of the steps and the Drazin inverses `ᴰ`, which are the inverses where
these operators are invertible.  At `U = 1` and the current `0` this is
`Lattices.SeqDom.IsFull.compressL2_blockOperator_one`, with `T = Δ_𝖺`.

## Main statements

* `SequenceAverages.preservesLie_piFun_QseqStar`: `π Q(U)^*` preserves `𝔤` where `Q(U)` does.
* `Lattices.SeqDom.IsFull.preservesLie_Qseq`: `Q(U)` preserves `𝔤` where its steps do.
* `PairConcrete.Qseq_comp_cdrazin_comp_QseqStar`: `Q T^♯ Q^*` through the currying of the forms.
* `Lattices.SeqDom.IsFull.compressL2_blockOperatorOf_cdrazin`:
  **`(Q T^♯ Q^*)^♯ - 𝖺 = (Q̃ T_ℝᴰ Q̃ᵀ)ᴰ - 𝖺 a_p^{-2}`**.

## References

* Core `def:landau-operators`(iv), `eq:unit-form`; Supplement `S-prop:current-terms`(b),
  `S-eq:g-one-inverse`, `S-lem:top-representation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse GaugeGroup
  GaugeGroup.LieSpace MultiscaleAverages PairConcrete WilsonLoop
open scoped Ring

variable {N : ℕ}

namespace Lattices.SeqDom.IsFull

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {p : ℕ} (h : S.IsFull p)

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms of the fine lattice. -/
local notation "curryF" => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
  (Site (SequenceAverages.N0 S))

include h in
omit [NeZero N] in
/-- **`Q(U)` preserves `𝔤` where its steps do**: on a full sequence of the order `p`, `Q(U)` is the
composite `Q_p(U)` of the steps read on the bonds of the layers (`Qseq_eq`, `Qcomp_mem_lie`). -/
theorem preservesLie_Qseq {inN log} {U : Config N (SequenceAverages.N0 S)}
    (hQ : StepsPreserveLie G (hS S) S.mT S.k inN log U p) :
    PreservesLie G (Qseq S inN log U ∘ₗ (curryF).toLinearMap) :=
  preservesLie_iff.2 fun A hA c ↦ by
    rw [LinearMap.comp_apply, h.Qseq_eq]
    exact Qcomp_mem_lie _ _ _ _ _ _ hQ (fun μ x ↦ hA (μ, x)) _ _

end Lattices.SeqDom.IsFull

namespace SequenceAverages

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom)

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms of the fine lattice. -/
local notation "curryF" => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
  (Site (SequenceAverages.N0 S))

/-- **`π Q(U)^*` preserves `𝔤` where `Q(U)` does** (Core `def:landau-operators`(ii)), read through
the currying of the forms, on every sequence and at every configuration: `Q^*` is the transpose of
`Q` for pairings with real weights, so that the traces of `π Q^* f` against `𝔤` are real for a
`𝔤`-valued `f` (upstream's `BlockFormDirichlet.compressed_transpose_mem_lie` on the torus). -/
theorem preservesLie_piFun_QseqStar {inN log} {U : Config N (SequenceAverages.N0 S)}
    (hQ : PreservesLie G (Qseq S inN log U ∘ₗ (curryF).toLinearMap)) :
    PreservesLie G (piFun hG _ ∘ₗ (curryF).symm.toLinearMap ∘ₗ QseqStar S inN log U) :=
  preservesLie_iff.2 fun f hf b ↦ by
    have := BlockFormDirichlet.compressed_transpose_mem_lie S hG ⟨inN, log, U, 0, 1, Set.univ⟩
      (fun v _ hv c ↦ hQ.apply_mem (A := Function.uncurry v) (fun b ↦ hv b.1 b.2) c) f hf b.1 b.2
    simpa [piF1, bondsOf, piFun, Function.uncurry] using this

end SequenceAverages

namespace PairConcrete

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} (d : Data S N)

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms of the fine lattice. -/
local notation "curryF" => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
  (Site (SequenceAverages.N0 S))

omit [NeZero N] in
/-- **`Q T^♯ Q^*` through the currying of the forms**: on the torus the compressed inverse `T^♯` of
an operator `T` of the `1`-forms for `π_D` is that of `T` read on the functions on the bonds for `π`
(`piF1_univ_eq_conj`, `CompressedInverse.cdrazin_conj`). -/
theorem Qseq_comp_cdrazin_comp_QseqStar (T : Module.End ℂ (Form1 N (SequenceAverages.N0 S))) :
    Qseq S d.inN d.log d.U ∘ₗ cdrazin (piF1 hG Set.univ) T ∘ₗ QseqStar S d.inN d.log d.U =
      (Qseq S d.inN d.log d.U ∘ₗ (curryF).toLinearMap) ∘ₗ
        cdrazin (piFun hG (Fin 4 × Site (SequenceAverages.N0 S)))
          ((curryF).symm.conj T) ∘ₗ
        ((curryF).symm.toLinearMap ∘ₗ QseqStar S d.inN d.log d.U) := by
  have hT : T = (curryF).conj
      ((curryF).symm.conj T) := by
    ext
    simp
  conv_lhs => rw [piF1_univ_eq_conj, hT, cdrazin_conj]
  ext
  simp only [LinearMap.comp_apply, LinearEquiv.conj_apply_apply, LinearEquiv.coe_coe]

end PairConcrete

namespace Lattices.SeqDom.IsFull

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {p : ℕ} (h : S.IsFull p)
  {d : PairConcrete.Data S N}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms of the fine lattice. -/
local notation "curryF" => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4)
  (Site (SequenceAverages.N0 S))

include h

/-- **`(Q T^♯ Q^*)^♯ - 𝖺 = (Q̃ T_ℝᴰ Q̃ᵀ)ᴰ - 𝖺 a_p^{-2}`** (Core `def:landau-operators`(iv),
`eq:unit-form`; Supplement `S-prop:current-terms`(b)): on a full sequence of the order `p`, for the
compressed inverse `T^♯` of an operator `T` of the `1`-forms of the torus with the real form `T_ℝ`,
where the steps `Q̃_i(U)` of the levels preserve `𝔤` (so that `Q` and `π Q^*` do,
`preservesLie_Qseq`, `SequenceAverages.preservesLie_piFun_QseqStar`), read on the bonds of the
layers (`lbondL2`), with the composite `Q̃ = Q̃_{p-1}(U) ⋯ Q̃_0(U)` and the Drazin inverses `ᴰ`
(`LinearMap.drazinBlockFormInverse`): `Q = L^{-2p} Q̃` and `(π Q^*)_ℝ = L^{2p} Q̃ᵀ`
(`compressL2_Qseq_comp_comp_QseqStar`), and the compressed inverses have the Drazin inverses of
the real forms as real forms (`GaugeGroup.LieSpace.compressL2_cdrazin_piFun_comp_cdrazin_comp`).
No invertibility is needed; where `T_ℝ` and `Q̃ T_ℝ⁻¹ Q̃ᵀ` are invertible the Drazin inverses are
the inverses (`LinearMap.drazinBlockFormInverse_of_isUnit`). -/
theorem compressL2_blockOperatorOf_cdrazin {T : Module.End ℂ (Form1 N (SequenceAverages.N0 S))}
    {Tr : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))}
    (hT : ∀ f, piFun hG _ ((curryF).symm.conj T (valL2 hG _ f)) =
      valL2 hG _ (Tr f))
    (hQ : StepsPreserveLie G (hS S) S.mT S.k d.inN d.log d.U p) :
    compressL2 hG ((blockOperatorOf hG S d (cdrazin (piF1 hG Set.univ) T)).restrictScalars ℝ) =
      (h.lbondL2 hG).symm.toLinearEquiv.conj
        (Tr.drazinBlockFormInverse (seqComp (levelStep hG (hS S) S.mT S.k d.inN d.log d.U) p) -
          (d.aa / sp S.L S.k p ^ 2) • LinearMap.id) := by
  have hQs := preservesLie_piFun_QseqStar hG S (h.preservesLie_Qseq hQ)
  rw [blockOperatorOf, show (cdrazin (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ
      cdrazin (piF1 hG Set.univ) T ∘ₗ QseqStar S d.inN d.log d.U) -
        constraintMul S d).restrictScalars ℝ =
      (cdrazin (piFun hG (LBond S)) (Qseq S d.inN d.log d.U ∘ₗ
        cdrazin (piF1 hG Set.univ) T ∘ₗ QseqStar S d.inN d.log d.U)).restrictScalars ℝ -
        (constraintMul S d).restrictScalars ℝ from rfl,
    compressL2_sub, h.compressL2_constraintMul hG, Qseq_comp_cdrazin_comp_QseqStar,
    compressL2_cdrazin_piFun_comp_cdrazin_comp hG hT (h.preservesLie_Qseq hQ) hQs,
    compressL2_piFun_comp, h.compressL2_Qseq_comp_comp_QseqStar hG hQ,
    Module.End.drazinInverse_conj, map_sub, map_smul, LinearEquiv.conj_id]
  rfl

end Lattices.SeqDom.IsFull

end CoreLean
