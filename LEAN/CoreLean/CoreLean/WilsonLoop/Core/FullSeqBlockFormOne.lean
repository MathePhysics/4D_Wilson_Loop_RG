module

public import CoreLean.WilsonLoop.Core.BlockFormInverseCompression
public import CoreLean.WilsonLoop.Core.FullSeqOperators
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum

/-!
# The block form of a full sequence at `U = 1` in terms of the operators of the levels

At `U = 1`, the current `0` and on the torus, the real compression of the inverse
`(Q G_1 Q^*)⁻¹` of the block form of a pair (Core `def:landau-operators`(iv), `def:unit-form`) is
`(Q_ℝ (Δ_𝖺)_ℝ⁻¹ Q^*_ℝ)⁻¹` (`PairConcrete.Data.compressL2_blockFormInverse_one`).  On a full
sequence of the order `p` (`Lattices.SeqDom.IsFull`) the average is that of the levels read on the
bonds of the layers, `Q_ℝ = L^{-2p} Q̃` and `Q^*_ℝ = L^{2p} Q̃ᵀ` with the composite
`Q̃ = Q̃_{p-1}(1) ⋯ Q̃_0(1)` of the steps of the levels (`Core/FullSeqOperators.lean`): the
scalars cancel, and `(Q G_1 Q^*)⁻¹` is `(Q̃ (Δ_𝖺)_ℝ⁻¹ Q̃ᵀ)⁻¹` read on the bonds of the layers.  The
weights `𝖺 a_c^{-2}` of the constraint are the constant `𝖺 a_p^{-2}`, so the operator
`(Q G_1 Q^*)⁻¹ - 𝖺` of the first term of `eq:unit-form` is `(Q̃ (Δ_𝖺)_ℝ⁻¹ Q̃ᵀ)⁻¹ - 𝖺 a_p^{-2}`.

## Main statements

* `ConcretePairing.mulW_const`, `GaugeGroup.LieSpace.compressL2_mulW_const`: the multiplication by
  a constant weight, and its real compression.
* `Lattices.SeqDom.IsFull.compressL2_Qseq_comp_comp_QseqStar`: **`Q M Q^* = Q̃ M Q̃ᵀ`** read
  on the bonds of the layers.
* `Lattices.SeqDom.IsFull.compressL2_blockFormInverse_one`: **`(Q G_1 Q^*)⁻¹ = (Q̃ Δ_𝖺⁻¹ Q̃ᵀ)⁻¹`**
  at `U = 1`, the current `0`, on the torus.
* `Lattices.SeqDom.IsFull.compressL2_constraintMul`: **`𝖺 a_c^{-2} = 𝖺 a_p^{-2}`** on a full
  sequence.
* `Lattices.SeqDom.IsFull.compressL2_blockOperator_eq_sub`: **the operator of the block term is
  `(Q G_1 Q^*)⁻¹ - 𝖺 a_p^{-2}`** on a full sequence, at every pair.
* `Lattices.SeqDom.IsFull.compressL2_blockOperator_one`:
  **`(Q G_1 Q^*)⁻¹ - 𝖺 = (Q̃ Δ_𝖺⁻¹ Q̃ᵀ)⁻¹ - 𝖺 a_p^{-2}`**.

## References

* Core `def:landau-operators`(ii), (iv), `def:unit-form`, `eq:unit-form`; Supplement
  `S-sec:symbols` ("Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse GaugeGroup
  GaugeGroup.LieSpace MultiscaleAverages PairConcrete WilsonLoop

variable {N : ℕ}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF" n => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

/-- **The multiplication by a constant weight `c` is `c` times the identity.** -/
theorem ConcretePairing.mulW_const {ι : Type*} (c : ℂ) :
    ConcretePairing.mulW (N := N) (fun _ : ι ↦ c) = c • LinearMap.id :=
  LinearMap.ext fun _ ↦ rfl

namespace GaugeGroup.LieSpace

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The real compression of the multiplication by a constant real weight `c` is `c`.** -/
theorem compressL2_mulW_const {ι : Type*} (c : ℝ) :
    compressL2 hG ((ConcretePairing.mulW (fun _ : ι ↦ (c : ℂ))).restrictScalars ℝ) =
      c • LinearMap.id := by
  rw [ConcretePairing.mulW_const, compressL2_restrictScalars_ofReal_smul,
    LinearMap.restrictScalars_id, compressL2_id]

end GaugeGroup.LieSpace

namespace Lattices.SeqDom.IsFull

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {S : SeqDom} {p : ℕ} (h : S.IsFull p)
  {d : PairConcrete.Data S N}

include h

omit [NeZero N] in
/-- **`Q M Q^* = Q̃ M Q̃ᵀ`** on a full sequence of the order `p` (Core `def:landau-operators`(iv)),
for every operator `M` of the `𝔤`-valued `1`-forms, read on the bonds of the layers (`lbondL2`),
with the composite `Q̃ = Q̃_{p-1}(U) ⋯ Q̃_0(U)` of the steps of the levels, at a configuration at
which these preserve `𝔤`: `Q_ℝ = L^{-2p} Q̃` and `Q^*_ℝ = L^{2p} Q̃ᵀ` (`compressL2_Qseq_eq_seqComp`,
`compressL2_QseqStar_eq`, `bondAverageL2_eq_seqComp`), and the scalars cancel.  For `M = T⁻¹` this
is the covariance `LinearMap.averageCovariance` (`compressL2_Qseq_comp_ringInverse_comp_QseqStar`),
for `M = Tᴰ` its Drazin version `LinearMap.drazinAverageCovariance`. -/
theorem compressL2_Qseq_comp_comp_QseqStar {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
    {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
    {U : Config N (SequenceAverages.N0 S)}
    (hQ : StepsPreserveLie G (hS S) S.mT S.k inN log U p)
    (M : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))) :
    compressL2 hG ((Qseq S inN log U ∘ₗ
        (curryF (SequenceAverages.N0 S)).toLinearMap).restrictScalars ℝ) ∘ₗ M ∘ₗ
      compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ
        QseqStar S inN log U).restrictScalars ℝ) =
      (h.lbondL2 hG).symm.toLinearEquiv.conj
        (seqComp (levelStep hG (hS S) S.mT S.k inN log U) p ∘ₗ M ∘ₗ
          (seqComp (levelStep hG (hS S) S.mT S.k inN log U) p).adjoint) := by
  rw [h.compressL2_Qseq_eq_seqComp hG hQ, h.compressL2_QseqStar_eq hG,
    h.bondAverageL2_eq_seqComp hG hQ]
  simp only [LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    mul_inv_cancel₀ (L_pow_ne_zero S _), one_smul]
  rfl

omit [NeZero N] in
/-- **`Q T⁻¹ Q^* = Q̃ T⁻¹ Q̃ᵀ`**, the covariance `LinearMap.averageCovariance` of every operator `T`
of the `𝔤`-valued `1`-forms, read on the bonds of the layers (`compressL2_Qseq_comp_comp_QseqStar`
with `M = T⁻¹`). -/
theorem compressL2_Qseq_comp_ringInverse_comp_QseqStar
    {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
    {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ}
    {U : Config N (SequenceAverages.N0 S)}
    (hQ : StepsPreserveLie G (hS S) S.mT S.k inN log U p)
    (T : Module.End ℝ (LieSpace.L2 hG (Fin 4 × Site (SequenceAverages.N0 S)))) :
    compressL2 hG ((Qseq S inN log U ∘ₗ
        (curryF (SequenceAverages.N0 S)).toLinearMap).restrictScalars ℝ) ∘ₗ Ring.inverse T ∘ₗ
      compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.toLinearMap ∘ₗ
        QseqStar S inN log U).restrictScalars ℝ) =
      (h.lbondL2 hG).symm.toLinearEquiv.conj
        (T.averageCovariance (seqComp (levelStep hG (hS S) S.mT S.k inN log U) p)) :=
  h.compressL2_Qseq_comp_comp_QseqStar hG hQ _

/-- **`(Q G_1 Q^*)⁻¹ = (Q̃ (Δ_𝖺)_ℝ⁻¹ Q̃ᵀ)⁻¹`** at `U = 1`, the current `0` and on the torus, on a
full sequence of the order `p` (Core `def:landau-operators`(ii), (iv)), read on the bonds of the
layers (`lbondL2`), with the composite `Q̃ = Q̃_{p-1}(1) ⋯ Q̃_0(1)` of the steps of the levels:
`PairConcrete.Data.compressL2_blockFormInverse_one`, `Q_ℝ = L^{-2p} Q̃` and `Q^*_ℝ = L^{2p} Q̃ᵀ`
(`compressL2_Qseq_one`, `compressL2_QseqStar_eq`, `bondAverageL2_one`), and the inverse of a
conjugate is the conjugate of the inverse (`LinearEquiv.ringInverse_conj`);
`compressL2_Qseq_comp_ringInverse_comp_QseqStar`. -/
theorem compressL2_blockFormInverse_one (hU : d.U = 1) (hJ : d.J = 0) (hΩ : d.ΩD = Set.univ)
    (hlog : d.log 1 = 0) :
    compressL2 hG ((blockFormInverse hG S d).restrictScalars ℝ) =
      (h.lbondL2 hG).symm.toLinearEquiv.conj
        (LinearMap.blockFormInverse (compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
            (DeltaA S hG d.inN d.log 1 d.aa Set.univ (aC_ne S))).restrictScalars ℝ))
          (seqComp (levelStep hG (hS S) S.mT S.k d.inN d.log 1) p)) := by
  rw [PairConcrete.Data.compressL2_blockFormInverse_one hG hU hJ hΩ hlog,
    h.compressL2_Qseq_comp_ringInverse_comp_QseqStar hG (stepsPreserveLie_one hG hlog p),
    LinearMap.blockFormInverse, LinearEquiv.ringInverse_conj]

omit [NeZero N] in
/-- **The weights of the constraint are constant on a full sequence**: the operator
`𝖺 a_c^{-2}` of the constraint form (Core `eq:constraint-forms`) is `𝖺 a_p^{-2}`, on a full
sequence of the order `p` (`IsFull.ac_eq`). -/
theorem compressL2_constraintMul :
    compressL2 hG ((constraintMul S d).restrictScalars ℝ) =
      (d.aa / sp S.L S.k p ^ 2) • LinearMap.id := by
  have e : constraintMul S d =
      ConcretePairing.mulW (fun _ : LBond S ↦ ((d.aa / sp S.L S.k p ^ 2 : ℝ) : ℂ)) := by
    rw [constraintMul]
    congr 1
    funext c
    rw [h.ac_eq c]
    push_cast
    rfl
  rw [e, compressL2_mulW_const]

/-- **The operator `(Q G_1 Q^*)⁻¹ - 𝖺` of the first term of Core `eq:unit-form` has the real
compression `((Q G_1 Q^*)⁻¹)_ℝ - 𝖺 a_p^{-2}`** on a full sequence of the order `p`, at every pair
(`compressL2_constraintMul`): the constraint subtracts a scalar. -/
theorem compressL2_blockOperator_eq_sub :
    compressL2 hG ((blockOperator hG S d).restrictScalars ℝ) =
      compressL2 hG ((blockFormInverse hG S d).restrictScalars ℝ) -
        (d.aa / sp S.L S.k p ^ 2) • LinearMap.id := by
  rw [blockOperator, show (blockFormInverse hG S d - constraintMul S d).restrictScalars ℝ =
      (blockFormInverse hG S d).restrictScalars ℝ - (constraintMul S d).restrictScalars ℝ from rfl,
    compressL2_sub, h.compressL2_constraintMul hG]

/-- **`(Q G_1 Q^*)⁻¹ - 𝖺 = (Q̃ (Δ_𝖺)_ℝ⁻¹ Q̃ᵀ)⁻¹ - 𝖺 a_p^{-2}`**, the operator of the first term of
Core `eq:unit-form`, at `U = 1`, the current `0` and on the torus, on a full sequence of the order
`p`, read on the bonds of the layers (`compressL2_blockFormInverse_one`,
`compressL2_constraintMul`). -/
theorem compressL2_blockOperator_one (hU : d.U = 1) (hJ : d.J = 0) (hΩ : d.ΩD = Set.univ)
    (hlog : d.log 1 = 0) :
    compressL2 hG ((blockOperator hG S d).restrictScalars ℝ) =
      (h.lbondL2 hG).symm.toLinearEquiv.conj
        (LinearMap.blockFormInverse (compressL2 hG (((curryF (SequenceAverages.N0 S)).symm.conj
            (DeltaA S hG d.inN d.log 1 d.aa Set.univ (aC_ne S))).restrictScalars ℝ))
          (seqComp (levelStep hG (hS S) S.mT S.k d.inN d.log 1) p) -
          (d.aa / sp S.L S.k p ^ 2) • LinearMap.id) := by
  rw [h.compressL2_blockOperator_eq_sub hG, h.compressL2_blockFormInverse_one hG hU hJ hΩ hlog,
    map_sub, map_smul, LinearEquiv.conj_id]

end Lattices.SeqDom.IsFull

end CoreLean
