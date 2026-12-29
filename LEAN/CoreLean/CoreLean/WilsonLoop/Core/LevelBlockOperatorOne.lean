module

public import CoreLean.WilsonLoop.Core.FullSeqBlockFormOne
public import CoreLean.WilsonLoop.Core.LevelLandauInvertible

/-!
# The block operator of a level at `U = 1` in terms of the operators of the levels

The old sequence of the level `j ≤ n` on the torus `𝕋_m` of the chain (`levelSeq`) is full of the
order `j` (`DomainSeq.isFull_oldSeq_torus`), and the pair of the level at `U = 1` is the pair
`(1, 0)` with `𝖺 = 1` and the logarithm `logU` (`levelUnitData_one_pair`).  So the operator
`(Q G_1 Q^*)⁻¹ - 𝖺` of the first term of Core `eq:unit-form` of the level at `U = 1`, read on the
bonds of the layer `T^{(j)}`, is `(Q̃ (Δ_𝖺)_ℝ⁻¹ Q̃ᵀ)⁻¹ - a_j^{-2}`, with the composite
`Q̃ = Q̃_{j-1}(1) ⋯ Q̃_0(1)` of the steps of the levels
(`Lattices.SeqDom.IsFull.compressL2_blockOperator_one`), and
`Δ_𝖺(1) = a₀⁻² 𝐇(1) + a₀⁻² D R(1) Dᵀ + a_j⁻² Q̃ᵀQ̃`
(`Lattices.SeqDom.IsFull.compressL2_DeltaA_eq`, `Lattices.SeqDom.IsFull.bondAverageL2_one`).

## Main statements

* `ZeroCouplingSetting.isFull_levelSeq`: the old sequence of the level `j` is full of the order
  `j`.
* `ZeroCouplingSetting.compressL2_blockOperator_levelUnitData_one`: **the block operator of the
  level `j` at `U = 1` is `(Q̃ (Δ_𝖺)_ℝ⁻¹ Q̃ᵀ)⁻¹ - a_j^{-2}`** read on the bonds of `T^{(j)}`.

## References

* Core `def:landau-operators`(iv), `def:unit-form`, `eq:unit-form`; Supplement `S-sec:symbols`
  ("Symbols").
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open _root_.CoreLean.GaugeGroup _root_.CoreLean.GaugeGroup.LieSpace Lattices PairConcrete
  SequenceAverages SequenceOperators MultiscaleAverages

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

/-- The currying `Fin 4 × Site n → M_N(ℂ) ≃ Form1 N n` of the `1`-forms. -/
local notation "curryF" n => LinearEquiv.curry ℂ (Matrix (Fin N) (Fin N) ℂ) (Fin 4) (Site n)

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The old sequence of the level `j ≤ n` is full of the order `j`**: it is the old sequence of
the step `j` of the torus sequence `𝕋 = Ω_1 = ⋯ = Ω_{j+1}` (`DomainSeq.isFull_oldSeq_torus`). -/
theorem isFull_levelSeq (n m j : ℕ) (hj : j ≤ n) : (P.levelSeq n m j hj).IsFull j :=
  DomainSeq.isFull_oldSeq_torus _ j.le_succ

/-- **The block operator `(Q G_1 Q^*)⁻¹ - 𝖺` of the level `j` at `U = 1` is
`(Q̃ (Δ_𝖺)_ℝ⁻¹ Q̃ᵀ)⁻¹ - a_j^{-2}`** (Core `eq:unit-form`), read on the bonds of the layer
`T^{(j)}` (`lbondL2`), with the composite `Q̃ = Q̃_{j-1}(1) ⋯ Q̃_0(1)` of the steps of the levels:
the pair of the level at `1` is `(1, 0)` with `𝖺 = 1` (`levelUnitData_one_pair`), and the old
sequence is full of the order `j` (`isFull_levelSeq`,
`Lattices.SeqDom.IsFull.compressL2_blockOperator_one`). -/
theorem compressL2_blockOperator_levelUnitData_one (n m j : ℕ) (hj : j ≤ n) :
    compressL2 G.lieInput_of_compactSpace ((blockOperator G.lieInput_of_compactSpace
        (P.levelSeq n m j hj) (P.levelUnitData n m j hj 1).pair).restrictScalars ℝ) =
      ((P.isFull_levelSeq n m j hj).lbondL2 G.lieInput_of_compactSpace).symm.toLinearEquiv.conj
        (LinearMap.blockFormInverse (compressL2 G.lieInput_of_compactSpace
            (((curryF (SequenceAverages.N0 (P.levelSeq n m j hj))).symm.conj
              (DeltaA (P.levelSeq n m j hj) G.lieInput_of_compactSpace (Average.InBall P.r)
                Average.logU 1 1 Set.univ (aC_ne _))).restrictScalars ℝ))
          (seqComp (levelStep G.lieInput_of_compactSpace (hS (P.levelSeq n m j hj))
            (P.levelSeq n m j hj).mT (P.levelSeq n m j hj).k (Average.InBall P.r) Average.logU 1)
            j) -
          (sp (P.levelSeq n m j hj).L (P.levelSeq n m j hj).k j ^ 2)⁻¹ • LinearMap.id) := by
  rw [levelUnitData_one_pair, (P.isFull_levelSeq n m j hj).compressL2_blockOperator_one
    G.lieInput_of_compactSpace rfl rfl rfl Average.logU_one,
    show (pairData (P.levelSeq n m j hj) P.r 1 0 1).aa = 1 from rfl, one_div]
  rfl

end ZeroCouplingSetting

end CoreLean.WilsonLoop
