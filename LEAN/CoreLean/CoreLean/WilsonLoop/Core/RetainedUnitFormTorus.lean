module

public import CoreLean.RetainedUnitCovariance
public import CoreLean.WilsonLoop.Core.DirichletTorus

@[expose] public section

/-!
# Upstream's form of the unit lattice on the torus, in the concrete operators

Upstream states the form of the unit lattice (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:unit-form`, `eq:unit-form`) as `RetainedUnit.unitForm` and its bilinear form
`RetainedUnit.unitBil` (`RetainedUnitForm.lean`, `RetainedUnitCovariance.lean`), with the operator
`RetainedUnit.firstOp` of the first term, `(Q G_1 Q^*)^{-1} - 𝖺` built from the Dirichlet operators
on a domain `Ω_D` (`WalkLocal.retainedLayerInverseL`, `WalkLocal.dirichletG1`), and
`WalkLocal.dirichletH1` in the second term.  Our form (`CoreLean.WilsonLoop.unitForm`,
`Core/UnitForm.lean`) uses the concrete operators `PairConcrete.blockOperator` and
`PairConcrete.H1`.

This file rewrites upstream's form on the torus (`Ω_D = 𝕋`, the case of a step) in the concrete
operators at the pair `WalkLocal.retainedFunctionalData` of the old sequence: `firstOp` is
`blockOperator` and `dirichletH1` is `H1` (`Core/DirichletTorus.lean`).  This is the bridge
"B-retained" between upstream's two definitions of `(Q G_1 Q^*)^{-1}` and `H_1`.

## Main statements

* `CoreLean.RetainedUnit.firstOp_univ`: `firstOp` on the torus is `PairConcrete.blockOperator` at
  `retainedFunctionalData`.
* `CoreLean.RetainedUnit.dirichletH1_oldSeq_univ`: `H_1` of the old sequence on the torus is
  `PairConcrete.H1` at `retainedFunctionalData`.
* `CoreLean.RetainedUnit.unitBil_univ`, `unitForm_univ`: upstream's form of the unit lattice on the
  torus, with the concrete operators.

## Implementation notes

The pair of upstream's Dirichlet operators takes the averages with the logarithm `LogM` on all
units (`inN = True`), whereas the Core's averages, and our `CoreLean.WilsonLoop.pairData`, take the
logarithm on the ball of radius `r_G` (`Average.InBall r`, `Average.logU`).  The two agree where the
averages take the first branch on the cones the operators read; that comparison is not made here.

## References

* Core, `def:landau-operators`(iv), `def:unit-form`, `eq:unit-form`.
-/

noncomputable section

namespace CoreLean

open Lattices SequenceIndex SequenceAverages SequenceOperators CompressedInverse ConcretePairing
  PairConcrete MultiscaleAverages RetainedGauge

namespace RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) (n : ℕ)
  (U : Config N (SequenceAverages.N0 (oldSeq S n))) (J : Form1 N (SequenceAverages.N0 (oldSeq S n)))

/-- **On the torus upstream's operator of the first term of `eq:unit-form` is the concrete
`(Q G_1 Q^*)^{-1} - 𝖺`** (`PairConcrete.blockOperator`) of the old sequence at the pair
`retainedFunctionalData` (`𝖺 = 1`). -/
theorem firstOp_univ :
    firstOp hG S n Set.univ U J =
      blockOperator hG (oldSeq S n) (WalkLocal.retainedFunctionalData Set.univ U J) := by
  rw [firstOp, blockOperator, ← WalkLocal.retainedLayerInverseL_dirichletG1_torus]
  congr 1
  refine congrArg mulW (funext fun c ↦ ?_)
  simp

/-- `H_1` of the old sequence on the torus is the concrete `H_1` (`WalkLocal.dirichletH1_torus`,
with the torus of the step in the place of that of the old sequence, the same torus). -/
theorem dirichletH1_oldSeq_univ :
    WalkLocal.dirichletH1 (S := oldSeq S n) hG (Set.univ : Set (Tor (ellT S.L S.mT))) U J =
      H1 (oldSeq S n) hG (WalkLocal.retainedFunctionalData Set.univ U J) :=
  WalkLocal.dirichletH1_torus hG U J

/-- **Upstream's bilinear form of the unit lattice on the torus**, with the concrete operators
`PairConcrete.blockOperator` and `PairConcrete.H1` of the old sequence at the pair
`retainedFunctionalData`. -/
theorem unitBil_univ {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (B B' : Form1 N (nn (hS S) S.mT S.k n)) :
    unitBil hG S n Set.univ U J σ B B' =
      pairLB (oldSeq S n) N (embB S n B)
          (blockOperator hG (oldSeq S n) (WalkLocal.retainedFunctionalData Set.univ U J)
            (embB S n B')) -
        2 * pairForm1 (aC (oldSeq S n))
          (H1 (oldSeq S n) hG (WalkLocal.retainedFunctionalData Set.univ U J)
            (embB S n (σ.hmap fun c ↦ Ct2bil σ.Vref B B' (cm (hS S) S.mT S.k n c) c.1 (hS S)))) J +
        G2bil S n σ.Vref B B' := by
  rw [unitBil, firstOp_univ, dirichletH1_oldSeq_univ]

/-- **Upstream's form of the unit lattice on the torus** (`eq:unit-form`), with the concrete
operators `PairConcrete.blockOperator` and `PairConcrete.H1` of the old sequence at the pair
`retainedFunctionalData`. -/
theorem unitForm_univ {rM : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (B : Form1 N (nn (hS S) S.mT S.k n)) :
    unitForm hG S n Set.univ U J σ B =
      pairLB (oldSeq S n) N (embB S n B)
          (blockOperator hG (oldSeq S n) (WalkLocal.retainedFunctionalData Set.univ U J)
            (embB S n B)) -
        2 * pairForm1 (aC (oldSeq S n))
          (H1 (oldSeq S n) hG (WalkLocal.retainedFunctionalData Set.univ U J)
            (embB S n (σ.hmap fun c ↦ σ.Ct2 B c))) J +
        G2 S n σ.Vref B := by
  rw [unitForm, firstOp_univ, dirichletH1_oldSeq_univ]

end RetainedUnit

end CoreLean
