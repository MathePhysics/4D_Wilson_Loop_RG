module

public import CoreLean.WalkAverageCharts
public import CoreLean.WilsonLoop.Core.SequenceMeanTransports

/-!
# The cone conditions of the transports as upstream's

The cone conditions on the transports read by the operators of a sequence
(`Core/SequenceMeanTransports.lean`) take the domain and the logarithm of the averages as
parameters.  Upstream states the same conditions for the averages with the logarithm series on
all of `GL(N, ℂ)` (`SFCov.QGood1`, `SFCov.QGood`), and proves under them the covariance of the
averages `Q` and `Q'` of a sequence at a bond and at a point (`SFCov.Qseq_gauge_loc`,
`SFCov.Qpseq_gauge_loc`, Core `thm:propagators`(iii)).  This file relates the two: at
`(True, LogM)` the condition of a bond is upstream's `SFCov.QGood1`, and the condition of a site
implies upstream's `SFCov.QGood`, while the converse fails (`SFCov.QGood` asks nothing of the
quotients of the holonomies).  It also shows that the condition of a bond implies the condition
of the first end of the bond.

## Main statements

* `CoreLean.WilsonLoop.meanTransportsConeBond_logM_iff`: `MeanTransportsConeBond` at
  `(True, LogM)` is `SFCov.QGood1` (the loops of every bond lie in the domain `True` of that
  average, `RelativeAverage.loopsIn_true`).
* `CoreLean.WilsonLoop.MeanTransportsConeSite.qGood`: `MeanTransportsConeSite` at `(True, LogM)`
  implies `SFCov.QGood`.
* `CoreLean.WilsonLoop.MeanTransportsConeBond.meanTransportsConeSite`: the cone condition of a
  bond contains that of its first end.

## Implementation notes

* The bridges are kept apart from the definitions so that the definitions do not import upstream's
  covariance theory of the operators (`SFCovarianceLoc1.lean`, `WalkAverageCharts.lean` and their
  imports).
* Upstream's `SFCov.QGood` asks only that the relative exponents of the transports at the centres
  of the blocks be at most `2^{-10}`, not that the quotients of the holonomies lie in the domain
  of the logarithm (`RelativeAverage.GoodAt`): with the total logarithm `LogM` it does not make the
  transports the means of `lem:group-mean`.  `MeanTransportsConeSite` asks `GoodAt`, so that the
  bridge to `SFCov.QGood` is an implication.

## References

* Core, `def:group-mean`, `lem:group-mean`, `prop:relative-average`, `thm:propagators`(iii).
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open MultiscaleAverages

variable {N h m k : ℕ} {U : Config N (nn h m k 0)}

/-- With the logarithm series on all of `GL(N, ℂ)`, the cone condition of a bond is upstream's
`SFCov.QGood1`. -/
theorem meanTransportsConeBond_logM_iff :
    ∀ (j : ℕ) (κ : Fin 4) (y : Site (nn h m k j)),
      MeanTransportsConeBond h m k (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
        j κ y ↔
        SFCov.QGood1 h m k U j κ y
  | 0, _, _ => Iff.rfl
  | j + 1, κ, y => by
    simp only [MeanTransportsConeBond, SFCov.QGood1, meanTransportsConeBond_logM_iff j,
      RelativeAverage.loopsIn_true, true_and]

/-- With the logarithm series on all of `GL(N, ℂ)`, the cone condition of a site implies upstream's
`SFCov.QGood`, which asks only the bound on the relative exponents of the transports
(`RelativeAverage.GoodAt.expsG_le`). -/
theorem MeanTransportsConeSite.qGood :
    ∀ {j : ℕ} {y : Site (nn h m k j)},
      MeanTransportsConeSite h m k (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
        j y → SFCov.QGood h m k U j y
  | 0, _, _ => trivial
  | _ + 1, _, hy => ⟨hy.1.expsG_le, fun x ↦ (hy.2 x).qGood⟩

/-- **The cone condition of a bond contains that of its first end** (Core, `def:operators`: the
block of the first end `y` of a bond lies in the box of the bond): if the cone condition of `Q_j`
holds at the bond `(y, κ)` of `T^{(j)}`, `j ≤ k`, then that of `Q'_j` holds at `y`, the bonds
`(z, κ)` from the points `z` of the block of `L y` being bonds of the box (`SFCov.boxBond_self`). -/
theorem MeanTransportsConeBond.meanTransportsConeSite {inN : (Matrix (Fin N) (Fin N) ℂ)ˣ → Prop}
    {log : (Matrix (Fin N) (Fin N) ℂ)ˣ → Matrix (Fin N) (Fin N) ℂ} :
    ∀ {j : ℕ}, j ≤ k → ∀ {κ : Fin 4} {y : Site (nn h m k j)},
      MeanTransportsConeBond h m k inN log U j κ y → MeanTransportsConeSite h m k inN log U j y
  | 0, _, _, _, _ => trivial
  | j + 1, hj, κ, _, hy => ⟨hy.1, fun x ↦ meanTransportsConeSite (by omega)
      (hy.2.2.2.2 κ _ (SFCov.boxBond_self _ h (four_mul_add_two_le_nn h m k j (by omega)) κ x))⟩

end WilsonLoop

end CoreLean
