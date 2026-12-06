import CoreLean.SFCovarianceLoc1
import CoreLean.WilsonLoop.Core.SequenceMeanTransports

/-!
# The cone conditions of the transports as upstream's

The cone conditions on the transports read by the operators of a sequence
(`Core/SequenceMeanTransports.lean`) take the domain and the logarithm of the averages as
parameters.  Upstream states the same conditions for the averages with the logarithm series on
all of `GL(N, ℂ)` (`SFCov.QGood1`, `SFCov.QGood`), and proves under them the covariance of the
averages `Q` and `Q'` of a sequence at a bond and at a point (`SFCov.Qseq_gauge_loc`,
`SFCov.Qpseq_gauge_loc`, Core `thm:propagators`(iii)).  This file identifies the two.

## Main statements

* `CoreLean.WilsonLoop.meanTransportsConeBond_logM_iff`: `MeanTransportsConeBond` at
  `(True, LogM)` is `SFCov.QGood1` (the loops of every bond lie in the domain `True` of that
  average, `RelativeAverage.loopsIn_true`).
* `CoreLean.WilsonLoop.meanTransportsConeSite_logM_iff`: `MeanTransportsConeSite` at
  `(True, LogM)` is `SFCov.QGood`.

## Implementation notes

The bridges are kept apart from the definitions so that the definitions do not import upstream's
covariance theory of the operators (`SFCovarianceLoc1.lean` and its imports).

## References

* Core, `def:group-mean`, `lem:group-mean`, `prop:relative-average`, `thm:propagators`(iii).
-/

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

/-- With the logarithm series on all of `GL(N, ℂ)`, the cone condition of a site is upstream's
`SFCov.QGood`. -/
theorem meanTransportsConeSite_logM_iff :
    ∀ (j : ℕ) (y : Site (nn h m k j)),
      MeanTransportsConeSite h m k (fun _ ↦ True) (fun W ↦ LogM (W : Matrix (Fin N) (Fin N) ℂ)) U
        j y ↔
        SFCov.QGood h m k U j y
  | 0, _ => Iff.rfl
  | j + 1, y => by
    simp only [MeanTransportsConeSite, SFCov.QGood, meanTransportsConeSite_logM_iff j]

end WilsonLoop

end CoreLean
