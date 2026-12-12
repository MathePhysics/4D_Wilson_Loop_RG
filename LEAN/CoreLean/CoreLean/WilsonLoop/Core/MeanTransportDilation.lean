import CoreLean.WilsonLoop.Core.MeanTransport
import CoreLean.WilsonLoop.Core.MinimiserDilation

/-!
# The mean transport rule in two readings of the lattices

The transport rules of the Core (`def:transports`) are built from the lattices only: the axial
transport is the transport along the stair from the centre of a block, and the mean transport is
the mean `m` of the transports along the paths of `𝐆(y, x)` (`def:group-mean`(ii)) on the
domain of the mean.  On two readings `S`, `S'` of the same lattices (`Scales.IsDilation`) the mean
rule of `S'` is therefore the mean rule of `S` read in the units of `S'`
(`TransportRule.IsDilation`); this is what `axialMinimiser_cast` needs of the rule of the step
(`TransportRule.mean`).

## Main statements

* `CoreLean.WilsonLoop.TransportRule.isDilation_mean` (sorried): the mean rules of two readings
  are related.

## References

* Core, `def:transports`, `def:group-mean`(ii).
* [WL], the proof of `lem:infinite-volume` (the change of units).
-/

namespace CoreLean.WilsonLoop.TransportRule

variable {N : ℕ} {G : GaugeGroup N} {S S' : Scales}

/-- **The mean rules of two readings of the lattices are related** (Core, `def:transports`, the
rule `m`): on two readings `S`, `S'` of the same lattices, the mean transport of the transported
field from the centre of the block of the transported point is the mean transport, with the
transport along the stair `TransportRule.ax` off the domain of the mean.  Both the domain of the
mean (`Scales.MeanDomain`) and the transports read the blocks `B^1(y)` and the paths `𝐆(y, x)`
of the lattice `T^{(n)}` only, which are the same in the two readings. -/
theorem isDilation_mean (h : S.IsDilation S') {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) :
    (mean S hr hG).IsDilation h (mean S' hr hG) := by
  sorry

end CoreLean.WilsonLoop.TransportRule
