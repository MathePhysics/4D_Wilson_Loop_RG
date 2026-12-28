module

public import CoreLean.WilsonLoop.Core.SupportedConfigBridge

/-!
# Hilbert–Schmidt plaquette bounds on a finite set of sites

## Main statements

* `plaqIn_coe_iff` identifies upstream's `PlaqIn` with containment of the four corners.
* `plaqBoundHS_toConfig_iff_forall_plaqCorners_subset` expresses `PlaqBoundHS` using `plaqDev`.
* `plaqBoundHS_toConfig_iff` restricts the test to positive plaquettes for a nonnegative bound.

## Implementation notes

The bound for all pairs of directions includes the trivial plaquettes with equal directions.
Only the passage from positive plaquettes to all pairs uses nonnegativity.

## References

* Core, `def:bonds`, `def:regular-fields`(i), `def:support`(i), `prop:regular-averages`.
-/
