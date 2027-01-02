module

public import CoreLean.WilsonLoop.Proof.LargeFieldConstants
public import CoreLean.WilsonLoop.Proof.OldComponentSums

/-!
# Labelled terms at the stopping step and sums over old components

## Main definitions

* `StoppingTerms` records the labelled terms and the identity of [WL] `thm:stopping-identity`.
* `StoppingTerms.NumeratorBoundWith` is the integrated bound implied by `DressedLoopBoundWith`.
* `LargeFieldConstants` collects the constants of [WL] `eq:attached-weight`.

## Main statements

* `StoppingTerms.norm_le` proves the uniform bound from the term and large-field weight estimates.
* `StoppingTerms.NumeratorBoundWith.summable_and_tsum_indicator_norm_le` combines the integrated
  bound with `LargeFieldWeightWith` to bound the sum of masses and absolute numerators.

## Implementation notes

This module only re-exports `StoppingTermsBasic`, `LargeFieldConstants` and `OldComponentSums`.
Import the narrower module when one suffices.

`OldComponentSums` imports the labelled terms and their bounds from `StoppingTermsBasic`.
The constants are independent of the choice of terms.

## References

[WL] `thm:stopping-identity`, `prop:large-field-weight`, `thm:uniform-bound`, `lem:old-component`.
-/
