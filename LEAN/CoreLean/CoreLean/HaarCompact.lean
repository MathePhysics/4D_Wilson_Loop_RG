module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Haar

@[expose] public section

/-!
# Haar measure on a compact group: right invariance and inversion invariance

The instances that were here (`isMulRightInvariant_of_compactSpace` and
`isInvInvariant_of_compactSpace`, copied from the local library `Libraries/PeterWeyl` v0.1) are
now provided, with the same statements together with their additive versions and the uniqueness
lemma, by `CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Haar`. This module re-exports that file,
so modules importing `CoreLean.HaarCompact` keep working.
Provenance: `vendor-docs/PeterWeyl/PROVENANCE.md`.
-/
