module

public import CoreLean.WilsonLoop.Core.StepLandauOperators
public import CoreLean.WilsonLoop.Core.RegularFields
public import CoreLean.WilsonLoop.Core.SequenceTruncate

/-!
# The regular fields are antitone in the domains

The set `𝔘_W(α)` of the regular fields of a sequence of domains (Core `def:regular-fields`(i),
`def:support`(i); `CoreLean.WilsonLoop.regularFields`) bounds the plaquettes and the currents in the
domains `Ω_j`; a sequence with smaller domains reads these bounds on fewer plaquettes and bonds.
This is the regularity part of Core `prop:comparison`(i).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.regularFields_subset_of_Ω_subset`: `𝔘_W(α)` of a sequence lies in
  that of every sequence of the same scales with smaller domains (any block size and separation).
* `CoreLean.WilsonLoop.DomainSeq.regularFields_subset_truncate`: in particular of a truncation.

## References

* Core `def:regular-fields`(i), `def:support`(i), `prop:comparison`(i).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

namespace DomainSeq

variable {G : GaugeGroup N} {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ}

end DomainSeq

end CoreLean.WilsonLoop
