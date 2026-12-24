module

public import CoreLean.SFTwoLayers
public import CoreLean.WilsonLoop.Core.SequenceTruncate

@[expose] public section

/-!
# The torus sequence is upstream's sequence with a single layer

The torus sequence `𝕋 = Ω_1 = ⋯ = Ω_p`, `Ω_j = ∅` for `j > p` (`DomainSeq.torus`, the sequence of
the torus setting of Core `thm:small-field-step`) read as upstream's sequence of domains
(`DomainSeq.toSeqDom`) is upstream's `SFBounds.oneLayer` (`CoreLean/SFTwoLayers.lean`), the
sequence with the single layer `p` on the same lattice.

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.toSeqDom_torus`.

## Implementation notes

The statement is in its own file so that the modules on the sequences of domains do not import
upstream's `SF*` family.

## References

* Core, `def:sequence`, `thm:small-field-step` (the torus setting).
-/

namespace CoreLean

namespace WilsonLoop

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]

/-- **The torus sequence is upstream's sequence with the single layer `p`**
(`SFBounds.oneLayer`), formed on the lattice of any sequence `D` with the same parameters. -/
theorem toSeqDom_torus (D : DomainSeq S e he R) (p : ℕ) (hp : p ≤ S.k) :
    (torus S e he R p hp).toSeqDom = SFBounds.oneLayer D.toSeqDom p hp := by
  unfold toSeqDom SFBounds.oneLayer
  congr 1
  funext j
  by_cases h : j ≤ p
  · simp only [torus_Ω_of_le h, ite_eq_left h, Scales.toTorus_univ]
  · simp only [torus_Ω_of_lt (Nat.lt_of_not_ge h), ite_eq_right h, Scales.toTorus_empty]

end DomainSeq

end WilsonLoop

end CoreLean
