module

public import CoreLean.SequencesTorus

/-!
# Separation in a sequence of domains

For a sequence of domains `S : SeqDom`, the separation condition uses the threshold
`R M` in units of the lattice spacing, where the block size is `M = L ^ mM`.

## Main statements

* `SeqDom.eight_mul_sq_le_RM` bounds `R M` below by `8 L²` for `mM ≥ 2` and `R ≥ 8`.

## Implementation notes

The estimate uses only the parameters of the sequence, so it applies both to walk
families and to the change of variables in the chart.

## References

* Core `def:sequence`, `eq:separation`, `eq:minimiser-transpose`.
* Supplement `lem:chart-source`.
-/

public section

namespace CoreLean.Lattices.SeqDom

/-- The separation used for the transpose in Core `eq:minimiser-transpose` and
Supplement `lem:chart-source` follows already from `M ≥ L²` and `R ≥ 8`. -/
theorem eight_mul_sq_le_RM {S : SeqDom}
    (hm : 2 ≤ S.mM) (hR : 8 ≤ S.R) : 8 * S.L ^ 2 ≤ S.R * S.L ^ S.mM :=
  Nat.mul_le_mul hR (Nat.pow_le_pow_right S.Lpos hm)

end CoreLean.Lattices.SeqDom
