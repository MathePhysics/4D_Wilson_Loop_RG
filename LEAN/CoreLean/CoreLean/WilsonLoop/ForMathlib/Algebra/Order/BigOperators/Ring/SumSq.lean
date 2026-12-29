module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# A sum of squares is positive iff some term is nonzero

The companions of Mathlib's `Finset.sum_sq_eq_zero_iff`: in a linearly ordered ring a sum of
squares is positive iff one of its terms is nonzero (`Finset.sum_sq_pos_iff`), and the sum of the
squares of the components of a vector is positive iff the vector is nonzero
(`Fintype.sum_sq_pos_iff`), `|p|² > 0` for `p ≠ 0`.

## Implementation notes

Upstream's CoreLean has the real case for `Fin 4 → ℝ` as `CoreLean.SFOneLayer.sum_sq_pos`
(`SFOneLayerFibre.lean`), and proves it inline in `MomentumSymbols.phi_bounds` and in
`MomentumFibre`, `MomentumSums`; ours is `CoreLean.WilsonLoop.sum_momentum_sq_pos`
(`Core/Polarisation.lean`).

Mathlib candidates, for `Mathlib/Algebra/Order/BigOperators/Ring/Finset.lean`, next to
`Finset.sum_sq_eq_zero_iff`.
-/

@[expose] public section

variable {ι R : Type*} [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R]

/-- A sum of squares is positive iff one of its terms is nonzero. -/
theorem Finset.sum_sq_pos_iff (s : Finset ι) (f : ι → R) :
    0 < ∑ i ∈ s, f i ^ 2 ↔ ∃ i ∈ s, f i ≠ 0 := by
  rw [(sum_nonneg fun i _ ↦ sq_nonneg (f i)).lt_iff_ne', Ne, sum_sq_eq_zero_iff]
  simp only [not_forall, exists_prop]

/-- **`|p|² > 0` iff `p ≠ 0`**: the sum of the squares of the components of a vector is positive
iff the vector is nonzero. -/
theorem Fintype.sum_sq_pos_iff [Fintype ι] {f : ι → R} : 0 < ∑ i, f i ^ 2 ↔ f ≠ 0 := by
  simp [Finset.sum_sq_pos_iff, Function.ne_iff]
