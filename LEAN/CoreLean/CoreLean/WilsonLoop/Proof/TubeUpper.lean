module

public import CoreLean.WilsonLoop.Proof.Tube

/-!
# A uniform upper bound for the tube

## Main statement

`Tube.upper_le_of_t_le` bounds the upper edge by `(2 + b) K` when the cutoff `K` dominates
the target inverse square and `b` bounds the upper slope.

## Implementation notes

The argument of `Tube.upper` is the distance from the cutoff. At order `j` this is `K - j`,
which is at most `K` even for `j > K` by truncated subtraction.

## References

[WL] `def:tube`, `eq:tube-class`, `eq:tube-couplings`. Supplement `eq:fresh-distance`,
`prop:two-run-stopping`.
-/

public section

namespace CoreLean.WilsonLoop

/-- By [WL] `eq:tube-class` and `eq:tube-couplings`, the upper edge at any distance
`n ≤ K` is at most `(2 + b) K` once `T.t ≤ K` and `T.b' ≤ b`. -/
theorem Tube.upper_le_of_t_le {𝔠 : TubeClass} (T : Tube 𝔠) {K n : ℕ} {b : ℝ}
    (ht : T.t ≤ K) (hb : T.b' ≤ b) (hn : n ≤ K) :
    T.upper n ≤ (2 + b) * K := by
  have hb₀ : 0 ≤ b := T.b'_pos.le.trans hb
  have hslope : T.b' * n ≤ b * K :=
    mul_le_mul hb (Nat.cast_le.mpr hn) n.cast_nonneg hb₀
  rw [Tube.upper]
  linarith only [ht, T.CW_lt_t_div, T.t_pos, hslope]

end CoreLean.WilsonLoop
