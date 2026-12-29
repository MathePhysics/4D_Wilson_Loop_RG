module

public import CoreLean.WilsonLoop.Core.Scales

/-!
# The units of the plaquettes decrease with the scale

The plaquettes of a field of the fine lattice are bounded in the units `(a₀/a_j)²` of a scale `j`
(Core, `def:regular-fields`(i)).  These units decrease with `j`, so that a bound in the units of a
scale `j` is one in the units of every scale `i ≤ j`.

## Main statements

* `CoreLean.WilsonLoop.Scales.antitone_spacing_div_sq`: the units `(a₀/a_j)²` decrease.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

/-- **The units `(a₀/a_j)²` of the plaquettes decrease with the scale.** -/
theorem Scales.antitone_spacing_div_sq (S : Scales) :
    Antitone fun j ↦ (S.spacing 0 / S.spacing j) ^ 2 := fun _ _ hij ↦
  pow_le_pow_left₀ (div_nonneg (S.spacing_pos 0).le (S.spacing_pos _).le)
    (div_le_div_of_nonneg_left (S.spacing_pos 0).le (S.spacing_pos _) (S.spacing_monotone hij)) 2

end WilsonLoop

end CoreLean
