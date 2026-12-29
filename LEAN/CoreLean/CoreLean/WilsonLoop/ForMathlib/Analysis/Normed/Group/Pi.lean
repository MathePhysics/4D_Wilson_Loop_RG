module

public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Data.Finset.Piecewise

/-!
# The sup norm of a finite product: monotonicity and piecewise functions

The sup norm `‖f‖ = sup_i ‖f i‖` of a function on a finite type is monotone in the norms of the
coordinates, and a function glued from two others on a finite set has at most the larger of their
norms; in particular a function which is `f` on `T` and `0` elsewhere has norm at most `‖f‖`.

## Main results

* `Pi.norm_mono`: `‖f‖ ≤ ‖g‖` if `‖f i‖ ≤ ‖g i‖` for every `i` (the analogue of `lp.norm_mono`);
  `Pi.norm_congr`: `‖f‖ = ‖g‖` if `‖f i‖ = ‖g i‖` for every `i`.
* `Finset.norm_piecewise_le`: `‖T.piecewise f g‖ ≤ max ‖f‖ ‖g‖`.
* `Finset.norm_piecewise_zero_le`: `‖T.piecewise f 0‖ ≤ ‖f‖`; it keeps the parameters
  `s` on a component `Y` and `0` elsewhere in the polydisc of the localisation field
  (`CoreLean.WilsonLoop.LocalisationField.piecewise_mem_domain`).

## Implementation notes

Mathlib candidates, for `Mathlib/Analysis/Normed/Group/Constructions.lean`, next to
`pi_norm_le_iff_of_nonneg`.
-/

@[expose] public section

variable {ι : Type*} [Fintype ι] {E F : ι → Type*} [∀ i, SeminormedAddGroup (E i)]
  [∀ i, SeminormedAddGroup (F i)]

namespace Pi

/-- The sup norm is monotone in the norms of the coordinates. -/
theorem norm_mono {f : ∀ i, E i} {g : ∀ i, F i} (h : ∀ i, ‖f i‖ ≤ ‖g i‖) : ‖f‖ ≤ ‖g‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg g)).2 fun i ↦ (h i).trans (norm_le_pi_norm g i)

/-- The sup norm depends on the norms of the coordinates only. -/
theorem norm_congr {f : ∀ i, E i} {g : ∀ i, F i} (h : ∀ i, ‖f i‖ = ‖g i‖) : ‖f‖ = ‖g‖ :=
  le_antisymm (norm_mono fun i ↦ (h i).le) (norm_mono fun i ↦ (h i).ge)

end Pi

namespace Finset

variable (T : Finset ι) [∀ j, Decidable (j ∈ T)]

/-- A function glued from `f` on `T` and `g` elsewhere has at most the larger of their sup
norms. -/
theorem norm_piecewise_le (f g : ∀ i, E i) : ‖T.piecewise f g‖ ≤ max ‖f‖ ‖g‖ :=
  (pi_norm_le_iff_of_nonneg ((norm_nonneg f).trans (le_max_left _ _))).2 fun i ↦ by
    by_cases hi : i ∈ T
    · simpa [hi] using (norm_le_pi_norm f i).trans (le_max_left _ _)
    · simpa [hi] using (norm_le_pi_norm g i).trans (le_max_right _ _)

/-- The function which is `f` on `T` and `0` elsewhere has sup norm at most `‖f‖`. -/
theorem norm_piecewise_zero_le (f : ∀ i, E i) : ‖T.piecewise f 0‖ ≤ ‖f‖ :=
  Pi.norm_mono fun i ↦ by by_cases hi : i ∈ T <;> simp [hi]

end Finset
