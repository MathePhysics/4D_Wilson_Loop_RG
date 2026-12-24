module

public import Mathlib.Topology.Algebra.Group.Units
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-!
# The unitary elements among the units of a topological star monoid

## Main statements

* `Unitary.continuous_toUnits`: the inclusion `Unitary.toUnits : unitary R → Rˣ` is continuous
  for the topology of the units.
* `Unitary.range_toUnits`: its range is the set of the units with a unitary value.
* `Unitary.isCompact_setOf_val_mem`, `Unitary.isCompact_of_isClosed`: if `unitary R` is compact,
  the units with a unitary value form a compact subset of `Rˣ`, and so does every closed set of
  such units.  For `R = M_n(ℝ)` or `M_n(ℂ)`: a closed subgroup of `GL_n` of unitary matrices is
  compact.

Mathlib candidates, for `Mathlib/Topology/Algebra/Star/Unitary.lean`.
-/

namespace Unitary

variable {R : Type*} [Monoid R] [StarMul R] [TopologicalSpace R]

/-- The inclusion of the unitary elements into the units is continuous. -/
@[continuity, fun_prop]
theorem continuous_toUnits [ContinuousStar R] : Continuous (toUnits : unitary R → Rˣ) :=
  Units.continuous_iff.2 ⟨continuous_subtype_val, continuous_star.comp continuous_subtype_val⟩

omit [TopologicalSpace R] in
/-- The range of `Unitary.toUnits` is the set of the units with a unitary value. -/
theorem range_toUnits : Set.range (toUnits : unitary R → Rˣ) = {u : Rˣ | (u : R) ∈ unitary R} :=
  Set.ext fun u ↦ ⟨by rintro ⟨v, rfl⟩; exact v.2, fun hu ↦ ⟨⟨u, hu⟩, Units.ext rfl⟩⟩

/-- If the unitary elements form a compact space, the units with a unitary value form a compact
subset of the units. -/
theorem isCompact_setOf_val_mem [ContinuousStar R] [CompactSpace (unitary R)] :
    IsCompact {u : Rˣ | (u : R) ∈ unitary R} :=
  range_toUnits (R := R) ▸ isCompact_range continuous_toUnits

/-- If the unitary elements form a compact space, a closed set of units with unitary values is
compact. -/
theorem isCompact_of_isClosed [ContinuousStar R] [CompactSpace (unitary R)] {s : Set Rˣ}
    (hs : IsClosed s) (h : ∀ u ∈ s, (u : R) ∈ unitary R) : IsCompact s :=
  isCompact_setOf_val_mem.of_isClosed_subset hs h

end Unitary
