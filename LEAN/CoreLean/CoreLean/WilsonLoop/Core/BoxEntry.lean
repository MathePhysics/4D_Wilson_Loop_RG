module

public import CoreLean.WilsonLoop.Core.ShellForest

/-!
# Bonds in the entry gauge of a box

## Main definitions

* `IsEntrySupport x₀ ℓv μ S`: every bond of `S` meets the box with corner `x₀` and sides `ℓv`,
  and none of them is a bond of direction `μ` ending in the box.

## Main statements

* `isEntrySupport_ne`: the bonds on which two functions differ form such a support, if the
  functions agree away from the box and on the entry bonds. `isEntrySupport_ne_zero` is the case
  of one form on the positive bonds.
* `IsEntrySupport.not_sub_unit`, `IsEntrySupport.not_add_unit_sub_unit`: below a transverse bond
  of the support, both sides of direction `μ` of the plaquette are outside it.
* `IsEntrySupport.mem_box`, `IsEntrySupport.side_le`: a bond of direction `μ` in the support
  leaves the box through its upper face.
* `IsEntrySupport.not_transverse_add_unit`: the transverse bond at the end of such a bond is
  outside the support.
* `IsEntrySupport.val_sub_unit_lt`, `IsEntrySupport.upper_dist_add_unit_lt`: the distances to
  the entry face and to an upper face decrease along the two lines of bonds.

## Implementation notes

The support can record disagreement of two fields or nonvanishing of one form. The two lemmas on
the decreasing distances assume only that the side in the direction of the step is shorter than
the period; the others need no bound on the sides. The costs along a line are summed by
`Finset.le_sum_range_of_step_le`.

## References

Core, `lem:box-gauges`(ii), (iii).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {m : ℕ} [NeZero m] {x₀ x : Site m} {ℓv : Fin 4 → ℕ} {μ ν : Fin 4}

/-- A set of bonds that meet the box with corner `x₀` and sides `ℓv`, disjoint from the bonds
of direction `μ` ending in the box (Core, `lem:box-gauges`(ii), (iii), with `μ` in place of
`0`). -/
structure IsEntrySupport (x₀ : Site m) (ℓv : Fin 4 → ℕ) (μ : Fin 4)
    (S : Fin 4 → Site m → Prop) : Prop where
  /-- A bond of the set has an end in the box. -/
  meets : ∀ {ν x}, S ν x → x ∈ Cubes.box x₀ ℓv ∨ x + unit m ν ∈ Cubes.box x₀ ℓv
  /-- The bond of direction `μ` that ends at a point of the box is not in the set. -/
  not_entry : ∀ {x}, x ∈ Cubes.box x₀ ℓv → ¬ S μ (x - unit m μ)

/-- If two functions agree on the bonds with no end in the box and on the entry bonds, then
the bonds on which they differ form an entry support (Core, `lem:box-gauges`(ii)). -/
theorem isEntrySupport_ne {E : Type*} {f g : Fin 4 → Site m → E}
    (hoff : ∀ ν x, x ∉ Cubes.box x₀ ℓv → x + unit m ν ∉ Cubes.box x₀ ℓv → f ν x = g ν x)
    (hen : ∀ x ∈ Cubes.box x₀ ℓv, f μ (x - unit m μ) = g μ (x - unit m μ)) :
    IsEntrySupport x₀ ℓv μ (fun ν x ↦ f ν x ≠ g ν x) where
  meets hn := or_iff_not_and_not.mpr fun h ↦ hn (hoff _ _ h.1 h.2)
  not_entry hx hn := hn (hen _ hx)

/-- If a form vanishes on the bonds with no end in the box and on the entry bonds, then the
bonds on which it does not vanish form an entry support (Core, `lem:box-gauges`(iii)). -/
theorem isEntrySupport_ne_zero {E : Type*} [Zero E] {B : Fin 4 × Site m → E}
    (hsupp : ∀ b, B b ≠ 0 → b.2 ∈ Cubes.box x₀ ℓv ∨ b.2 + unit m b.1 ∈ Cubes.box x₀ ℓv)
    (hen : ∀ x ∈ Cubes.box x₀ ℓv, B (μ, x - unit m μ) = 0) :
    IsEntrySupport x₀ ℓv μ (fun ν x ↦ B (ν, x) ≠ 0) where
  meets hn := hsupp _ hn
  not_entry hx hn := hn (hen _ hx)

namespace IsEntrySupport

variable {S : Fin 4 → Site m → Prop} (h : IsEntrySupport x₀ ℓv μ S)

include h

/-! ### Transverse bonds -/

/-- The two ends of a transverse bond have the same coordinate `μ`, so whichever lies in the
box bounds it. -/
theorem val_lt (hν : ν ≠ μ) (hx : S ν x) : (x μ - x₀ μ).val < ℓv μ := by
  rcases h.meets hx with hx | hx
  · exact mem_box_iff_val.mp hx μ
  · simpa [unit, hν.symm] using mem_box_iff_val.mp hx μ

/-- Below a transverse bond, the coordinate `μ` decreases with each step towards the entry
face. -/
theorem val_sub_unit_lt (hm : ℓv μ < m) (hν : ν ≠ μ) (hx : S ν (x - unit m μ)) :
    ((x - unit m μ) μ - x₀ μ).val < (x μ - x₀ μ).val := by
  have he := val_add_unit_sub (lt_of_le_of_lt (h.val_lt hν hx) hm) μ
  rw [sub_add_cancel, ite_eq_left rfl] at he
  omega

/-! ### Bonds through the upper face -/

/-- A bond of direction `μ` in the support starts in the box. -/
theorem mem_box (hx : S μ x) : x ∈ Cubes.box x₀ ℓv :=
  (h.meets hx).resolve_right fun hy ↦ h.not_entry hy (by simpa using hx)

/-- A bond of direction `μ` in the support ends above the upper face. No restriction on the
side lengths is needed. -/
theorem side_le (hx : S μ x) : ℓv μ ≤ ((x + unit m μ) μ - x₀ μ).val := by
  refine le_of_not_gt fun ht ↦ h.not_entry (x := x + unit m μ) (mem_box_iff_val.mpr fun i ↦ ?_)
    (by simpa using hx)
  rcases eq_or_ne i μ with rfl | hi
  · exact ht
  · simpa [unit, hi] using mem_box_iff_val.mp (h.mem_box hx) i

/-- The transverse bond at the end of a bond of direction `μ` in the support lies above the
box, hence outside the support. -/
theorem not_transverse_add_unit (hν : ν ≠ μ) (hx : S μ x) : ¬ S ν (x + unit m μ) :=
  fun hn ↦ (h.side_le hx).not_gt (h.val_lt hν hn)

/-- Start of the line along the upper face: the distance to the end of the box in the
direction `ν` is below the side. -/
theorem upper_dist_lt_side (hx : S μ x) (ν : Fin 4) :
    ℓv ν - 1 - (x ν - x₀ ν).val < ℓv ν := by
  have := mem_box_iff_val.mp (h.mem_box hx) ν
  omega

/-- Along the upper face, the distance to the end of the box in the direction `ν` decreases
with each step. -/
theorem upper_dist_add_unit_lt (hm : ℓv ν < m) (hx : S μ x) (hy : S μ (x + unit m ν)) :
    ℓv ν - 1 - ((x + unit m ν) ν - x₀ ν).val < ℓv ν - 1 - (x ν - x₀ ν).val := by
  have ht := mem_box_iff_val.mp (h.mem_box hx) ν
  have ht' := mem_box_iff_val.mp (h.mem_box hy) ν
  have he := val_add_unit_sub (lt_of_le_of_lt ht hm) ν
  rw [ite_eq_left rfl] at he
  omega

/-! ### The sides of direction `μ` below a transverse bond -/

/-- The bond of direction `μ` ending at the start of a transverse bond of the support is
outside the support. -/
theorem not_sub_unit (hν : ν ≠ μ) (hx : S ν x) : ¬ S μ (x - unit m μ) :=
  fun hn ↦ (h.val_lt hν hx).not_ge (by simpa using h.side_le hn)

/-- The bond of direction `μ` ending at the end of a transverse bond of the support is outside
the support. -/
theorem not_add_unit_sub_unit (hν : ν ≠ μ) (hx : S ν x) : ¬ S μ (x + unit m ν - unit m μ) :=
  fun hn ↦ (h.val_lt hν hx).not_ge (by simpa [unit, hν.symm] using h.side_le hn)

end IsEntrySupport

end CoreLean.WilsonLoop
