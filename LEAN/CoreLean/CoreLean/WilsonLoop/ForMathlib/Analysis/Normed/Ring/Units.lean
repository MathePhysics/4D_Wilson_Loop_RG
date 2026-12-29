module

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Normed.Ring.Units

/-!
# A total map to the units, analytic at the units

`Units.unitOrOne a` is `a` as a unit when `a` is a unit, and `1` otherwise.  It is a left inverse
of the coercion `Mˣ → M` (`Units.unitOrOne_val`), defined on all of `M`, like `Ring.inverse` is
a total inverse.  In a complete normed algebra the units are open (`Units.isOpen`), so near a unit
it is the identity, and its values are analytic there (`analyticAt_val_unitOrOne`).

It lets an analytic statement about functions of units, along analytic families of units, be read
as an analytic statement about a function on the whole algebra: the function composed with
`Units.unitOrOne`.

A Mathlib candidate, for `Mathlib/Analysis/Normed/Ring/Units.lean`.

## Main definitions

* `Units.unitOrOne a`: `a` as a unit if it is one, and `1` otherwise.

## Main statements

* `Units.unitOrOne_val`: `Units.unitOrOne u = u` for a unit `u`.
* `Units.val_unitOrOne_eventuallyEq`: near a unit of a complete normed ring, the values of
  `Units.unitOrOne` are the identity.
* `analyticAt_val_unitOrOne`: they are analytic at a unit of a complete normed algebra.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace Units

variable {M : Type*} [Monoid M]

open Classical in
/-- **`a` as a unit if it is one, and `1` otherwise**: a total left inverse of the coercion
`Mˣ → M` (`Units.unitOrOne_val`). -/
def unitOrOne (a : M) : Mˣ :=
  if h : IsUnit a then h.unit else 1

theorem val_unitOrOne_of_isUnit {a : M} (h : IsUnit a) : (unitOrOne a : M) = a := by
  simp [unitOrOne, h]

theorem unitOrOne_of_not_isUnit {a : M} (h : ¬IsUnit a) : unitOrOne a = 1 := by
  simp [unitOrOne, h]

/-- `Units.unitOrOne` is a left inverse of the coercion. -/
@[simp]
theorem unitOrOne_val (u : Mˣ) : unitOrOne (u : M) = u :=
  Units.ext (val_unitOrOne_of_isUnit u.isUnit)

@[simp]
theorem unitOrOne_one : unitOrOne (1 : M) = 1 :=
  unitOrOne_val 1

/-- **Near a unit of a complete normed ring, the values of `Units.unitOrOne` are the identity**:
the units are open (`Units.isOpen`). -/
theorem val_unitOrOne_eventuallyEq {R : Type*} [NormedRing R] [HasSummableGeomSeries R] {a : R}
    (h : IsUnit a) : (fun x ↦ (unitOrOne x : R)) =ᶠ[𝓝 a] id :=
  eventually_of_mem (Units.isOpen.mem_nhds h) fun _ hx ↦ val_unitOrOne_of_isUnit hx

end Units

/-- **The values of `Units.unitOrOne` are analytic at a unit** of a complete normed algebra: there
they are the identity near the unit (`Units.val_unitOrOne_eventuallyEq`). -/
theorem analyticAt_val_unitOrOne {𝕜 R : Type*} [NontriviallyNormedField 𝕜] [NormedRing R]
    [NormedAlgebra 𝕜 R] [HasSummableGeomSeries R] {a : R} (h : IsUnit a) :
    AnalyticAt 𝕜 (fun x ↦ (Units.unitOrOne x : R)) a :=
  analyticAt_id.congr (Units.val_unitOrOne_eventuallyEq h).symm
