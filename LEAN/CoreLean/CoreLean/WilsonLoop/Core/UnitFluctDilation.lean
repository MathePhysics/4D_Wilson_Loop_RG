module

public import CoreLean.WilsonLoop.Core.UnitDataDilation
public import CoreLean.WilsonLoop.Core.UnitFluctIntegral

/-!
# The unit fluctuation integral under a change of units

In the proof of [WL] `lem:infinite-volume`, a step is read in the units of a later step.
The reference field, coupling, field function and background constant agree in the two
readings. The form data transform as in Core `def:unit-form`.

## Main definition

* `UnitFluctData.IsDilation` extends the change of units of `UnitFormData` to the data of
  the fluctuation integral.

## Main statement

* `UnitFluctData.IsDilation.integral_eq` gives equality of the integrals for every cut-off.

## Implementation notes

The two readings here have the same lattice sizes. For propositionally equal sizes,
`UnitFluctData.cast` identifies the lattices first.

## References

* Core `def:unit-form`, `eq:step-torus-identity`.
* [WL] proof of `lem:infinite-volume`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace UnitFluctData

variable {G : GaugeGroup N} {L m : ℕ}

/-- **Two readings of the fluctuation data** (Core, `def:unit-form`, `eq:step-torus-identity`;
[WL], the proof of `lem:infinite-volume`). Only the data of the form change with the units. -/
structure IsDilation (D D' : UnitFluctData G L m) : Prop where
  /-- The form data are related by the change of units. -/
  form : D.d.IsDilation D'.d
  /-- The same reference field on the unit lattice. -/
  V_eq : D'.V = D.V
  /-- The same dimensionless coupling. -/
  g_eq : D'.g = D.g
  /-- The same function of the moved field. -/
  K_eq : D'.K = D.K
  /-- The same background constant. -/
  c_eq : D'.c = D.c

/-- **The fluctuation integral is invariant under a dilation of the data** (Core,
`eq:step-torus-identity`; [WL], the proof of `lem:infinite-volume`). The radius, the sets of
the coordinates and the form on the unit lattice are unchanged. -/
theorem IsDilation.integral_eq [NeZero N] [CompactSpace G.carrier] (hG : G.LieInput)
    [NeZero (L * m)] {D D' : UnitFluctData G L m} (h : D.IsDilation D') (χ : ℝ → ℝ) :
    D'.integral hG χ = D.integral hG χ := by
  rw [integral, integral, funext (D'.exponent_apply hG), funext (D.exponent_apply hG),
    h.form.unitRealForm_eq hG, h.form.r_eq, h.form.sets_eq, h.V_eq, h.g_eq, h.K_eq, h.c_eq]

end UnitFluctData

end CoreLean.WilsonLoop
