module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiDiracOn
public import CoreLean.WilsonLoop.Lattice.Glue

/-!
# The slice of the fields equal to `1` on a set of bonds

For a finite set `B` of bonds and a set `T` of bonds, `GField.slice B T` is the set of the fields on
`B` which equal `1` on the bonds of `T`.  If `T` is a forest which spans a set `A` of sites and is
rooted outside `A`, this is a slice of the action of the gauge transformations of the points of `A`
(`Lattice/RootedForestSlice.lean`).  For the gauge tree `G_r` of a box `Λ_X` it is the set which
carries the measure `ν^r_X` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:box-weight`(ii), `lem:box-slice`).

The product of the Haar measures of the bonds off `T` and of the Dirac masses at `1` on `T` is
`Measure.piDiracOn {b : B | ↑b ∈ T} 1 (haar G)`.  Almost every field for it is in the slice
(`GField.ae_mem_slice`).

## Main definitions

* `CoreLean.WilsonLoop.GField.slice B T`: the fields on `B` which equal `1` on `T`.

## Main statements

* `CoreLean.WilsonLoop.GField.restrict_mem_slice_iff`: the restriction of a field `V` to `B ⊇ T` is
  in the slice iff `V` equals `1` on `T`.
* `CoreLean.WilsonLoop.GField.measurableSet_slice`, `CoreLean.WilsonLoop.GField.ae_mem_slice`: the
  slice is a Borel set, and carries the product of a measure off `T` and of Dirac masses on `T`.

## References

* Core, `def:box-weight`(ii), `lem:box-slice`, `def:box-background`(ii).
-/

@[expose] public section

open MeasureTheory

namespace CoreLean

namespace WilsonLoop

namespace GField

variable {m : ℕ} {B : Finset (Fin 4 × Site m)} {T : Set (Fin 4 × Site m)}

section One

variable {K : Type*} [One K]

variable (B T) in
/-- **The slice of the fields on `B` which equal `1` on the bonds of `T`** (Core,
`def:box-weight`(ii), `lem:box-slice`, for the bonds with an end in a box and its gauge tree). -/
def slice : Set (B → K) :=
  {b : B | ↑b ∈ T}.pi fun _ ↦ {1}

@[simp]
theorem mem_slice {v : B → K} : v ∈ slice B T ↔ ∀ b : B, ↑b ∈ T → v b = 1 :=
  Iff.rfl

variable [MeasurableSpace K] [MeasurableSingletonClass K]

/-- The slice is a Borel set. -/
theorem measurableSet_slice : MeasurableSet (slice B T : Set (B → K)) :=
  .pi (Set.to_countable _) fun _ _ ↦ measurableSet_singleton 1

/-- **Almost every field is in the slice**, for the product of a measure `μ` on the bonds off `T`
and of the Dirac masses at `1` on `T`. -/
theorem ae_mem_slice (μ : Measure K) [SigmaFinite μ] :
    ∀ᵐ v ∂Measure.piDiracOn {b : B | ↑b ∈ T} 1 μ, v ∈ slice B T :=
  Measure.ae_piDiracOn _ 1 μ

end One

/-- **The restriction of a field to `B` is in the slice iff the field equals `1` on `T`**, if `B`
contains `T`. -/
theorem restrict_mem_slice_iff {N : ℕ} {G : GaugeGroup N} (hT : T ⊆ B) {V : GField G m} :
    restrict B V ∈ slice B T ↔ ∀ b ∈ T, V b.1 b.2 = 1 :=
  ⟨fun h b hb ↦ h ⟨b, hT hb⟩ hb, fun h b hb ↦ h b hb⟩

end GField

end WilsonLoop

end CoreLean
