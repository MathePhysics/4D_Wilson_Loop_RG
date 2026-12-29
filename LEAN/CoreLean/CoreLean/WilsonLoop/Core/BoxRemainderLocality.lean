module

public import CoreLean.WilsonLoop.Core.BoxDenominatorDefs
public import CoreLean.WilsonLoop.Core.BoxFieldLocality
public import CoreLean.WilsonLoop.Core.FieldAverageLocality

/-!
# The function `I^r_X` of the box reads the field in `X` only

In Core `prop:box-denominator` the function `I` of the outer field `V^out_n` is continued to the
averages of the order `n` of a complex configuration on the bonds of `X`.  For this `I`, at the
averages of a gauge field `U`, has to be a function of `U` on the bonds of `X`.  The bonds of
`T^{(n)}` at the boundary of `X` and the rows of the minimiser outside of the box do not spoil this:

* the average `M^n(U)` at a bond of `T^{(n)}` with both ends in the union `X` of cells reads `U` on
  the bonds in `X` only (`lem:average`(ii), `fieldAverage_apply_congr`);
* the minimiser `U_{n,X}`, the background `V^r_Λ` and the normalisation `𝒩^r_X` read the field of
  `T^{(n)}` on the bonds in `X` only (`CubeTestParams.isFreeLocal`,
  `CubeTestParams.IsFreeLocal.eqOnBondsIn_boxBackground`, `Label.boxNormaliser_congr`).

## Main statements

* `CoreLean.WilsonLoop.Label.boxWeightAction_congr`: the action `A(ζ_X, U_{n,X}(V))` reads the field
  on the bonds in `X` only.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxRemainder_congr`: `I^r_X` reads the field of `T^{(n)}` on
  the bonds in `X` only.
* `CoreLean.WilsonLoop.EqOnBondsIn.fieldAverage`: the averages on the bonds in a union of cells of
  two fields which agree on the bonds of it are equal.
* `CoreLean.WilsonLoop.Label.IsSmallOld.boxRemainder_fieldAverage_congr`: `I^r_X` at the averages of
  `U` reads `U` on the bonds of `X` only.

## Implementation notes

`boxRemainder_glue` (`Core/BoxDenominatorDefs.lean`) is the independence of the bonds with an end in
the box, where `V^r_Λ` exists.  The locality here holds without this condition.

## References

* Core, `prop:box-denominator`, `sec:free-data`, `def:box-background`, `lem:average`(ii).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The averages in a union of cells read the field there only** (Core, `lem:average`(ii)): two
fields which agree on the bonds in a union `W` of cells of `T^{(n)}` have the same averages of the
order `n` at the bonds of `T^{(n)}` in `W`. -/
theorem EqOnBondsIn.fieldAverage {S : Scales} {r : ℝ} {hr : G.IsLogRadius r}
    {W : Finset (Site S.size)} {n : ℕ} {hn : n ≤ S.k} (hW : (S.cells n hn).IsUnion W)
    {U U' : GField G S.size} (hU : EqOnBondsIn W U U') :
    EqOnBondsIn (n := S.cellNum n) ((S.cells n hn).pointsIn W)
      (WilsonLoop.fieldAverage S hr n hn U) (WilsonLoop.fieldAverage S hr n hn U') := fun b hb ↦ by
  obtain ⟨h₁, h₂⟩ := mem_bondsIn.1 hb
  exact fieldAverage_apply_congr S hr hn hW (fun μ x hx hx' ↦ hU (μ, x) (mem_bondsIn.2 ⟨hx, hx'⟩))
    le_rfl b.1 b.2 (CubeGrid.mem_pointsIn.1 h₁) (CubeGrid.mem_pointsIn.1 h₂)

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ}

/-- **The action `A(ζ_X, U_{n,X}(V))` reads the field on the bonds in `X` only.** -/
theorem boxWeightAction_congr {Q : OperationParams} (hX : ℓ.IsSmallOld Q X)
    {V V' : GField G (C.cellNum n)}
    (h : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites X)) V V') :
    ℓ.boxWeightAction X 𝔫 V = ℓ.boxWeightAction X 𝔫 V' := by
  rw [boxWeightAction, boxWeightAction, (hX.isFreeLocal 𝔫.cubeTest 𝔫.𝔱).freeMinimiser_congr h]

namespace IsSmallOld

variable (hX : ℓ.IsSmallOld P.toOperationParams X) (hG : G.LieInput)
include hX

/-- **`I^r_X` reads the field of `T^{(n)}` on the bonds in `X` only** (Core,
`prop:box-denominator`). -/
theorem boxRemainder_congr {V V' : GField G (C.cellNum n)}
    (h : EqOnBondsIn (n := C.cellNum n)
      ((C.cells n ℓ.ord_le).pointsIn ((C.pi n ℓ.ord_le).unionSites X)) V V') :
    ℓ.boxRemainder P X 𝔫 R s hG V = ℓ.boxRemainder P X 𝔫 R s hG V' := by
  have hout : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), V b.1 b.2 = V' b.1 b.2 := fun b hb ↦
    Scales.apply_eq_of_eqOnBondsIn h (Scales.mem_outerBonds.1 hb).1
  have hbg := (hX.isFreeLocal 𝔫.cubeTest 𝔫.𝔱).eqOnBondsIn_boxBackground (s := s)
    (h := LatticeSymm.ofSignedPerm R) hX.treatedBoxBonds_subset_bondsWithin h
  rw [boxRemainder, boxRemainder, boxNormaliser_congr hX hout, boxBackgroundAt_def,
    boxBackgroundAt_def, boxWeightAction_congr hX hbg]

/-- **`I^r_X` at the averages of the order `n` of a gauge field `U` reads `U` on the bonds of `X`
only** (Core, `prop:box-denominator`, the last clause, where `V^out_n` is given by a configuration
on the bonds of `X`): `X` is a union of cells of `T^{(n)}`, so that its averages do. -/
theorem boxRemainder_fieldAverage_congr {r : ℝ} {hr : G.IsLogRadius r} {U U' : GField G C.size}
    (hU : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites X) U U') :
    ℓ.boxRemainder P X 𝔫 R s hG (fieldAverage C.toScales hr n ℓ.ord_le U) =
      ℓ.boxRemainder P X 𝔫 R s hG (fieldAverage C.toScales hr n ℓ.ord_le U') :=
  hX.boxRemainder_congr hG (hU.fieldAverage (hX.isUnion_r.of_dvd (C.cells_side_dvd_r _)))

end IsSmallOld

end Label

end CoreLean.WilsonLoop
