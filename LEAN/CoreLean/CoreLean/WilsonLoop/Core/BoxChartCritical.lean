module

public import CoreLean.WilsonLoop.Core.BoxNormaliserChart
public import CoreLean.WilsonLoop.Core.ExpFieldCritical

/-!
# The chart of the box at its critical background

The chart of Core `prop:box-denominator` ("The variable") moves the background `V^r_Λ` of the box
by `e^{iB}` on the free bonds `Λ_X ∖ G_r`.  The background is a critical point of the least action
`V ↦ A_X(U_{n,X}(V))` for the variations on the bonds with an end in `Λ_X`
(`prop:box-background`(iii), `def:box-background`(iii)), so this action has no linear term in `B`.

## Main statements

* `CoreLean.WilsonLoop.Label.boxChartField_eq_expField`: the field of the chart is `e^{iB} V^r_Λ`
  with `B` continued by zero.
* `CoreLean.WilsonLoop.Label.isCriticalOn_boxBackgroundAt`: the background is a critical point.
* `CoreLean.WilsonLoop.Label.hasDerivAt_freeAction_boxChartField`: the least action has the
  derivative zero at `V^r_Λ` along every line of the chart.

## Implementation notes

The action here is that of the minimiser on all of `X`.  The weight of the box has the action
`A(ζ_X, ·)` with the cut-off `ζ_X` (`Label.boxWeightAction`); its linear term is that of the
difference `A(1 - ζ_X, ·)`, which the Core bounds by the decay of the minimiser away from the box.

## References

* Core, `prop:box-denominator` ("The variable", "The exponent"), `prop:box-background`(iii),
  `def:box-background`, `prop:free-data`(i).
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.Label

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ} {C : CubeSystem}
  {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ} {V : GField G (C.cellNum n)}
  {hG : G.LieInput}

/-- **The field of the chart is `e^{iB} V^r_Λ`** (Core, `prop:box-denominator`, "The variable"),
for `B` on the free bonds continued by zero: on the gauge tree the background is `1`, and off the
bonds with an end in the box it is the outer field (`def:box-background`). -/
theorem boxChartField_eq_expField
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    (B : ↥(ℓ.boxFreeBonds P X R) → GaugeGroup.LieSpace hG) :
    ℓ.boxChartField P X 𝔫 R s hG V B =
      expField hG (ℓ.boxBackgroundAt P X 𝔫 R s V) (Function.extend Subtype.val B 0) := by
  funext μ x
  rw [expField_apply]
  by_cases hb : (μ, x) ∈ ℓ.boxFreeBonds P X R
  · rw [Function.extend_val_apply hb]
    exact boxFreeField_apply _ ⟨(μ, x), hb⟩
  · rw [Function.extend_val_apply' hb, Pi.zero_apply, GaugeGroup.LieSpace.expChart_zero, one_mul,
      ← boxChartField_zero (hG := hG) hV]
    by_cases hT : (μ, x) ∈ ℓ.treatedBoxBonds P X
    · simp only [boxChartField, boxFreeField, GField.glue_of_mem hT,
        Function.extend_val_apply' hb]
    · simp only [boxChartField, boxFreeField, GField.glue_of_notMem hT]

omit [CompactSpace G.carrier] in
/-- A form on the free bonds, continued by zero, vanishes at the bonds with no end in `Λ_X`. -/
theorem extend_boxFreeBonds_eq_zero {E : Type*} [Zero E] (B : ↥(ℓ.boxFreeBonds P X R) → E)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∉ ℓ.treatedBoxBonds P X) :
    Function.extend Subtype.val B 0 b = 0 :=
  Function.extend_val_apply' fun h ↦ hb (mem_boxFreeBonds.1 h).1

/-- **The background `V^r_Λ` is a critical point of the least action** `V ↦ A_X(U_{n,X}(V))` for
the variations on the bonds with an end in `Λ_X` (Core, `prop:box-background`(iii),
`def:box-background`(iii)). -/
theorem isCriticalOn_boxBackgroundAt
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V) :
    GField.IsCriticalOn (ℓ.treatedBoxBonds P X)
      (𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
      (ℓ.boxBackgroundAt P X 𝔫 R s V) :=
  (CubeTestParams.boxBackground_spec hV).1.2

/-- **The least action is stationary at `V^r_Λ` along the lines of the chart** (Core,
`prop:box-denominator`, "The exponent", from `prop:box-background`(iii)): the function
`t ↦ A_X(U_{n,X}(e^{itB} V^r_Λ))` has the derivative `0` at `t = 0`. -/
theorem hasDerivAt_freeAction_boxChartField
    (hV : 𝔫.cubeTest.HasBoxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) s (LatticeSymm.ofSignedPerm R) V)
    (B : ↥(ℓ.boxFreeBonds P X R) → GaugeGroup.LieSpace hG) :
    HasDerivAt (fun t : ℝ ↦ 𝔫.cubeTest.freeAction 𝔫.𝔱 n ℓ.ord_le
      ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxChartField P X 𝔫 R s hG V (t • B))) 0 0 := by
  have h := (GField.isCriticalOn_iff_expField hG).1 (isCriticalOn_boxBackgroundAt hV) _
    fun _ hb ↦ extend_boxFreeBonds_eq_zero B hb
  have he (t : ℝ) : ℓ.boxChartField P X 𝔫 R s hG V (t • B) =
      expField hG (ℓ.boxBackgroundAt P X 𝔫 R s V) (t • Function.extend Subtype.val B 0) := by
    rw [boxChartField_eq_expField hV]
    exact congrArg _ ((Function.ExtendByZero.linearMap ℝ _ Subtype.val).map_smul t B)
  simpa only [he] using h

end CoreLean.WilsonLoop.Label
