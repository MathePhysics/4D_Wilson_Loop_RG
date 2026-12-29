module

public import CoreLean.WilsonLoop.Core.ComponentIntegral
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ChangeOfVariables

/-!
# The integral over the old fields of a component as a change of variables

`DensityTerm.ComponentForm.ComponentIntegral.IsChangeOfVariables S` says that the integral `𝐓'_n(X)`
over the old fields of a component (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`lem:stage-coordinates`(iii), `eq:stage-jacobian`) carries the measure `J(W, β) dW dν(β)` to the
measure of the old fields near `X` restricted to `S`.  This is the general notion
`MeasureTheory.Measure.IsChangeOfVariables` for the map `oldFields` and the density `J`, together
with the measurability of `S`; this file states the bridge, so that the changes of variables of the
stages compose into the integral of a component with the API of the general notion.

## Main statements

* `DensityTerm.ComponentForm.ComponentIntegral.IsChangeOfVariables.isChangeOfVariables`,
  `DensityTerm.ComponentForm.ComponentIntegral.isChangeOfVariables_iff`: the bridge.

## Implementation notes

The field `map_oldFields` of `ComponentIntegral.IsChangeOfVariables` is the identity of measures of
the general notion written out; once `Core/ComponentIntegral.lean` is next edited, the field is to
be replaced by the general notion and this file merged into it.

## References

* Core, `lem:stage-coordinates`(iii), `eq:stage-jacobian`, `thm:r-operation`(v).
-/

@[expose] public section

open MeasureTheory

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm.ComponentIntegral

variable {t : DensityTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  {X : t.label.largeComponents} {K : f.ComponentIntegral P X} {S : Set (f.NearFields P X)}

/-- **The integral of a component as a change of variables**: `(W, β) ↦ (W, φ_X(W, β))` carries
`J(W, β) dW dν(β)` to the measure of the old fields near `X` restricted to `S`. -/
theorem IsChangeOfVariables.isChangeOfVariables (h : K.IsChangeOfVariables S) :
    Measure.IsChangeOfVariables K.oldFields ((Measure.pi fun _ ↦ haar G).prod K.ν)
      (fun p ↦ K.dens p) (((Measure.pi fun _ ↦ haar G).prod (f.τ X)).restrict S) :=
  ⟨K.measurable_oldFields.aemeasurable, h.map_oldFields⟩

/-- **The integral of a component is a change of variables on a measurable set `S`** iff
`(W, β) ↦ (W, φ_X(W, β))` carries `J(W, β) dW dν(β)` to the measure of the old fields near `X`
restricted to `S`. -/
theorem isChangeOfVariables_iff (hS : MeasurableSet S) :
    K.IsChangeOfVariables S ↔ Measure.IsChangeOfVariables K.oldFields
      ((Measure.pi fun _ ↦ haar G).prod K.ν) (fun p ↦ K.dens p)
      (((Measure.pi fun _ ↦ haar G).prod (f.τ X)).restrict S) :=
  ⟨IsChangeOfVariables.isChangeOfVariables, fun h ↦ ⟨hS, h.map_withDensity⟩⟩

end DensityTerm.ComponentForm.ComponentIntegral

end WilsonLoop

end CoreLean
