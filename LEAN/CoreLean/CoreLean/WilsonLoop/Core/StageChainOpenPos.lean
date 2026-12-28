module

public import CoreLean.WilsonLoop.Core.StageChainStep
public import CoreLean.WilsonLoop.Proof.Haar

/-!
# The measures of the variables of the stages charge the open sets

The variables of the chain of the stages of the operation `𝐑` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`; `Core/StageChainStep.lean`) are
gauge fields on bonds, with the Haar measure, and coordinates in `𝔤`, with the Lebesgue measure
(`CoreLean.WilsonLoop.FieldOrCoord`, `fieldOrCoordMeasure`).  This file gives them their topology,
for which they are Borel spaces, and shows that their measures, and the products of these
(`Label.stageChainMeasure`), charge every nonempty open set.  So a set of variables of the stages
with nonempty interior has positive measure
(`MeasureTheory.Measure.measure_pos_of_nonempty_interior`).

## Main statements

* `CoreLean.WilsonLoop.FieldOrCoord.instTopologicalSpace`, `FieldOrCoord.instBorelSpace`: the
  topology of the values of the variables, that of `G` or of `𝔤`.
* `CoreLean.WilsonLoop.isOpenPosMeasure_fieldOrCoordMeasure`: the Haar and the Lebesgue measures
  charge the nonempty open sets.
* `CoreLean.WilsonLoop.Label.isOpenPosMeasure_stageChainMeasure`: so does the product measure of
  the variables of a level of the chain; the product measures of other finite families of
  variables (`Label.stageOtherMeasure`) by `MeasureTheory.Measure.pi.isOpenPosMeasure`.

## References

* Core, `lem:stage-coordinates`(iii), `thm:r-operation`(v).
-/

@[expose] public section

open MeasureTheory

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} (G : GaugeGroup N) (hG : G.LieInput) (ι : Type*)

/-- **The topology of the values of a variable of the chain of the stages**: that of the gauge
group for a gauge field, that of `𝔤` for a coordinate. -/
instance FieldOrCoord.instTopologicalSpace : ∀ i, TopologicalSpace (FieldOrCoord G hG ι i)
  | .inl _ => inferInstanceAs (TopologicalSpace G.carrier)
  | .inr _ => inferInstanceAs (TopologicalSpace (GaugeGroup.LieSpace hG))

/-- The σ-algebra of the values of a variable of the chain is the Borel σ-algebra. -/
instance FieldOrCoord.instBorelSpace : ∀ i, BorelSpace (FieldOrCoord G hG ι i)
  | .inl _ => inferInstanceAs (BorelSpace G.carrier)
  | .inr _ => inferInstanceAs (BorelSpace (GaugeGroup.LieSpace hG))

variable [CompactSpace G.carrier]

/-- **The measures of the variables of the chain charge the nonempty open sets**: the Haar measure
of the gauge group and the Lebesgue measure of `𝔤`. -/
instance isOpenPosMeasure_fieldOrCoordMeasure :
    ∀ i, (fieldOrCoordMeasure G hG ι i).IsOpenPosMeasure
  | .inl _ => inferInstanceAs (haar G).IsOpenPosMeasure
  | .inr _ => inferInstanceAs (volume : Measure (GaugeGroup.LieSpace hG)).IsOpenPosMeasure

namespace Label

variable {G hG} {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : OperationParams)
  (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **The measure of the variables of a level of the chain of the stages charges the nonempty open
sets** (`MeasureTheory.Measure.pi.isOpenPosMeasure`). -/
instance isOpenPosMeasure_stageChainMeasure (s : ℕ) :
    (ℓ.stageChainMeasure P X hG s).IsOpenPosMeasure := by
  unfold stageChainMeasure
  infer_instance

end Label

end WilsonLoop

end CoreLean
