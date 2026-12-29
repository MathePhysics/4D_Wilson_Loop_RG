module

public import CoreLean.WilsonLoop.Core.StageChainStep
public import CoreLean.WilsonLoop.Proof.Haar

/-!
# The measures of the variables of the stages charge the open sets

The variables of the chain of the stages of the operation `𝐑` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `lem:stage-coordinates`; `Core/StageChainStep.lean`) are
gauge fields on bonds, with the Haar measure, and coordinates in `𝔤`, with the Lebesgue measure
(`CoreLean.WilsonLoop.FieldOrCoord`, `fieldOrCoordMeasure`).  With their topology, for which they
are Borel spaces (`Core/StageChainStep.lean`), their measures, and the products of these
(`Label.stageChainMeasure`), charge every nonempty open set.  So a set of variables of the stages
with nonempty interior has positive measure
(`MeasureTheory.Measure.measure_pos_of_nonempty_interior`).

## Main statements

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
