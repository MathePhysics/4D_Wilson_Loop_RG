module

import CoreLean.WilsonLoop.Core.MovedAverageRoutes
import CoreLean.WilsonLoop.Core.MovedImage
import CoreLean.WilsonLoop.Core.MovedImagePair
import CoreLean.WilsonLoop.Core.TensorPatchGauge
import CoreLean.WilsonLoop.Core.TransportCorrectionDifference

/-!
# The moved image of a form — Supplement `lem:moved-image`, `lem:moved-readings`

Inputs of the pair estimates of [WL] `thm:lf-comparison`, through Supplement
`prop:theorem-two-pullback`, and of the inductive step (have-attachments), cited by
`twoRunInputs_change_of_base`. The gauge of "The patches and their gauge", in which the field is
small on a cell and its neighbours, is among them, and so is the current comparison of
`lem:moved-image` for one field and for the two endpoints of `eq:moved-forms`, with the move `𝐀ᴾ`.
-/

public section

namespace CoreLean.WilsonLoop

/-- Supplement `lem:moved-image`, "The local products": the transport corrections
`(D^*_W - D^*_U)F(W)` of the two runs, for the local image of the differences of the current and of
the second variation under the lift; the comparison for one field and for the two endpoints of
`eq:moved-forms`. Supplement `lem:moved-readings`: the comparison of the two readings of a term at
a real point.

Cited by `twoRunInputs_change_of_base`. -/
theorem twoRunInputs_moved_image : True := by
  -- The transposed lift of the correction of run B against the correction of run A, near the
  -- trivial field: a flat divergence of a small tensor and a small form.
  have _ := @exists_tensor_sub_transportCorrection
  -- "The patches and their gauge": the gauge in which the field is small near a cell.
  have _ := @exists_gauge_tensorPatch
  -- The first step of `lem:moved-readings`, the gauge transformation `σ` with
  -- `V₂ = (e^{ia₀𝐀ᶜ}V₁)^σ`, and the bound of `𝐀ᶜ - 𝐀ᴾ` in the step on the size of `𝔱_σ`.
  have _ := @MultiscaleAverages.exists_gauge_firstMovedField_of_expMul
  -- The current comparison for one field and for the two endpoints of `eq:moved-forms`.
  have _ := @Lattices.SeqDom.IsLocalShift.exists_pullForms_second_sub_current
  have _ := @Lattices.SeqDom.IsLocalShift.exists_pullForms_second_movedPair_sub
  -- The image of the moved pair as the moved pair by `𝐀ᴾ`, with `f_{𝔰_δ}` added.
  have _ := @Lattices.SeqDom.IsLocalShift.exists_pullForms_second_eq_movedSecond
  trivial

end CoreLean.WilsonLoop
