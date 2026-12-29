module

public import CoreLean.WilsonLoop.Core.FieldAverageLinear
public import CoreLean.WilsonLoop.GaugeGroup.LieL2

/-!
# The `𝔤`-valued `ℓ²` forms and the `𝔤`-valued forms of the field averages

The `𝔤`-valued `1`-forms appear twice: as the functions `Fin 4 × Site n → LieSpace hG` read as
upstream's forms by `valForm hG` (`Core/FieldAverageLinear.lean`), and as the inner product space
`LieSpace.L2 hG (Fin 4 × Site n)` read by `LieSpace.valForm1L2 hG n` (`GaugeGroup/LieL2.lean`).
The two readings agree through `WithLp.ofLp`.

## Main statements

* `CoreLean.WilsonLoop.valForm1L2_apply_eq_valForm`: `valForm1L2 hG n f = valForm hG f.ofLp`.
* `CoreLean.WilsonLoop.valForm1L2_eq_valForm_comp`: the same identity of real linear maps.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup
open scoped LieSpace

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {n : ℕ}

/-- **The two readings of a `𝔤`-valued `1`-form agree**: `valForm1L2 hG n f = valForm hG f.ofLp`. -/
theorem valForm1L2_apply_eq_valForm (f : LieSpace.L2 hG (Fin 4 × Site n)) :
    LieSpace.valForm1L2 hG n f = valForm hG f.ofLp :=
  rfl

/-- **The two readings of the `𝔤`-valued `1`-forms agree**, as real linear maps:
`valForm1L2 hG n = valForm hG ∘ WithLp.ofLp`. -/
theorem valForm1L2_eq_valForm_comp :
    LieSpace.valForm1L2 hG n =
      valForm hG ∘ₗ (WithLp.linearEquiv 2 ℝ (Fin 4 × Site n → LieSpace hG)).toLinearMap :=
  rfl

end CoreLean.WilsonLoop
