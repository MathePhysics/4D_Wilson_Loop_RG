module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The logarithm chart of the gauge group is continuous near `1`

The chart `logChart : G → 𝔤` (`W ↦ (1/i) log W`, the projection to `𝔤` of Mathlib's
`Unitary.argSelfAdjoint`) is a left inverse of the exponential chart `X ↦ e^{iX}` on the ball
`‖X‖ < π`, and a right inverse near `1` (Core `lem:logarithm`).  This file proves that it is
continuous at every `W` with `‖W - 1‖ < 2` in the operator norm, from the continuity of
`Unitary.argSelfAdjoint` on that ball (`Unitary.continuousOn_argSelfAdjoint`).

## Main statements

* `CoreLean.GaugeGroup.LieSpace.continuousAt_logChart`: `logChart` is continuous at `W` for
  `‖W - 1‖ < 2`.
* `CoreLean.GaugeGroup.LieSpace.continuousAt_logChartAt`: the chart `V ↦ (1/i) log(V w⁻¹)` centred
  at `w : β → G` (`logChartAt`) is continuous at every `V` with `‖V(b) w(b)⁻¹ - 1‖ < 2`, in
  particular at `w` (`continuousAt_logChartAt_self`).

## References

* Core `lem:logarithm`.
-/

@[expose] public section

open Filter Metric
open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} (hG : G.LieInput)

/-- **The logarithm chart is continuous near `1`** (Core `lem:logarithm`): at every `W ∈ G` with
`‖W - 1‖ < 2` in the operator norm, `W ↦ (1/i) log W ∈ 𝔤` (`logChart`) is continuous: the argument
`Unitary.argSelfAdjoint` is continuous on that ball (`Unitary.continuousOn_argSelfAdjoint`), and
the projection to `𝔤` is linear. -/
theorem continuousAt_logChart {W : G.carrier} (hW : ‖((W : GLN) : Mat) - 1‖ < 2) :
    ContinuousAt (logChart hG) W := by
  -- `W ↦ W` as a unitary matrix
  have hu : Continuous fun V : G.carrier ↦
      (⟨((V : GLN) : Mat), G.unitary _ V.2⟩ : _root_.unitary Mat) :=
    (Units.continuous_val.comp continuous_subtype_val).subtype_mk _
  have harg : ContinuousAt (Unitary.argSelfAdjoint (A := Mat))
      ⟨((W : GLN) : Mat), G.unitary _ W.2⟩ :=
    Unitary.continuousOn_argSelfAdjoint.continuousAt (isOpen_ball.mem_nhds (by
      rw [mem_ball, Subtype.dist_eq, dist_eq_norm]
      exact hW))
  have hlin : Continuous fun A : Mat ↦
      (lieTrace hG).orthogonalProjectionOnto ((TraceSpace.equiv N).symm A) :=
    (lieTrace hG).orthogonalProjectionOnto.continuous.comp
      (TraceSpace.equiv N).symm.toLinearMap.continuous_of_finiteDimensional
  have h2 : ContinuousAt (fun V : G.carrier ↦
      Unitary.argSelfAdjoint (⟨((V : GLN) : Mat), G.unitary _ V.2⟩ : _root_.unitary Mat)) W :=
    harg.comp (f := fun V : G.carrier ↦
      (⟨((V : GLN) : Mat), G.unitary _ V.2⟩ : _root_.unitary Mat)) hu.continuousAt
  exact hlin.continuousAt.comp (continuous_subtype_val.continuousAt.comp h2)

/-- **The logarithm chart centred at `w` is continuous near `w`** (Core `lem:logarithm`): for
functions `w, V : β → G` with `‖V(b) w(b)⁻¹ - 1‖ < 2` at every `b`, `V ↦ (1/i) log(V w⁻¹)`
(`logChartAt`) is continuous at `V`, coordinatewise by `continuousAt_logChart`. -/
theorem continuousAt_logChartAt {β : Type*} {w V : β → G.carrier}
    (hV : ∀ b, ‖(((V b * (w b)⁻¹ : G.carrier) : GLN) : Mat) - 1‖ < 2) :
    ContinuousAt (logChartAt hG w) V :=
  continuousAt_pi.2 fun b ↦ (continuousAt_logChart hG (hV b)).comp
    (f := fun V : β → G.carrier ↦ V b * (w b)⁻¹)
    ((continuous_apply b).mul continuous_const).continuousAt

/-- **The logarithm chart centred at `w` is continuous at `w`** (`continuousAt_logChartAt`). -/
theorem continuousAt_logChartAt_self {β : Type*} (w : β → G.carrier) :
    ContinuousAt (logChartAt hG w) w :=
  continuousAt_logChartAt hG fun b ↦ by simp

end CoreLean.GaugeGroup.LieSpace
