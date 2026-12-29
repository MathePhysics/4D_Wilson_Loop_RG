module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Ring.Units
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Perturbations of the identity by operators of norm less than one are invertible

If `T` is a continuous linear endomorphism of a Banach space with `‖T‖ < 1`, then `id - T` is
invertible, with inverse the series of Neumann `∑ Tⁿ` (`Units.oneSub` in the complete normed ring
of continuous linear endomorphisms).

## Main statements

* `ContinuousLinearMap.isInvertible_id_sub_of_norm_lt_one`.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]

/-- If `‖T‖ < 1`, then `id - T` is invertible (the series of Neumann). -/
theorem isInvertible_id_sub_of_norm_lt_one {T : E →L[𝕜] E} (hT : ‖T‖ < 1) :
    (ContinuousLinearMap.id 𝕜 E - T).IsInvertible :=
  (Units.oneSub T hT).isUnit.isInvertible

end ContinuousLinearMap
