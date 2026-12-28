module

public import CoreLean.SequenceOperators
public import CoreLean.WilsonLoop.Core.CovariantLinearMaps

/-!
# The components of the covariant derivative on a sequence

## Main statement

* `proj_comp_D0L` identifies the components of upstream's `SequenceOperators.D0L` with
  `DfwLinearMap`. Upstream bundles `D0L` and `Ds1L` under `[NeZero n]`. See also
  `SFBounds.DfwL` in `SFProjection` and `WalkLocal.DfwM` in `WalkUnitsS`.

## References

Core, `def:differences`(i), `eq:forward-difference`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {N n : ℕ} (a : ℂ) (U : Config N n)

/-- The component of upstream's covariant derivative on zero-forms is the forward difference
(Core, `def:differences`(i), `eq:forward-difference`). -/
theorem proj_comp_D0L [NeZero n] (μ : Fin 4) :
    LinearMap.proj μ ∘ₗ SequenceOperators.D0L a U = DfwLinearMap a U μ := rfl

end CoreLean.WilsonLoop
