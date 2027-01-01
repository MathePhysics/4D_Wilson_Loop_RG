module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.NearIdentity
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The inverse of a continuous linear map and the maps which commute with it

## Main statements

* `ContinuousLinearMap.ringInverse_apply_comm`: `Ring.inverse T` commutes with every map, for
  instance a conjugation, which commutes with `T` and fixes `0`.
-/

@[expose] public section

/-- `Ring.inverse T` commutes with every map, linear or not, which commutes with `T` and
fixes `0`. For continuous linear maps, see `Commute.ringInverse_right` in ForMathlib. -/
theorem ContinuousLinearMap.ringInverse_apply_comm {R M : Type*} [Semiring R] [TopologicalSpace M]
    [AddCommMonoid M] [Module R M] {T : M →L[R] M} {f : M → M} (hf₀ : f 0 = 0)
    (hf : ∀ x, T (f x) = f (T x)) (x : M) :
    (Ring.inverse T : M →L[R] M) (f x) = f ((Ring.inverse T : M →L[R] M) x) := by
  by_cases hT : IsUnit T
  · conv_lhs => rw [← apply_ringInverse_apply hT x, ← hf]
    exact ringInverse_apply_apply hT _
  · simp [Ring.inverse_non_unit _ hT, hf₀]
