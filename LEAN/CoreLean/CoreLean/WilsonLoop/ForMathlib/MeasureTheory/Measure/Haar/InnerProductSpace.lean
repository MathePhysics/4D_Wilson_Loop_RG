module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar

/-!
# The Haar scalar factor of a linear isometry is `1`

A linear isometry `f : E ≃ₗᵢ[ℝ] F` of finite-dimensional real inner product spaces preserves their
volumes, so its Haar scalar factor relative to them (`ContinuousAddEquiv.addHaarScalarFactor`) is
`1`.

## Main statements

* `LinearIsometryEquiv.addHaarScalarFactor_eq_one`.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/Haar/InnerProductSpace.lean`.
-/

@[expose] public section

open MeasureTheory

/-- **A linear isometry has Haar scalar factor `1`** between the volumes of two inner product
spaces. -/
theorem LinearIsometryEquiv.addHaarScalarFactor_eq_one {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F]
    [BorelSpace F] (f : E ≃ₗᵢ[ℝ] F) :
    f.toContinuousLinearEquiv.toContinuousAddEquiv.addHaarScalarFactor = 1 :=
  MeasurePreserving.addHaarScalarFactor_eq_one f.measurePreserving
