module

public import CoreLean.WilsonLoop.Core.AssignedTerm
public import CoreLean.WilsonLoop.Core.OperationSeedMeasurable

/-!
# Measurability of the assigned terms

Core, `cor:assigned-terms`(ii), `prop:r-local-terms`(ii), `lem:operation-seeds`.
The coefficients are fixed by the geometry. The real arguments and the polydisc
parameters may vary with the component fields.
-/

@[expose] public section

open Finset MeasureTheory
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.BoundaryFamily

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}
  {P : Type} [MeasurableSpace P] {hn : n ≤ C.k}
  {B : BoundaryFamily N (C.pi n hn) n P} {ι : Type*} {I : Finset ι}
  {Y : Finset (C.pi n hn).Idx}

/-- Both Borel assertions pass to the assigned function. No measurability off the
common domain or for a summand without a share is required. -/
theorem isSeedBorel_assignedFamily (w : ι → Finset (C.pi n hn).Idx → ℝ)
    {v : ι → B.AssignedValue}
    (hv : ∀ i ∈ I, w i Y ≠ 0 →
      ({ B with toFun := v i } : BoundaryFamily N (C.pi n hn) n P).IsSeedBorel G Y) :
    (B.assignedFamily I w v).IsSeedBorel G Y where
  real F p q hF hp hq hm hr := by
    refine Finset.measurable_sum I fun i hi ↦ ?_
    by_cases hw : w i Y = 0
    · simp only [hw, Complex.ofReal_zero, zero_mul]
      exact measurable_const
    exact ((hv i hi hw).real F p q hF hp hq hm hr).const_mul _
  family F p φ z hF hp hz hφ hm hd := by
    refine Finset.measurable_sum I fun i hi ↦ ?_
    by_cases hw : w i Y = 0
    · simp only [hw, Complex.ofReal_zero, zero_mul]
      exact measurable_const
    exact ((hv i hi hw).family F p φ z hF hp hz hφ hm hd).const_mul _

end CoreLean.WilsonLoop.BoundaryFamily

end
