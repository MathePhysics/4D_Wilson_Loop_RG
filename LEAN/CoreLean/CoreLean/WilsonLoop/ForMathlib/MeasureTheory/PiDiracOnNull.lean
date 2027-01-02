module

public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiDiracOn

/-!
# Sets which are not null for a product with Dirac masses

## Main statement

* `MeasureTheory.Measure.piDiracOn_univ_pi_ne_zero`: a product of sets which contain the points of
  the Dirac masses, and are not null in the other coordinates, is not null.

## Implementation notes

Mathlib candidate, with `MeasureTheory.Measure.piDiracOn`.

## References

* Core, `def:box-weight`(ii).
-/

public section

namespace MeasureTheory.Measure

/-- **A product of Dirac masses at `a` and of copies of `μ` charges a product of sets** which
contain `a` in the first factors and are not null sets in the others (Core, `def:box-weight`(ii):
the field on the slice `V = 1` on `G_r`).  The sets need not be measurable. -/
theorem piDiracOn_univ_pi_ne_zero {ι M : Type*} [Fintype ι]
    [MeasurableSpace M] {T : Set ι} {a : M} {μ : Measure M} [SigmaFinite μ] {s : ι → Set M}
    (hT : ∀ i ∈ T, a ∈ s i) (hs : ∀ i ∉ T, μ (s i) ≠ 0) :
    piDiracOn T a μ (Set.univ.pi s) ≠ 0 := by
  classical
  have (i : ι) : SigmaFinite (T.piecewise (fun _ ↦ dirac a) (fun _ ↦ μ) i) := by
    by_cases h : i ∈ T <;> simp only [h, Set.piecewise_eq_of_mem, Set.piecewise_eq_of_notMem,
      not_false_eq_true] <;> infer_instance
  rw [piDiracOn_eq_pi, pi_pi]
  refine Finset.prod_ne_zero_iff.2 fun i _ ↦ ?_
  by_cases h : i ∈ T
  · simp [Set.piecewise_eq_of_mem _ _ _ h, dirac_apply_of_mem (hT i h)]
  · simpa [Set.piecewise_eq_of_notMem _ _ _ h] using hs i h

end MeasureTheory.Measure
