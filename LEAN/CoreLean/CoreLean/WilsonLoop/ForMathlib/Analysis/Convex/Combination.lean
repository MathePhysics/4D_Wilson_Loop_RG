module

public import Mathlib.Analysis.Convex.Combination

/-!
# Recovering a weighted sum from its center of mass

`Finset.sum_smul_centerMass` removes the normalization in `Finset.centerMass` for nonnegative
weights, including zero total weight. This is the averaging step of the Supplement,
`lem:two-run-calculus`(i), for a module over an ordered field.
-/

@[expose] public section

namespace Finset

/-- The total weight times the center of mass is the weighted sum. Nonnegativity ensures
that if the total weight vanishes then each weight on `s` vanishes. -/
theorem sum_smul_centerMass {ι 𝕜 E : Type*} [Field 𝕜] [PartialOrder 𝕜] [IsOrderedAddMonoid 𝕜]
    [AddCommGroup E] [Module 𝕜 E] (s : Finset ι) {w : ι → 𝕜} (z : ι → E)
    (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, w i) • s.centerMass w z = ∑ i ∈ s, w i • z i := by
  by_cases h : ∑ i ∈ s, w i = 0
  · rw [h, zero_smul]
    have hw' := (sum_eq_zero_iff_of_nonneg hw).mp h
    exact (sum_eq_zero fun i hi => by rw [hw' i hi, zero_smul]).symm
  · exact smul_inv_smul₀ h _

end Finset
