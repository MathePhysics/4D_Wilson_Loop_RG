module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sums in `ℝ≥0∞` grouped by fibres

`Σ_{x ∈ s} φ (g x) ≤ Σ'_t N t φ t` in `ℝ≥0∞` if at most `N t` points of `s` have the index
`g x = t` (`Finset.sum_comp_le_tsum`): `Finset.sum_comp` groups the sum by the values of `g`.
Counts by shells (`g x` the shell of `x`) take this form.

`ENNReal.tsum_subtype_tsum_fiber_mul` regroups a weighted series when both the restriction
and the weight depend only on the image of the index, as in [WL] `prop:large-field-weight`.

Mathlib candidates, for `Mathlib/Topology/Algebra/InfiniteSum/ENNReal.lean`.
-/

@[expose] public section

open Finset

open scoped ENNReal

/-- **A finite sum of a function of an index, by the fibres of the index**: if at most `N t`
points of `s` have the index `g x = t`, then `Σ_{x ∈ s} φ (g x) ≤ Σ'_t N t φ t`. -/
theorem Finset.sum_comp_le_tsum {α β : Type*} [DecidableEq β] (s : Finset α) (g : α → β)
    (φ N : β → ℝ≥0∞) (h : ∀ t, (#{x ∈ s | g x = t} : ℝ≥0∞) ≤ N t) :
    ∑ x ∈ s, φ (g x) ≤ ∑' t, N t * φ t := by
  rw [Finset.sum_comp]
  refine le_trans (sum_le_sum fun t _ ↦ ?_) (_root_.sum_le_tsum (s.image g))
  rw [nsmul_eq_mul]
  exact mul_le_mul_left (h t) _

/-- **A sum over the fibres of a map**: the sums of `m` over the fibres of `f` at the points with a
property `p`, weighted by a function `w` of the point, add up to the sum over the `i` for which
`f i` has `p`. -/
theorem ENNReal.tsum_subtype_tsum_fiber_mul {ι κ : Type*} (f : ι → κ) (m : ι → ℝ≥0∞)
    (p : κ → Prop) (w : κ → ℝ≥0∞) :
    ∑' k : {k // p k}, (∑' i : {i // f i = k.1}, m i.1) * w k.1 =
      ∑' i : {i // p (f i)}, m i.1 * w (f i.1) := by
  calc ∑' k : {k // p k}, (∑' i : {i // f i = k.1}, m i.1) * w k.1
      = ∑' x : (Σ k : {k // p k}, {i // f i = k.1}), m x.2.1 * w (f x.2.1) := by
        rw [tsum_sigma']
        refine tsum_congr fun k ↦ ?_
        rw [← ENNReal.tsum_mul_right]
        exact tsum_congr fun i ↦ by rw [i.2]
    _ = _ := (Equiv.sigmaSubtypeFiberEquivSubtype f (p := fun i ↦ p (f i))
          fun _ ↦ Iff.rfl).tsum_eq fun i ↦ m i.1 * w (f i.1)
