module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Topology.NatEmbedding

/-!
# `L²` of an infinite space is infinite-dimensional

For a finite measure which charges every nonempty open set of an infinite Hausdorff space,
`L²(μ)` is infinite-dimensional: the space contains a sequence of pairwise disjoint nonempty open
sets (`exists_seq_infinite_isOpen_pairwise_disjoint`), and their indicators are pairwise
orthogonal and nonzero, hence linearly independent.  For instance `L²` of the Haar measure of an
infinite compact group, or of a product of such measures.

## Main statements

* `MeasureTheory.L2.not_finiteDimensional`: `L²(μ)` is not finite-dimensional.

A Mathlib candidate, for `Mathlib/MeasureTheory/Function/L2Space.lean`.
-/

@[expose] public section

open scoped ENNReal InnerProductSpace

namespace MeasureTheory.L2

variable {α : Type*} [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α]
  {𝕜 : Type*} [RCLike 𝕜]

/-- **`L²(μ)` of an infinite Hausdorff space is infinite-dimensional** when the finite measure `μ`
charges every nonempty open set. -/
theorem not_finiteDimensional [T2Space α] [Infinite α] (μ : Measure α) [μ.IsOpenPosMeasure]
    [IsFiniteMeasure μ] : ¬ FiniteDimensional 𝕜 (Lp 𝕜 2 μ) := by
  intro _
  obtain ⟨U, hUinf, hUo, hUd⟩ := exists_seq_infinite_isOpen_pairwise_disjoint α
  refine Module.Finite.not_linearIndependent_of_infinite (R := 𝕜)
    (fun n ↦ indicatorConstLp 2 (hUo n).measurableSet (measure_ne_top μ (U n)) (1 : 𝕜))
    (linearIndependent_of_ne_zero_of_inner_eq_zero (fun n h ↦ ?_) fun i j hij ↦ ?_)
  · have hpos := (hUo n).measure_ne_zero μ (hUinf n).nonempty
    have := norm_indicatorConstLp' (p := 2) (by norm_num) hpos (hs := (hUo n).measurableSet)
      (hμs := measure_ne_top μ (U n)) (c := (1 : 𝕜))
    rw [h, norm_zero] at this
    exact hpos (by simpa [Measure.real, ENNReal.toReal_eq_zero_iff] using this.symm)
  · simp [inner_indicatorConstLp_one_indicatorConstLp_one, (hUd hij).inter_eq]

end MeasureTheory.L2
