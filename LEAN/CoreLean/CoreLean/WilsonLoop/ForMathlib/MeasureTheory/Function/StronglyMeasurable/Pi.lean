module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# Strong measurability of functions into finite products

A function into a finite product of topological spaces is (almost everywhere) strongly measurable
if and only if its coordinates are.  The approximating simple functions of `f` are the products of
those of its coordinates.  This is the analogue for strong measurability of `measurable_pi_iff`
and `AEMeasurable.of_eval`, with no measurable structure on the factors, and of
`MeasureTheory.memLp_pi_iff`, whose layout (an `iff` and the aliases `eval`, `of_eval`) it
follows.

## Main statements

* `MeasureTheory.stronglyMeasurable_pi_iff`, with `MeasureTheory.StronglyMeasurable.eval` and
  `MeasureTheory.StronglyMeasurable.of_eval`.
* `MeasureTheory.aestronglyMeasurable_pi_iff`, with `MeasureTheory.AEStronglyMeasurable.eval` and
  `MeasureTheory.AEStronglyMeasurable.of_eval`.
-/

@[expose] public section

namespace MeasureTheory

variable {α ι : Type*} [Finite ι] {β : ι → Type*} [∀ i, TopologicalSpace (β i)]
  {f : α → ∀ i, β i}

/-- **A function into a finite product is strongly measurable if and only if its coordinates
are**: the approximating simple functions of `f` are the products of those of its coordinates. -/
theorem stronglyMeasurable_pi_iff [MeasurableSpace α] :
    StronglyMeasurable f ↔ ∀ i, StronglyMeasurable fun x ↦ f x i := by
  refine ⟨fun hf i ↦ (continuous_apply i).comp_stronglyMeasurable hf, fun h ↦ ?_⟩
  refine ⟨fun n ↦ ⟨fun x i ↦ (h i).approx n x, fun y ↦ ?_, ?_⟩,
    fun x ↦ tendsto_pi_nhds.2 fun i ↦ (h i).tendsto_approx x⟩
  · have : (fun x i ↦ (h i).approx n x) ⁻¹' {y} = ⋂ i, (h i).approx n ⁻¹' {y i} := by
      ext x; simp [funext_iff]
    rw [this]
    exact MeasurableSet.iInter fun i ↦ SimpleFunc.measurableSet_fiber _ _
  · exact (Set.Finite.pi (t := fun i ↦ Set.range ((h i).approx n))
      fun i ↦ ((h i).approx n).finite_range).subset (by rintro _ ⟨x, rfl⟩ i -; exact ⟨x, rfl⟩)

alias ⟨StronglyMeasurable.eval, StronglyMeasurable.of_eval⟩ := stronglyMeasurable_pi_iff

/-- **A function into a finite product is almost everywhere strongly measurable if and only if
its coordinates are**. -/
theorem aestronglyMeasurable_pi_iff {_ : MeasurableSpace α} {μ : Measure α} :
    AEStronglyMeasurable f μ ↔ ∀ i, AEStronglyMeasurable (fun x ↦ f x i) μ := by
  refine ⟨fun hf i ↦ (continuous_apply i).comp_aestronglyMeasurable hf, fun h ↦ ?_⟩
  exact ⟨fun x i ↦ (h i).mk _ x, StronglyMeasurable.of_eval fun i ↦ (h i).stronglyMeasurable_mk,
    (ae_all_iff.2 fun i ↦ (h i).ae_eq_mk).mono fun _ hx ↦ funext hx⟩

alias ⟨AEStronglyMeasurable.eval, AEStronglyMeasurable.of_eval⟩ := aestronglyMeasurable_pi_iff

end MeasureTheory
