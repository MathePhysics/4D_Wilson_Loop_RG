module

public import Mathlib.Data.Finset.Update
public import Mathlib.Topology.Constructions

@[expose] public section

/-!
# Continuity of `Function.updateFinset`

Mathlib proves the continuity of `Function.update` (`Continuous.update`, `continuous_update`) but
not that of `Function.updateFinset`, which replaces the coordinates of a point in a finite set of
indices. This file adds it.

## Main statements

* `Continuous.updateFinset`: `x ↦ updateFinset (f x) s (g x)` is continuous for continuous `f`
  and `g`.
* `continuous_updateFinset`: `y ↦ updateFinset x s y` is continuous.
-/

open Function

variable {X ι : Type*} {π : ι → Type*} [TopologicalSpace X] [∀ i, TopologicalSpace (π i)]
  [DecidableEq ι]

/-- Replacing the coordinates in a finite set of indices is continuous in both arguments. -/
@[fun_prop]
theorem Continuous.updateFinset {s : Finset ι} {f : X → ∀ i, π i} {g : X → ∀ i : s, π i}
    (hf : Continuous f) (hg : Continuous g) : Continuous fun x => updateFinset (f x) s (g x) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ s
  · simp only [Function.updateFinset, hi, dite_true]
    exact (continuous_apply _).comp hg
  · simp only [Function.updateFinset, hi, dite_false]
    exact (continuous_apply _).comp hf

/-- Replacing the coordinates in a finite set of indices is continuous in the new coordinates. -/
theorem continuous_updateFinset (x : ∀ i, π i) (s : Finset ι) : Continuous (updateFinset x s) :=
  continuous_const.updateFinset continuous_id
