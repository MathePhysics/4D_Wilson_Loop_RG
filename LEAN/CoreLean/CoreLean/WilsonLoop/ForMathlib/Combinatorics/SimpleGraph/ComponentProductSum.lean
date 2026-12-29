module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentFamilies

/-!
# The sum over finite sets of a product over their components

For a nonnegative function `a` of the finite sets of vertices of a finite graph, the sum over the
nonempty sets `s` of the product of `a` over the components of `s` is at most `e^S - 1`, where `S`
is the sum of `a` over the connected sets.  This is the Peierls argument of statistical mechanics
([WL] `eq:pattern-sum`): the components of `s` determine `s`, so that the sum is a part of the
expansion of `∏_X (1 + a X)` over the connected sets.

A Mathlib candidate, for `Mathlib/Combinatorics/SimpleGraph/Connectivity/`.

## Main statements

* `SimpleGraph.sum_prod_parts_componentsIn_le`: the sum over all sets is at most `e^S`.
* `SimpleGraph.sum_erase_empty_prod_parts_componentsIn_le`: the sum over the nonempty sets is at
  most `e^S - 1`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] (Γ : SimpleGraph α)
  [DecidablePred fun X : Finset α ↦ (Γ.induce (X : Set α)).Connected] {a : Finset α → ℝ}

/-- **The sum over the finite sets of vertices of the product over their components** of a
nonnegative function is at most the exponential of its sum over the connected sets ([WL]
`eq:pattern-sum`). -/
theorem sum_prod_parts_componentsIn_le (ha : ∀ X, 0 ≤ a X) :
    ∑ s, ∏ X ∈ (Γ.componentsIn s).parts, a X ≤
      Real.exp (∑ X with (Γ.induce ((X : Finset α) : Set α)).Connected, a X) := by
  classical
  calc ∑ s, ∏ X ∈ (Γ.componentsIn s).parts, a X
      = ∑ S with Γ.IsComponentFamily S, ∏ X ∈ S, a X :=
        sum_parts_componentsIn_univ fun S ↦ ∏ X ∈ S, a X
    _ ≤ ∑ S ∈ (univ.filter fun X : Finset α ↦ (Γ.induce (X : Set α)).Connected).powerset,
          ∏ X ∈ S, a X :=
        sum_le_sum_of_subset_of_nonneg
          (fun S hS ↦ mem_powerset.2 fun X hX ↦
            mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS).2.1 X hX⟩)
          fun S _ _ ↦ prod_nonneg fun X _ ↦ ha X
    _ = ∏ X with (Γ.induce ((X : Finset α) : Set α)).Connected, (1 + a X) := (prod_one_add _).symm
    _ ≤ Real.exp (∑ X with (Γ.induce ((X : Finset α) : Set α)).Connected, a X) := by
        rw [Real.exp_sum]
        exact prod_le_prod₀ (fun X _ ↦ add_nonneg zero_le_one (ha X)) fun X _ ↦ by
          linarith [Real.add_one_le_exp (a X)]

/-- **The sum over the nonempty finite sets of vertices of the product over their components** of a
nonnegative function is at most `e^S - 1`, with its sum `S` over the connected sets ([WL]
`eq:pattern-sum`). -/
theorem sum_erase_empty_prod_parts_componentsIn_le (ha : ∀ X, 0 ≤ a X) :
    ∑ s ∈ univ.erase ∅, ∏ X ∈ (Γ.componentsIn s).parts, a X ≤
      Real.exp (∑ X with (Γ.induce ((X : Finset α) : Set α)).Connected, a X) - 1 := by
  have h := Γ.sum_prod_parts_componentsIn_le ha
  rw [← add_sum_erase _ _ (mem_univ (∅ : Finset α))] at h
  have h0 : (Γ.componentsIn (∅ : Finset α)).parts = ∅ :=
    parts_componentsIn_eq_iff.2 ⟨rfl, isComponentFamily_empty⟩
  rw [h0, prod_empty] at h
  linarith

end SimpleGraph
