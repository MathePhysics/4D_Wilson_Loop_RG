module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentFamilies

@[expose] public section

/-!
# The families of components which meet a set

For a finite graph `Γ` and a finite set `t` of vertices, the finite families of connected,
pairwise separated sets of vertices each of which meets `t`, the empty family included
(`SimpleGraph.componentFamiliesMeeting`).  They are the families of components of the finite sets
all of whose components meet `t` (`SimpleGraph.ComponentsMeet`), so a sum over those sets is a sum
over these families (`SimpleGraph.sum_componentsMeet_eq_sum_componentFamiliesMeeting`).  For the
cubes of a grid with the graph of their walls they are the range of the sum of [WL]
`lem:word-expansion`.

A Mathlib candidate, with `SimpleGraph.sum_componentsMeet`.

## Main definitions

* `SimpleGraph.componentFamiliesMeeting Γ t`: the finite families of connected, pairwise separated
  sets of vertices each of which meets `t`.

## Main statements

* `SimpleGraph.mem_componentFamiliesMeeting`, `SimpleGraph.empty_mem_componentFamiliesMeeting`:
  membership, and the empty family.
* `SimpleGraph.sum_componentsMeet_eq_sum_componentFamiliesMeeting`: a sum over the finite sets all
  of whose components meet `t` is a sum over the families of components which meet `t`.

## Implementation notes

* `SimpleGraph.sum_componentsMeet` (`ComponentFamilies.lean`) states the same identity with the
  filter written out.  The two should become one when that file is next edited, with
  `sum_componentsMeet` stated through `componentFamiliesMeeting`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `lem:word-expansion` (the sets `𝔜`).
-/

open Finset

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] (Γ : SimpleGraph α)
  [DecidablePred Γ.IsComponentFamily]

/-- **The families of components which meet a set `t`**: the finite families of connected,
pairwise separated sets of vertices of `Γ` each of which meets `t`, the empty family included.
For the cubes of a grid with the graph of their walls and `t` the cubes on which the factors of a
word depend, these are the sets `𝔜` of `[WL]` `lem:word-expansion`: connected unions of cubes,
meeting `t`, no two of which have a cube or a wall in common. -/
def componentFamiliesMeeting (t : Finset α) : Finset (Finset (Finset α)) :=
  {S | Γ.IsComponentFamily S ∧ ∀ C ∈ S, ¬Disjoint C t}

variable {Γ} {t : Finset α} {S : Finset (Finset α)}

@[simp]
theorem mem_componentFamiliesMeeting :
    S ∈ Γ.componentFamiliesMeeting t ↔ Γ.IsComponentFamily S ∧ ∀ C ∈ S, ¬Disjoint C t := by
  simp [componentFamiliesMeeting]

/-- The empty family is a family of components which meet `t`. -/
@[simp]
theorem empty_mem_componentFamiliesMeeting : ∅ ∈ Γ.componentFamiliesMeeting t := by
  simp

/-- **A sum over the finite sets all of whose components meet `t` is a sum over the families of
components which meet `t`** (`SimpleGraph.sum_componentsMeet`). -/
theorem sum_componentsMeet_eq_sum_componentFamiliesMeeting {M : Type*} [AddCommMonoid M]
    (t : Finset α) (f : Finset α → M) :
    ∑ s with Γ.ComponentsMeet s t, f s = ∑ S ∈ Γ.componentFamiliesMeeting t, f (S.sup id) :=
  sum_componentsMeet t f

end SimpleGraph
