module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentFamilies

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
* `SimpleGraph.connected_induce_of_componentsMeet`: a set containing a connected set `t`, all of
  whose components meet `t`, is connected.

## Implementation notes

* `SimpleGraph.sum_componentsMeet` (`ComponentFamilies.lean`) states the same identity with the
  filter written out.  The two should become one when that file is next edited, with
  `sum_componentsMeet` stated through `componentFamiliesMeeting`.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `lem:word-expansion` (the sets `𝔜`).
* Balaban Core (`BALABAN_CORE.tex`), `eq:parameter-localisation` (the unions `Y₀ ⊃ Y_c`).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-- **A set all of whose components meet a connected subset is connected**: every vertex of `s` is
joined inside `s` to a vertex of `t`, and any two vertices of `t` are joined inside `t`.  For the
cubes of a grid with the graph of their walls and a connected centre `t = Y_c`, these are the
unions `Y₀ ⊃ Y_c` of Core `eq:parameter-localisation`, every component of which contains a cube of
`Y_c`: they are domains. -/
theorem connected_induce_of_componentsMeet {α : Type*} [DecidableEq α] {Γ : SimpleGraph α}
    {s t : Finset α} (ht : (Γ.induce (t : Set α)).Connected) (hts : t ⊆ s)
    (h : Γ.ComponentsMeet s t) : (Γ.induce (s : Set α)).Connected := by
  obtain ⟨⟨d, hd⟩, ht⟩ := connected_induce_iff_reachableIn.1 ht
  have hreach : ∀ a ∈ s, Γ.ReachableIn s a d := fun a ha ↦ by
    obtain ⟨e, hea, het⟩ := not_disjoint_iff.1 (h _ ((Γ.componentsIn s).part_mem.2 ha))
    exact (mem_part_componentsIn.1 hea).2.2.trans
      ((ht e het d hd).mono le_rfl (coe_subset.2 hts))
  exact connected_induce_iff_reachableIn.2
    ⟨⟨d, hts hd⟩, fun a ha b hb ↦ (hreach a ha).trans (hreach b hb).symm⟩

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
