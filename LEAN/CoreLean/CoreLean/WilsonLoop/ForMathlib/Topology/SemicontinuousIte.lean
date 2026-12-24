module

public import Mathlib.Topology.Semicontinuity.Defs
public import Mathlib.Order.Filter.Basic
public import Mathlib.Topology.NhdsWithin

@[expose] public section

/-!
# A function lower semicontinuous on a closed set, extended by `⊤`

A function which is lower semicontinuous on a closed set `s` and is extended by `⊤` off `s` is
lower semicontinuous: near a point of `s` the extension is the function or `⊤`, and the
complement of `s` is open.  This is the form in which an infimum over a constrained set is
written as the infimum of a lower semicontinuous cost over a closed relation
(`SetRel.lowerSemicontinuous_fiberInf`).

## Main statements

* `LowerSemicontinuousOn.lowerSemicontinuous_ite_top`.
-/

open Filter Topology

variable {α β : Type*} [TopologicalSpace α] [Preorder β] [OrderTop β] {s : Set α}
  [DecidablePred (· ∈ s)] {f : α → β}

/-- **A function lower semicontinuous on a closed set, extended by `⊤`, is lower
semicontinuous.** -/
theorem LowerSemicontinuousOn.lowerSemicontinuous_ite_top (hf : LowerSemicontinuousOn f s)
    (hs : IsClosed s) : LowerSemicontinuous fun x ↦ if x ∈ s then f x else ⊤ := by
  intro x y hy
  by_cases hx : x ∈ s
  · simp only [hx, ↓reduceIte] at hy
    filter_upwards [eventually_nhdsWithin_iff.1 (hf x hx y hy)] with x' hx'
    split_ifs with h
    exacts [hx' h, hy.trans_le le_top]
  · simp only [hx, ↓reduceIte] at hy
    filter_upwards [hs.isOpen_compl.mem_nhds hx] with x' hx'
    simpa [Set.notMem_of_mem_compl hx'] using hy
