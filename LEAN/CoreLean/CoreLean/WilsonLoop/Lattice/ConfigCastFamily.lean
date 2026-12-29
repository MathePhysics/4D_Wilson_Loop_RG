module

public import CoreLean.WilsonLoop.Lattice.ConfigCast

/-!
# Transporting a property of a configuration along an equality of indices

A configuration transported to a size `f a` which depends on an index `a` (`Config.cast`) has a
property `P a` if the configuration transported to `f a'` has `P a'` and `a = a'`.  A property of a
configuration on one description of a sequence of domains so passes to an equal description, whose
size is only propositionally equal.

## Main statements

* `CoreLean.Config.prop_cast_of_eq`.
-/

@[expose] public section

namespace CoreLean.Config

/-- **A property of a transported configuration along an equality of the indices of the
sizes**: for a family `f` of sizes, a property `P a'` of a configuration transported to the size
`f a'` holds at `a = a'` for the configuration transported to the size `f a`.  A property of the
background of a step on one description of a sequence (`DomainSeq.toSeqDom`) passes so to the
sequence of a chart which is equal to it (`LocalisationChart.T`). -/
theorem prop_cast_of_eq {N : ℕ} {α : Sort*} {f : α → ℕ} (P : ∀ a, Config N (f a) → Prop)
    {a a' : α} (h : a = a') {n : ℕ} (U : Config N n) (hs : n = f a) (hs' : n = f a')
    (hP : P a' (U.cast hs')) : P a (U.cast hs) := by
  subst h
  exact hP

end CoreLean.Config
