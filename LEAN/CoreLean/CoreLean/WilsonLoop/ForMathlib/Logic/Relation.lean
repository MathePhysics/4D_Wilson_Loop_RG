module

public import Mathlib.Logic.Relation

@[expose] public section

/-!
# A chain which leaves a set crosses its boundary

If `a` satisfies `p` and `b` does not, every chain of `r`-steps from `a` to `b` has a step from a
point of `p` to a point outside `p` (`Relation.ReflTransGen.exists_boundary`): the analogue for
`Relation.ReflTransGen` of `SimpleGraph.Walk.exists_boundary_dart`.

A Mathlib candidate, for `Mathlib/Logic/Relation.lean`.
-/

namespace Relation.ReflTransGen

variable {α : Type*} {r : α → α → Prop} {p : α → Prop} {a b : α}

/-- **A chain which leaves a set crosses its boundary**: if `a` satisfies `p`, `b` does not, and
`b` is reachable from `a` by `r`-steps, then some step `r x y` goes from `p` to its complement. -/
theorem exists_boundary (h : ReflTransGen r a b) (ha : p a) (hb : ¬p b) :
    ∃ x y, r x y ∧ p x ∧ ¬p y := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : p c
    · exact ⟨c, d, hcd, hc, hb⟩
    · exact ih hc

end Relation.ReflTransGen
