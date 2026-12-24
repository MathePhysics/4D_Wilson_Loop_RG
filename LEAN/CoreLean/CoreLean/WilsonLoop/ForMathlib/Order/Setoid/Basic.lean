module

public import Mathlib.Order.Setoid.Basic

@[expose] public section

/-!
# The kernel of a map with decidable equality is decidable

`Setoid.ker f` relates `a` and `b` when `f a = f b`; it is decidable when equality in the codomain
is, so that, for instance, `Finpartition.ofSetoid (Setoid.ker f)` (the partition into the fibres of
`f`) needs no classical decidability.

## Main definitions

* `Setoid.decidableRelKer`: the instance `DecidableRel (Setoid.ker f)` from `DecidableEq β`.
-/

/-- The kernel of a map to a type with decidable equality is decidable. -/
instance Setoid.decidableRelKer {α β : Type*} [DecidableEq β] (f : α → β) :
    DecidableRel (Setoid.ker f) := fun a b ↦ decEq (f a) (f b)
