module

public import Mathlib.Algebra.Group.Action.Defs

/-!
# The action on a product through its second factor

An additive action of `M` on `β` defines an action of `M` on `α × β` which moves the second factor
only: `g +ᵥ (a, b) = (a, g +ᵥ b)`.  Mathlib's `Prod.addAction` needs an action on both factors;
this is the case of the trivial action on the first one, which is not an instance.  The
translations of a torus act in this way on its bonds `(μ, x)`.

## Main definitions

* `AddAction.prodSnd M α β`: the action of `M` on `α × β` through the second factor.

## Implementation notes

A definition, not an instance, to be installed locally with `letI`.
-/

@[expose] public section

namespace AddAction

variable (M α β : Type*) [AddMonoid M] [AddAction M β]

/-- **The action on a product through its second factor**: `g +ᵥ (a, b) = (a, g +ᵥ b)`. -/
abbrev prodSnd : AddAction M (α × β) where
  vadd g p := (p.1, g +ᵥ p.2)
  zero_vadd p := Prod.ext rfl (zero_vadd M p.2)
  add_vadd g g' p := Prod.ext rfl (add_vadd g g' p.2)

variable {M α β}

theorem prodSnd_vadd (g : M) (p : α × β) :
    letI := prodSnd M α β
    g +ᵥ p = (p.1, g +ᵥ p.2) :=
  rfl

end AddAction
