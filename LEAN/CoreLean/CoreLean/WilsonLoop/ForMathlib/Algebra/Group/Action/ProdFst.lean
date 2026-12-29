module

public import Mathlib.Algebra.Group.Action.Defs

/-!
# The action on a subtype and on a product through its first factor

Two ways of building an additive action from another one, which Mathlib does not provide as
definitions for an arbitrary predicate or an arbitrary second factor:

* an action of `M` on `α` which preserves a predicate `p` acts on the subtype `{a // p a}`
  (`AddAction.subtype`); Mathlib's `SubAddAction` does this for a bundled invariant set;
* an action of `M` on `α` defines an action on `α × β` which moves the first factor only,
  `g +ᵥ (a, b) = (g +ᵥ a, b)` (`AddAction.prodFst`), the mirror image of `AddAction.prodSnd`.

The translations of a block lattice act in this way on the pairs `(y, x)` of a centre `y` in an
invariant set and a point `x` of its block.

## Main definitions

* `AddAction.subtype M p hp`: the action on the subtype of an invariant predicate.
* `AddAction.prodFst M α β`: the action of `M` on `α × β` through the first factor.

## Implementation notes

Definitions, not instances, to be installed locally with `letI`.
-/

@[expose] public section

namespace AddAction

variable (M : Type*) {α : Type*} [AddMonoid M] [AddAction M α]

/-- **The action on the subtype of an invariant predicate**: `g +ᵥ ⟨a, h⟩ = ⟨g +ᵥ a, _⟩`. -/
abbrev subtype (p : α → Prop) (hp : ∀ (g : M) a, p a → p (g +ᵥ a)) : AddAction M {a // p a} where
  vadd g a := ⟨g +ᵥ a.1, hp g a.1 a.2⟩
  zero_vadd a := Subtype.ext (zero_vadd M a.1)
  add_vadd g g' a := Subtype.ext (add_vadd g g' a.1)

variable {M} in
theorem subtype_vadd_coe {p : α → Prop} (hp : ∀ (g : M) a, p a → p (g +ᵥ a)) (g : M)
    (a : {a // p a}) :
    letI := subtype M p hp
    ((g +ᵥ a : {a // p a}) : α) = g +ᵥ (a : α) :=
  rfl

variable (α) (β : Type*)

/-- **The action on a product through its first factor**: `g +ᵥ (a, b) = (g +ᵥ a, b)`. -/
abbrev prodFst : AddAction M (α × β) where
  vadd g p := (g +ᵥ p.1, p.2)
  zero_vadd p := Prod.ext (zero_vadd M p.1) rfl
  add_vadd g g' p := Prod.ext (add_vadd g g' p.1) rfl

variable {M α β}

theorem prodFst_vadd (g : M) (p : α × β) :
    letI := prodFst M α β
    g +ᵥ p = (g +ᵥ p.1, p.2) :=
  rfl

end AddAction
