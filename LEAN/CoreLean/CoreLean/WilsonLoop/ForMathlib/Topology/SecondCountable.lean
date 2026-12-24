module

public import Mathlib.Topology.Algebra.Constructions
public import Mathlib.Topology.Instances.Matrix

@[expose] public section

/-!
# Second countability of subtypes, `Mᵐᵒᵖ`, `Mˣ` and matrix spaces

Mathlib (at the version pinned here) provides `SecondCountableTopology` for products and pi
types, but not for the type synonyms and the subtype-like constructions built on them that carry
the topology of a matrix group such as `GL(n, ℂ) = (Matrix n n ℂ)ˣ` and its subgroups.  This
file adds the missing instances.  Second countability is what makes the Borel σ-algebra of a
product the product of the Borel σ-algebras, so that multiplication on such a group is
measurable (`MeasurableMul₂`) and the Haar measure of a compact matrix group behaves well under
products.

In [WL] this is the regularity of the gauge group needed for the product measure `dU`
(`eq:lattice-measure`).

## Main results

* `Subtype.instSecondCountableTopology`: a subtype `{x // p x}` for any predicate `p`.  Mathlib's
  `TopologicalSpace.Subtype.secondCountableTopology` is stated for the subtype of a `Set`, and
  is not found for the subtype `↥H` of a `Subgroup` (or any `SetLike`) `H`.
* `MulOpposite.instSecondCountableTopology`, `AddOpposite.instSecondCountableTopology`
* `Units.instSecondCountableTopology`, `AddUnits.instSecondCountableTopology`: the units of a
  second countable topological monoid, with the topology of the embedding `u ↦ (u, u⁻¹)`.
* `Matrix.instSecondCountableTopology`: matrices with countably many rows and columns.

## Implementation notes

These are Mathlib candidates: the subtype instance should replace Mathlib's
`TopologicalSpace.Subtype.secondCountableTopology` (in `Mathlib/Topology/Bases.lean`); the
instances for `Mᵐᵒᵖ` and `Mˣ` belong in `Mathlib/Topology/Algebra/Constructions.lean`, and the
one for matrices in `Mathlib/Topology/Instances/Matrix.lean`.
-/

open TopologicalSpace

variable {M : Type*} [TopologicalSpace M]

/-- A subtype of a second countable space is second countable.  Unlike Mathlib's
`TopologicalSpace.Subtype.secondCountableTopology`, this applies to any predicate, e.g. to the
subtype `↥H` of a subgroup `H`. -/
instance Subtype.instSecondCountableTopology [SecondCountableTopology M] {p : M → Prop} :
    SecondCountableTopology (Subtype p) :=
  TopologicalSpace.Subtype.secondCountableTopology {x | p x}

namespace MulOpposite

/-- The opposite of a second countable space is second countable. -/
@[to_additive /-- The opposite of a second countable space is second countable. -/]
instance instSecondCountableTopology [SecondCountableTopology M] :
    SecondCountableTopology Mᵐᵒᵖ :=
  opHomeomorph.symm.secondCountableTopology

end MulOpposite

namespace Units

/-- The units of a second countable topological monoid form a second countable space. -/
@[to_additive /-- The additive units of a second countable topological additive monoid form a
second countable space. -/]
instance instSecondCountableTopology [Monoid M] [SecondCountableTopology M] :
    SecondCountableTopology Mˣ :=
  isEmbedding_embedProduct.secondCountableTopology

end Units

namespace Matrix

/-- Matrices with countably many rows and columns over a second countable space form a second
countable space. -/
instance instSecondCountableTopology {m n R : Type*} [Countable m] [Countable n]
    [TopologicalSpace R] [SecondCountableTopology R] :
    SecondCountableTopology (Matrix m n R) :=
  inferInstanceAs (SecondCountableTopology (m → n → R))

end Matrix
