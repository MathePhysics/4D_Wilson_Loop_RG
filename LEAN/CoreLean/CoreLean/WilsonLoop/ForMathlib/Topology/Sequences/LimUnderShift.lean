module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter

/-!
# The limit of a shifted sequence

`limUnder atTop` reads a sequence only through its image filter, which a shift of the index does
not change (`Filter.map_add_atTop_eq_nat`).  So two sequences which agree after shifts of their
indices have the same `limUnder`, whether or not they converge.

## Main statements

* `Filter.limUnder_atTop_comp_add`: `limUnder atTop (fun m ↦ f (m + a)) = limUnder atTop f`.
* `Filter.limUnder_atTop_eq_of_comp_add`: sequences agreeing after shifts have the same
  `limUnder atTop`.

A Mathlib candidate, for `Mathlib/Topology/Defs/Filter.lean` or `Mathlib/Topology/Basic.lean`.
-/

@[expose] public section

namespace Filter

variable {X : Type*} [TopologicalSpace X] [Nonempty X]

/-- **A shift of the index does not change `limUnder atTop`**, without any convergence
assumption: the image filters agree (`map_add_atTop_eq_nat`). -/
theorem limUnder_atTop_comp_add (f : ℕ → X) (a : ℕ) :
    limUnder atTop (fun m ↦ f (m + a)) = limUnder atTop f := by
  conv_rhs => rw [limUnder, ← map_add_atTop_eq_nat a, map_map]
  rfl

/-- **Sequences which agree after shifts of their indices have the same `limUnder atTop`**,
whether or not they converge. -/
theorem limUnder_atTop_eq_of_comp_add {f f' : ℕ → X} {a b : ℕ} (h : ∀ m, f (m + a) = f' (m + b)) :
    limUnder atTop f = limUnder atTop f' := by
  rw [← limUnder_atTop_comp_add f a, ← limUnder_atTop_comp_add f' b, funext h]

end Filter
