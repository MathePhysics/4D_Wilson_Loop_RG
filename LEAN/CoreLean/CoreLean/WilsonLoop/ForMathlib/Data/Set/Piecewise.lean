module

public import Mathlib.Data.Set.Piecewise

@[expose] public section

/-!
# Agreement of two functions defined piecewise

`Set.EqOn.piecewise`: two functions defined piecewise along `t` agree on `s` if their first pieces
agree on `s ∩ t` and their second pieces on `s \ t`.  Mathlib has the one-sided forms
(`Set.piecewise_eqOn`, `Set.piecewise_eqOn_compl`, `Set.EqOn.piecewise_ite`), not this one.

A Mathlib candidate, for `Mathlib/Data/Set/Piecewise.lean`.
-/

namespace Set

variable {α β : Type*} {s t : Set α} [∀ j, Decidable (j ∈ t)] {f f' g g' : α → β}

/-- **Two functions defined piecewise along `t` agree on `s` where their pieces do**: the first
pieces on `s ∩ t`, the second ones on `s \ t`. -/
theorem EqOn.piecewise (hf : EqOn f f' (s ∩ t)) (hg : EqOn g g' (s \ t)) :
    EqOn (t.piecewise f g) (t.piecewise f' g') s := fun x hx ↦ by
  by_cases ht : x ∈ t
  · simp only [piecewise_eq_of_mem _ _ _ ht, hf ⟨hx, ht⟩]
  · simp only [piecewise_eq_of_notMem _ _ _ ht, hg ⟨hx, ht⟩]

end Set
