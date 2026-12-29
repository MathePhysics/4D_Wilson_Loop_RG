module

public import Mathlib.Logic.Function.Basic

/-!
# Functions defined piecewise by a family

`Function.piecewiseFamily p f g`: for a family of predicates `p i` on `α`, the function which is
`f i` where `p i` holds, and `g` where no `p i` does.  Where several `p i` hold one of the `f i` is
chosen, so the value is known where these agree (`Function.piecewiseFamily_of_forall_eq`), in
particular where only one `p i` holds (`Function.piecewiseFamily_of_unique`), as for a family of
pairwise disjoint sets.

Mathlib has `Set.piecewise` and `Function.update` for one set and one point, and `Set.iUnionLift`,
which has no value off the union and asks that the pieces agree.

A Mathlib candidate, for `Mathlib/Logic/Function/Basic.lean`.
-/

@[expose] public section

namespace Function

variable {ι α β γ : Type*}

open Classical in
/-- **A function defined piecewise by a family**: `f i` where `p i` holds, for some choice of `i` if
there are several, and `g` where no `p i` holds. -/
noncomputable def piecewiseFamily (p : ι → α → Prop) (f : ι → α → β) (g : α → β) (a : α) : β :=
  if h : ∃ i, p i a then f h.choose a else g a

variable {p : ι → α → Prop} {f f' : ι → α → β} {g g' : α → β} {a : α} {i : ι}

/-- Its value at `a` reads the `f i` with `p i a`, and `g` if there is none. -/
theorem piecewiseFamily_congr (hf : ∀ i, p i a → f i a = f' i a)
    (hg : (∀ i, ¬ p i a) → g a = g' a) : piecewiseFamily p f g a = piecewiseFamily p f' g' a := by
  by_cases h : ∃ i, p i a
  · rw [piecewiseFamily, piecewiseFamily, dite_eq_left h, dite_eq_left h, hf _ h.choose_spec]
  · rw [piecewiseFamily, piecewiseFamily, dite_eq_right h, dite_eq_right h, hg (not_exists.1 h)]

/-- Where no `p i` holds it is `g`. -/
theorem piecewiseFamily_of_forall_not (h : ∀ i, ¬ p i a) : piecewiseFamily p f g a = g a :=
  dite_eq_right (not_exists.2 h)

/-- It is `c` at `a` if each `f i` with `p i a`, and `g` if there is none, has the value `c`. -/
theorem piecewiseFamily_eq {c : β} (hf : ∀ i, p i a → f i a = c)
    (hg : (∀ i, ¬ p i a) → g a = c) : piecewiseFamily p f g a = c := by
  by_cases h : ∃ i, p i a
  · exact (dite_eq_left h).trans (hf _ h.choose_spec)
  · exact (dite_eq_right h).trans (hg (not_exists.1 h))

/-- Where `p i` holds it is `f i`, if the `f j` for which `p j` holds have the same value. -/
theorem piecewiseFamily_of_forall_eq (hi : p i a) (h : ∀ j, p j a → f j a = f i a) :
    piecewiseFamily p f g a = f i a :=
  piecewiseFamily_eq h fun hn ↦ absurd hi (hn i)

/-- **Where `p i` holds, and no other `p j`, it is `f i`.** -/
theorem piecewiseFamily_of_unique (hi : p i a) (h : ∀ j, p j a → j = i) :
    piecewiseFamily p f g a = f i a :=
  piecewiseFamily_of_forall_eq hi fun j hj ↦ by rw [h j hj]

/-- A map of the values commutes with it. -/
theorem map_piecewiseFamily (φ : β → γ) (p : ι → α → Prop) (f : ι → α → β) (g : α → β) (a : α) :
    φ (piecewiseFamily p f g a) = piecewiseFamily p (fun i a ↦ φ (f i a)) (fun a ↦ φ (g a)) a := by
  by_cases h : ∃ i, p i a
  · rw [piecewiseFamily, piecewiseFamily, dite_eq_left h, dite_eq_left h]
  · rw [piecewiseFamily, piecewiseFamily, dite_eq_right h, dite_eq_right h]

end Function
