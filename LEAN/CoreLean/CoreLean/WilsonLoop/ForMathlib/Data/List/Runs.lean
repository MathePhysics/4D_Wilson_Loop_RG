module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.OfFn

/-!
# Runs of a list: the runs of `inl`s between the `inr`s, and a list cut at marked elements

Two ways of reading a list as a sequence of runs.

* A list `l` of `inl a`s and `inr b`s is a run `r₀` of `inl`s, followed by the `inr b`s, each
  with the run of `inl`s after it: `l.splitAtInr = (r₀, [(b₁, r₁), …, (b_k, r_k)])`.  Replacing the
  `inl a`s by lists `f a` and the `inr b`s by lists `g b` is concatenating the images of the runs
  and of the `b`s in this order (`List.flatMap_elim_eq_splitAtInr`), and so is multiplying their
  values in a monoid (`List.prod_map_elim_eq_splitAtInr`).
* A list which begins with an element satisfying `p` is the concatenation of the *chunks* of its
  elements satisfying `p`, if the chunk of each of them is the run of the list from it up to the
  next element satisfying `p` (`List.flatMap_filter_eq_self`).

A Mathlib candidate, for `Mathlib/Data/List/` (the second statement next to `List.splitBy`).

## Main definitions

* `List.splitAtInr`: the leading run of `inl`s of a list, and each `inr` with the run of `inl`s
  after it.

## Main statements

* `List.splitAtInr_spec`: a list of `inl`s and `inr`s is rebuilt from its runs;
  `List.flatMap_elim_eq_splitAtInr`, `List.prod_map_elim_eq_splitAtInr`: read through its runs.
* `List.map_fst_splitAtInr_snd`: the `inr`s of the runs are those of the list, in order;
  `List.map_splitAtInr_snd_eq_ofFn`: the runs after them, indexed by them.
* `List.flatMap_filter_eq_self`: a list cut at the elements satisfying a predicate.

## References

* Used for the loops of [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(c):
  a loop with the intervals of a family collapsed is a sequence of bonds and intervals, and the
  arcs of the word are the runs of bonds between the intervals.
-/

@[expose] public section

namespace List

variable {α β γ : Type*}

/-! ### The runs of `inl`s between the `inr`s -/

/-- **The runs of a list of `inl`s and `inr`s**: the leading run of the `inl`s, and each `inr b`
in order with the run of the `inl`s after it, so that
`l = inl r₀ ++ inr b₁ :: inl r₁ ++ ⋯ ++ inr b_k :: inl r_k`. -/
def splitAtInr : List (α ⊕ β) → List α × List (β × List α)
  | [] => ([], [])
  | .inl a :: l => (a :: (splitAtInr l).1, (splitAtInr l).2)
  | .inr b :: l => ([], (b, (splitAtInr l).1) :: (splitAtInr l).2)

@[simp]
theorem splitAtInr_nil : ([] : List (α ⊕ β)).splitAtInr = ([], []) :=
  rfl

@[simp]
theorem splitAtInr_cons_inl (a : α) (l : List (α ⊕ β)) :
    (.inl a :: l).splitAtInr = (a :: l.splitAtInr.1, l.splitAtInr.2) :=
  rfl

@[simp]
theorem splitAtInr_cons_inr (b : β) (l : List (α ⊕ β)) :
    (.inr b :: l).splitAtInr = ([], (b, l.splitAtInr.1) :: l.splitAtInr.2) :=
  rfl

/-- **A list of `inl`s and `inr`s is rebuilt from its runs**:
`l = inl r₀ ++ inr b₁ :: inl r₁ ++ ⋯ ++ inr b_k :: inl r_k`. -/
theorem splitAtInr_spec (l : List (α ⊕ β)) :
    l.splitAtInr.1.map .inl ++ l.splitAtInr.2.flatMap (fun x ↦ .inr x.1 :: x.2.map .inl) = l := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> (conv_rhs => rw [← ih]) <;> simp

/-- **A list of `inl`s and `inr`s read through its runs**: replacing each `inl a` by `f a` and
each `inr b` by `g b` is concatenating the images of the leading run, then of each `b` and the run
after it. -/
theorem flatMap_elim_eq_splitAtInr (l : List (α ⊕ β)) (f : α → List γ) (g : β → List γ) :
    l.flatMap (Sum.elim f g) =
      l.splitAtInr.1.flatMap f ++ l.splitAtInr.2.flatMap fun x ↦ g x.1 ++ x.2.flatMap f := by
  conv_lhs => rw [← l.splitAtInr_spec]
  simp [flatMap_assoc, flatMap_map]

/-- **The product along a list of `inl`s and `inr`s, read through its runs.** -/
theorem prod_map_elim_eq_splitAtInr {M : Type*} [Monoid M] (l : List (α ⊕ β)) (f : α → M)
    (g : β → M) :
    (l.map (Sum.elim f g)).prod =
      (l.splitAtInr.1.map f).prod * (l.splitAtInr.2.map fun x ↦ g x.1 * (x.2.map f).prod).prod := by
  conv_lhs => rw [← l.splitAtInr_spec]
  simp [flatMap_def, prod_flatten, Function.comp_def]

/-- The `inr`s of the runs of a list are its `inr`s, in order. -/
@[simp]
theorem map_fst_splitAtInr_snd (l : List (α ⊕ β)) :
    l.splitAtInr.2.map Prod.fst = l.filterMap Sum.getRight? := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [ih, filterMap_cons]

/-- There is one run after each `inr` of a list. -/
@[simp]
theorem length_splitAtInr_snd (l : List (α ⊕ β)) :
    l.splitAtInr.2.length = (l.filterMap Sum.getRight?).length := by
  rw [← map_fst_splitAtInr_snd, length_map]

/-- The runs after the `inr`s of a list, indexed by the `inr`s. -/
theorem map_splitAtInr_snd_eq_ofFn (l : List (α ⊕ β)) (H : β → List α → γ) :
    l.splitAtInr.2.map (fun x ↦ H x.1 x.2) = ofFn fun j : Fin (l.filterMap Sum.getRight?).length ↦
      H (l.filterMap Sum.getRight?)[j] (l.splitAtInr.2[j.1]'(by simp)).2 := by
  refine ext_getElem (by simp) fun j h₁ h₂ ↦ ?_
  simp only [getElem_map, List.getElem_ofFn]
  congr
  simp [← map_fst_splitAtInr_snd]

/-! ### A list cut at the elements of a predicate -/

/-- **A list cut at the elements satisfying a predicate**: if `l` begins with an element
satisfying `p`, and every element `l[j]` satisfying `p` begins a run `chunk l[j]` of `l` in which
no other element satisfies `p` and after which `l` ends or continues with an element satisfying
`p`, then `l` is the concatenation of the chunks of its elements satisfying `p`. -/
theorem flatMap_filter_eq_self {p : α → Bool} {chunk : α → List α} {l : List α}
    (h₀ : ∀ a ∈ l.head?, p a)
    (h : ∀ j (hj : j < l.length), p l[j] → chunk l[j] <+: l.drop j ∧
      (chunk l[j]).filter p = [l[j]] ∧ ∀ a ∈ (l.drop (j + (chunk l[j]).length)).head?, p a) :
    (l.filter p).flatMap chunk = l := by
  suffices H : ∀ m j, l.length - j = m → (∀ a ∈ (l.drop j).head?, p a) →
      ((l.drop j).filter p).flatMap chunk = l.drop j by
    simpa using H _ 0 rfl (by simpa using h₀)
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro j hm hj
    rcases Nat.lt_or_ge j l.length with hjl | hjl
    · have hpj : p l[j] := hj _ (by simp [hjl])
      obtain ⟨hpre, hfil, hnext⟩ := h j hjl hpj
      have hlen : 0 < (chunk l[j]).length := length_pos_iff.2 fun h0 ↦ by simp [h0] at hfil
      have hsplit : l.drop j = chunk l[j] ++ l.drop (j + (chunk l[j]).length) := by
        conv_lhs => rw [← take_append_drop (chunk l[j]).length (l.drop j)]
        rw [drop_drop, ← prefix_iff_eq_take.1 hpre, Nat.add_comm]
      have hle := hpre.length_le
      rw [length_drop] at hle
      rw [hsplit, filter_append, flatMap_append, hfil, flatMap_singleton,
        ih _ (by omega) _ rfl hnext]
    · simp [drop_eq_nil_of_le hjl]

end List
