module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Order.Interval.Finset.Nat

/-!
# A discrete intermediate value theorem on graphs

A function `f : V → ℕ` which increases by at most one along each edge of a graph takes, on a walk
from `u` to `v`, every value between `f u` and `f v`.  On a preconnected set `s` it therefore
takes every value between its values at two points of `s`, and `s` has at least `f b - f a + 1`
points.  For the `ℓ^∞`-distance from a fixed cube, on a union of cubes connected through cubes
which touch, this bounds the diameter of the union by its number of cubes, and it shows that such
a union has many cubes near a cube from which it reaches far ([WL] `lem:coarse-cubes`).

The values are natural numbers, which is all that distances need; the same argument works in any
`SuccOrder` with `f y ≤ succ (f x)` along the edges.

A Mathlib candidate, for `Mathlib/Combinatorics/SimpleGraph/Connectivity/`.

## Main statements

* `SimpleGraph.Walk.exists_mem_support_eq`: on a walk from `u` to `v`, `f` takes every value
  between `f u` and `f v`.
* `SimpleGraph.exists_mem_eq_of_preconnected_induce`: the same on a preconnected set of vertices.
* `SimpleGraph.Icc_subset_image_of_preconnected_induce`,
  `SimpleGraph.le_add_card_of_preconnected_induce`: on a preconnected finite set `s`, the values
  between `f a` and `f b` are values on `s`, so that `f b + 1 ≤ f a + #s`.
* `SimpleGraph.min_le_card_filter_le_of_preconnected_induce`: at least `min (j + 1) #s` points of
  `s` have `f ≤ f a + j`.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `lem:coarse-cubes` and
  its proof.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {f : V → ℕ} {i : ℕ}

/-- **A discrete intermediate value theorem**: if `f` increases by at most one along each edge,
then on a walk from `u` to `v` it takes every value between `f u` and `f v`. -/
theorem Walk.exists_mem_support_eq (hf : ∀ ⦃x y⦄, G.Adj x y → f y ≤ f x + 1) {u v : V}
    (p : G.Walk u v) (hu : f u ≤ i) (hv : i ≤ f v) : ∃ w ∈ p.support, f w = i := by
  induction p with
  | nil => exact ⟨_, List.mem_singleton_self _, le_antisymm hu hv⟩
  | @cons u x v h p ih =>
    rcases hu.eq_or_lt with hui | hui
    · exact ⟨u, p.support.mem_cons_self, hui⟩
    · obtain ⟨w, hw, hwi⟩ := ih ((hf h).trans hui) hv
      exact ⟨w, List.mem_cons_of_mem _ hw, hwi⟩

/-- **A discrete intermediate value theorem on a preconnected set**: if `f` increases by at most
one along each edge inside a preconnected set `s`, it takes on `s` every value between its values
at two points of `s`. -/
theorem exists_mem_eq_of_preconnected_induce {s : Set V} (hs : (G.induce s).Preconnected)
    (hf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → G.Adj x y → f y ≤ f x + 1) {a b : V} (ha : a ∈ s)
    (hb : b ∈ s) (hai : f a ≤ i) (hib : i ≤ f b) : ∃ w ∈ s, f w = i := by
  obtain ⟨p⟩ := hs ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨w, -, hw⟩ := p.exists_mem_support_eq (f := f ∘ Subtype.val)
    (fun x y h ↦ hf x.2 y.2 h) hai hib
  exact ⟨w, w.2, hw⟩

/-- On a preconnected finite set `s`, along whose edges `f` increases by at most one, the values
between the values of `f` at two points of `s` are values of `f` on `s`. -/
theorem Icc_subset_image_of_preconnected_induce {s : Finset V}
    (hs : (G.induce (s : Set V)).Preconnected)
    (hf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → G.Adj x y → f y ≤ f x + 1) {a b : V} (ha : a ∈ s)
    (hb : b ∈ s) : Icc (f a) (f b) ⊆ s.image f := fun i hi ↦ by
  obtain ⟨hai, hib⟩ := mem_Icc.1 hi
  obtain ⟨w, hw, rfl⟩ := exists_mem_eq_of_preconnected_induce hs hf ha hb hai hib
  exact mem_image_of_mem f hw

/-- **A preconnected finite set is at least as large as the variation of `f` on it**, if `f`
increases by at most one along its edges: `f b + 1 ≤ f a + #s` for `a, b ∈ s`. -/
theorem le_add_card_of_preconnected_induce {s : Finset V}
    (hs : (G.induce (s : Set V)).Preconnected)
    (hf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → G.Adj x y → f y ≤ f x + 1) {a b : V} (ha : a ∈ s)
    (hb : b ∈ s) : f b + 1 ≤ f a + #s := by
  classical
  have h :=
    (card_le_card (Icc_subset_image_of_preconnected_induce hs hf ha hb)).trans card_image_le
  have hs : 0 < #s := card_pos.2 ⟨a, ha⟩
  rw [Nat.card_Icc] at h
  omega

/-- **A preconnected finite set has many points near each of its points**: if `f` increases by at
most one along the edges inside `s`, then for `a ∈ s` and every `j`, at least `min (j + 1) #s`
points `b ∈ s` have `f b ≤ f a + j`.  Either `f` reaches `f a + j` on `s`, and then takes on `s`
the `j + 1` values from `f a` to `f a + j`, or `f < f a + j` on all of `s`. -/
theorem min_le_card_filter_le_of_preconnected_induce {s : Finset V}
    (hs : (G.induce (s : Set V)).Preconnected)
    (hf : ∀ ⦃x y⦄, x ∈ s → y ∈ s → G.Adj x y → f y ≤ f x + 1) {a : V} (ha : a ∈ s) (j : ℕ) :
    min (j + 1) #s ≤ #{b ∈ s | f b ≤ f a + j} := by
  classical
  by_cases h : ∃ b ∈ s, f a + j ≤ f b
  · obtain ⟨b, hb, hab⟩ := h
    have hsub : Icc (f a) (f a + j) ⊆ {b ∈ s | f b ≤ f a + j}.image f := fun i hi ↦ by
      obtain ⟨hai, hij⟩ := mem_Icc.1 hi
      obtain ⟨w, hw, rfl⟩ := exists_mem_eq_of_preconnected_induce hs hf ha hb hai (hij.trans hab)
      exact mem_image_of_mem f (mem_filter.2 ⟨hw, hij⟩)
    have := (card_le_card hsub).trans card_image_le
    rw [Nat.card_Icc] at this
    omega
  · push Not at h
    exact (min_le_right _ _).trans (card_le_card fun b hb ↦ mem_filter.2 ⟨hb, (h b hb).le⟩)

end SimpleGraph
