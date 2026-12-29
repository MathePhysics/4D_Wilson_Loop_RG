module

public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Sums over finite sets of products with vanishing factors

A sum over the finite sets `s` of elements with a property `p` of the products `Π_{a ∈ s} g a`
does not change if only the finite sets of elements with `p` and `q` are kept, when `g` vanishes
on the elements with `p` but not `q`: the other products vanish
(`hasSum_prod_subtype_and_iff`).  This removes the clusters of weight `0` from an expansion
over finite sets of clusters ([WL] `eq:link-expansion`, `eq:vacuum-occurrences`, where the factors
of the multisets which are not clusters vanish).

A Mathlib candidate.

## Main statements

* `hasSum_prod_subtype_and_iff`.
-/

@[expose] public section

open Finset

/-- **Dropping the elements of vanishing factor from a sum over finite sets of products**: if `g`
vanishes on the elements with `p` but not `q`, the sum over the finite sets of elements with `p`
of `Π_{a ∈ s} g a` is the sum over the finite sets of elements with `p` and `q`. -/
theorem hasSum_prod_subtype_and_iff {α K : Type*} [CommSemiring K] [TopologicalSpace K]
    {p q : α → Prop} {g : α → K} {x : K} (hg : ∀ a, p a → ¬q a → g a = 0) :
    HasSum (fun s : {s : Finset α // ∀ a ∈ s, p a ∧ q a} ↦ ∏ a ∈ s.1, g a) x ↔
      HasSum (fun s : Finset {a // p a} ↦ ∏ a ∈ s, g a) x := by
  classical
  set Φ : {s : Finset α // ∀ a ∈ s, p a ∧ q a} → Finset {a // p a} := fun s ↦ s.1.subtype p
  have hinj : Function.Injective Φ := fun s t hst ↦ by
    have hs := subtype_map_of_mem (p := p) fun a ha ↦ (s.2 a ha).1
    have ht := subtype_map_of_mem (p := p) fun a ha ↦ (t.2 a ha).1
    exact Subtype.ext
      (hs.symm.trans ((congrArg (map (Function.Embedding.subtype p)) hst).trans ht))
  have hzero : ∀ t ∉ Set.range Φ, ∏ a ∈ t, g a = 0 := fun t ht ↦ by
    by_contra hne
    refine ht ⟨⟨t.map (Function.Embedding.subtype p), fun a ha ↦ ?_⟩, ?_⟩
    · obtain ⟨b, hb, rfl⟩ := mem_map.1 ha
      exact ⟨b.2, by_contra fun hq ↦ hne (prod_eq_zero hb (hg _ b.2 hq))⟩
    · ext b
      simp [Φ, b.2]
  rw [← hinj.hasSum_iff hzero]
  convert Iff.rfl using 2
  funext s
  exact prod_subtype_of_mem g fun a ha ↦ (s.2 a ha).1
