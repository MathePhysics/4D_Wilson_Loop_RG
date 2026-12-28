module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ComponentFamilies

/-!
# The linking of sets through a family of sets

Two finite sets of vertices are *linked* through a family of sets `D i` if a set of the family
meets both.  On a family of components of a graph `Γ` (connected, pairwise separated sets) the
classes of this linking are the components of their union in the graph `Γ ⊔ fromSets D`, in which
any two vertices of a common set `D i` are adjacent (`SimpleGraph.LinkedThrough`,
`SimpleGraph.reachableIn_sup_fromSets_iff`).  So a partition of the components by the linking, as
[WL] makes the groups of the components of a term ("two active components are linked if they touch
a common member of `𝔅`"), is a partition of the vertices of their union by `Γ ⊔ fromSets D`, as
the expansion of the words makes the groups of factors (`ParamExp.factorGroups`).

A Mathlib candidate, with `ComponentFamilies.lean`.

## Main definitions

* `SimpleGraph.linkThrough D`: two distinct finite sets are adjacent if a set `D i` meets both.

## Main statements

* `SimpleGraph.eqvGen_linkedThrough_iff`: the linking of the components of a finite set generates
  the reachability of the linking among them.
* `SimpleGraph.IsComponentFamily.reachableIn_linkThrough_iff`: on a family of components, two
  members are joined by the linking iff two (any two) of their vertices are joined inside the union
  in `Γ ⊔ fromSets D`.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), the paragraph "Arcs and
  groups" before `lem:word-expansion`; Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), the linked
  classes of `lem:fluctuation-identity`.
-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {α ι ι' : Type*} {D : ι → Finset α} {C C' : Finset α}

/-- **The linking of finite sets through a family of sets**: two distinct finite sets are adjacent
if a set `D i` of the family meets both.  On a family of components of a graph `Γ` its classes are
those of `Γ ⊔ fromSets D` (`IsComponentFamily.reachableIn_linkThrough_iff`). -/
def linkThrough (D : ι → Finset α) : SimpleGraph (Finset α) :=
  fromRel fun C C' ↦ ∃ i, ¬Disjoint C (D i) ∧ ¬Disjoint C' (D i)

theorem linkThrough_adj :
    (linkThrough D).Adj C C' ↔ C ≠ C' ∧ ∃ i, ¬Disjoint C (D i) ∧ ¬Disjoint C' (D i) := by
  simp only [linkThrough, fromRel_adj, ne_eq, and_congr_right_iff]
  exact fun _ ↦ ⟨fun h ↦ h.elim id fun ⟨i, h, h'⟩ ↦ ⟨i, h', h⟩, Or.inl⟩

/-- **The linking through a subfamily** links fewer sets. -/
theorem linkThrough_comp_le (f : ι' → ι) : linkThrough (D ∘ f) ≤ linkThrough D := fun _ _ h ↦ by
  obtain ⟨hne, i, h⟩ := linkThrough_adj.1 h
  exact linkThrough_adj.2 ⟨hne, f i, h⟩

variable [DecidableEq α] {Γ : SimpleGraph α} {s : Finset α} {𝔜 : Finset (Finset α)} {a b : α}

/-- **The linking of the components of a finite set** (`SimpleGraph.LinkedThrough`) generates the
reachability of `linkThrough D` among the components. -/
theorem eqvGen_linkedThrough_iff :
    Relation.EqvGen (Γ.LinkedThrough s D) C C' ↔
      (linkThrough D).ReachableIn (Γ.componentsIn s).parts C C' := by
  constructor
  · intro h
    induction h with
    | rel u v huv =>
      obtain ⟨hu, hv, i, ⟨x, hx, hxi⟩, ⟨y, hy, hyi⟩⟩ := huv
      obtain rfl | hne := eq_or_ne u v
      · exact .rfl
      · exact Adj.reachableIn (linkThrough_adj.2 ⟨hne, i, not_disjoint_iff.2 ⟨x, hx, hxi⟩,
          not_disjoint_iff.2 ⟨y, hy, hyi⟩⟩) hu hv
    | refl => exact .rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  · intro h
    induction h with
    | refl => exact .refl _
    | @tail u v _ huv ih =>
      obtain ⟨-, i, hu, hv⟩ := linkThrough_adj.1 huv.1
      obtain ⟨x, hx, hxi⟩ := not_disjoint_iff.1 hu
      obtain ⟨y, hy, hyi⟩ := not_disjoint_iff.1 hv
      exact ih.trans _ _ _ (.rel _ _ ⟨huv.2.1, huv.2.2, i, ⟨x, hx, hxi⟩, ⟨y, hy, hyi⟩⟩)

/-- **The linking of a family of components is that of `Γ ⊔ fromSets D`**: two members `C`, `C'`
of a family of components of `Γ` are joined by the linking through the sets `D i` inside the family
iff a vertex `a` of `C` and a vertex `b` of `C'` are joined inside the union of the family in
`Γ ⊔ fromSets D`. -/
theorem IsComponentFamily.reachableIn_linkThrough_iff (h𝔜 : Γ.IsComponentFamily 𝔜) (hC : C ∈ 𝔜)
    (hC' : C' ∈ 𝔜) (ha : a ∈ C) (hb : b ∈ C') :
    (linkThrough D).ReachableIn 𝔜 C C' ↔
      (Γ ⊔ fromSets D).ReachableIn (𝔜.sup id : Finset α) a b := by
  have hparts := parts_componentsIn_sup h𝔜
  have hsub {C} (hC : C ∈ 𝔜) : C ⊆ 𝔜.sup id := le_sup (f := id) hC
  rw [reachableIn_sup_fromSets_iff (hsub hC ha) (hsub hC' hb),
    (Γ.componentsIn _).part_eq_of_mem (by rw [hparts]; exact hC) ha,
    (Γ.componentsIn _).part_eq_of_mem (by rw [hparts]; exact hC') hb, eqvGen_linkedThrough_iff,
    hparts]

end SimpleGraph
