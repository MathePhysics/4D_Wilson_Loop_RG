module

public import CoreLean.WilsonLoop.Core.LinearSizeBounds
public import CoreLean.WilsonLoop.Proof.TermValidity

/-!
# The incidence of the connected components of a marked polymer and its touched members

The count of [WL] `prop:rooted-sums`(v) sums over a graph whose vertices are the connected
components `P` of a marked polymer `M` and the members `W ∈ 𝔅(M)` which it touches, a component
and a member being adjacent if a component of a group of `M` which touches the member has a cube
in the component. This file proves that this graph is connected, "by the proof of
`lem:group-covering`(i)", for any graph on the sum of the two sets which contains these edges.

## Main statements

* `SimpleGraph.ReachableIn.lift`: a map which sends the edges inside a set to walks inside another
  set sends walks to walks.
* `Cubes.IsMarkedPolymer.reachableIn_component`: the connected components of a marked polymer
  are joined through its sets `D_G`.
* `CubeGrid.mem_markCover`: the set `D_G` of a group is the union of the covers of the
  enlargements of its components.
* `MarkedConstituent.IsMarked.component_eq_of_mem_cover_enlarge`: the enlargement of a component
  of a group lies in one connected component of the marked polymer.
* `MarkedConstituent.IsMarked.connected_induce_components_touched`: the graph of the connected
  components of a marked polymer and its touched members is connected ([WL]
  `prop:rooted-sums`(v)).

## Implementation notes

The connected components of `M` are `Cubes.components M.polymer`, the component of a cube `x` of
`M` is `Cubes.component M.polymer x`. A walk of the graph of the linking of `M`
(`Cubes.linkGraph`) is sent to a walk between the components of its cubes: a wall keeps the
component, and two cubes of one set `D_G` lie in the enlargements of two components `Y`, `Y'` of the
group `G`, which are joined in `G` by components which touch a common member. The enlargement of a
component lies in one connected component of `M`. Each touched member `W` gives the two edges from
`W` to the components of the two linked components of the group.

## References

[WL] `prop:marked-polymers`, `lem:group-covering`(i), `prop:rooted-sums`(v); Core
`lem:fluctuation-identity`.
-/

@[expose] public section

open Finset SimpleGraph

/-! ### Lifting walks along a map -/

namespace SimpleGraph

variable {α β : Type*} {Γ : SimpleGraph α} {Γ' : SimpleGraph β} {s : Set α} {t : Set β}
  {a b : α}

/-- **A map which sends the edges inside `s` to walks inside `t` sends the walks inside `s` to
walks inside `t`** (the form of `Relation.ReflTransGen.lift'` for reachability inside a set). -/
theorem ReachableIn.lift (f : α → β) (h : Γ.ReachableIn s a b)
    (hf : ∀ u ∈ s, ∀ v ∈ s, Γ.Adj u v → Γ'.ReachableIn t (f u) (f v)) :
    Γ'.ReachableIn t (f a) (f b) :=
  Relation.ReflTransGen.lift' f (fun _ _ huv ↦ hf _ huv.2.1 _ huv.2.2 huv.1) _ _ h

end SimpleGraph

namespace CoreLean.WilsonLoop

/-! ### The components of a marked polymer -/

namespace Cubes

variable {m : ℕ} {𝔊 : Type*} {D : 𝔊 → Finset (Fin 4 → ZMod m)} {M : Finset (Fin 4 → ZMod m)}
  {β : Type*} {Γ : SimpleGraph β} {s : Set β}

/-- **Two cubes of a union which share a wall have the same component.** -/
theorem component_eq_of_adj {u v : Fin 4 → ZMod m} (hu : u ∈ M) (hv : v ∈ M)
    (huv : (wallGraph (ZMod m)).Adj u v) : component M v = component M u :=
  component_eq_of_mem (mem_component.2 ⟨hv, linked_iff_reachableIn.2 (huv.reachableIn hu hv)⟩)

/-- **The connected components of a marked polymer are joined through its sets `D_G`** (Core,
`lem:fluctuation-identity`; [WL] the proof of `lem:group-covering`(i): "any two connected
components of `M` are joined by a chain of connected components in which consecutive ones meet one
set `D_G`"): for any labelling `F` of the components, if the labels of the components of any two
cubes of `M` in a common set `D_G` are joined inside `s`, so are the labels of the components of
any two cubes of `M`. -/
theorem IsMarkedPolymer.reachableIn_component (h : IsMarkedPolymer D M)
    (F : Finset (Fin 4 → ZMod m) → β)
    (hD : ∀ x, ∀ u ∈ D x, ∀ v ∈ D x, u ∈ M → v ∈ M →
      Γ.ReachableIn s (F (component M u)) (F (component M v)))
    {u v : Fin 4 → ZMod m} (hu : u ∈ M) (hv : v ∈ M) :
    Γ.ReachableIn s (F (component M u)) (F (component M v)) := by
  refine ((connected_induce_iff_reachableIn.1 h.1).2 u hu v hv).lift (F ∘ component M)
    fun a ha b hb hab ↦ ?_
  rcases hab with hab | hab
  · simp only [Function.comp_apply, component_eq_of_adj ha hb hab, ReachableIn.rfl]
  · obtain ⟨-, x, hax, hbx⟩ := fromSets_adj.1 hab
    exact hD x a hax b hbx ha hb

end Cubes

namespace CubeGrid

variable {n : ℕ} [NeZero n] {g G : CubeGrid n}

/-- **The set `D_G` of a group is the union of the covers of the enlargements of its components**
([WL] `prop:marked-polymers`: "`D_G` consists of the cubes of the components of `G` and of the cubes
which share a point with them"). -/
theorem mem_markCover {P : Finset (Finset g.Idx)} {x : G.Idx} :
    x ∈ markCover g G P ↔ ∃ Y ∈ P, x ∈ cover g G (Cubes.enlarge Y) := by
  simp only [markCover, mem_cover, Cubes.mem_enlarge, mem_sup, id]
  constructor
  · rintro ⟨c, ⟨c', ⟨Y, hY, hc'⟩, hc'c⟩, rfl⟩
    exact ⟨Y, hY, c, ⟨c', hc', hc'c⟩, rfl⟩
  · rintro ⟨Y, hY, c, ⟨c', hc', hc'c⟩, rfl⟩
    exact ⟨c, ⟨c', ⟨Y, hY, hc'⟩, hc'c⟩, rfl⟩

end CubeGrid

/-! ### The incidence graph of a marked polymer -/

namespace MarkedConstituent

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {ι : Type*} {dep : ι → Finset (Site n)}
  {M : MarkedConstituent g G ι}

/-- **The enlargement of a component of a group lies in one connected component of the marked
polymer** ([WL] the proof of `lem:group-covering`(i): "the sets `Y^∼` lie in `M`", and they are
connected): any two cubes of `π_{k+1}` which contain a cube of the enlargement of a component have
the same connected component in `M`. -/
theorem IsMarked.component_eq_of_mem_cover_enlarge (h : M.IsMarked dep) (hgG : g.side ∣ G.side)
    {Y : Finset g.Idx} (hY : Y ∈ M.components) {x x' : G.Idx}
    (hx : x ∈ CubeGrid.cover g G (Cubes.enlarge Y))
    (hx' : x' ∈ CubeGrid.cover g G (Cubes.enlarge Y)) :
    Cubes.component M.polymer x' = Cubes.component M.polymer x :=
  Cubes.component_eq_of_mem <|
    (CubeGrid.IsConn.cover hgG (Cubes.IsConn.enlarge (h.isComponentFamily.1 Y hY))).subset_component
      (h.cover_enlarge_subset hY) hx hx'

variable {Γ : SimpleGraph (Finset G.Idx ⊕ ι)}

/-- **The graph of the connected components of a marked polymer and its touched members is
connected** ([WL] `prop:rooted-sums`(v): "Consider the graph whose vertices are the connected
components `P` of `M` and the members `W ∈ 𝔅(M)`, a component and a member being adjacent if a cube
of the component meets the dependence set of the member. It is connected, by the proof of
`lem:group-covering`(i), since a component of a group which touches a member lies in a connected
component of `M`."), for the dependence sets `dep`, any graph `Γ` on the sum of the components and
the members which joins a connected component `Q` of `M` to a touched member `W` whenever a
component of a group of `M` which touches `W` has a cube in `Q`, and nested grids. The set `𝔅(M)`
may be empty: `M` is then connected (`MarkedConstituent.IsMarked.isConn_polymer`). -/
theorem IsMarked.connected_induce_components_touched (hgG : g.side ∣ G.side) (h : M.IsMarked dep)
    (ht : ∀ W ∈ M.touched, M.TouchesSites (dep W))
    (hΓ : ∀ Q ∈ Cubes.components M.polymer, ∀ Y ∈ M.components,
      ¬Disjoint (CubeGrid.cover g G Y) Q →
      ∀ W ∈ M.touched, g.TouchesSites Y (dep W) → Γ.Adj (.inl Q) (.inr W)) :
    (Γ.induce (↑((Cubes.components M.polymer).disjSum M.touched) :
      Set (Finset G.Idx ⊕ ι))).Connected := by
  set S : Set (Finset G.Idx ⊕ ι) := ↑((Cubes.components M.polymer).disjSum M.touched) with hS
  have hq {x : G.Idx} (hx : x ∈ M.polymer) : .inl (Cubes.component M.polymer x) ∈ S := by
    rw [hS, mem_coe, inl_mem_disjSum]
    exact Cubes.mem_components.2 ⟨x, hx, rfl⟩
  have hw {W : ι} (hW : W ∈ M.touched) : .inr W ∈ S := by
    rw [hS, mem_coe, inr_mem_disjSum]
    exact hW
  -- A touched member is joined to the connected component of each cube of a component which
  -- touches it.
  have hadj {Y : Finset g.Idx} (hY : Y ∈ M.components) {W : ι} (hW : W ∈ M.touched)
      (hYW : g.TouchesSites Y (dep W)) {x : G.Idx} (hx : x ∈ CubeGrid.cover g G Y) :
      Γ.ReachableIn S (.inl (Cubes.component M.polymer x)) (.inr W) := by
    have hxM : x ∈ M.polymer := h.cover_subset hY hx
    exact (hΓ _ (Cubes.mem_components.2 ⟨x, hxM, rfl⟩) Y hY
      (not_disjoint_iff.2 ⟨x, hx, Cubes.self_mem_component hxM⟩) W hW hYW).reachableIn
      (hq hxM) (hw hW)
  -- A cube of `π_{k+1}` over a cube of a component.
  have hcover {Y : Finset g.Idx} (hY : Y ∈ M.components) :
      ∃ x, x ∈ CubeGrid.cover g G Y := by
    obtain ⟨y, hy⟩ := h.nonempty_of_mem_components hY
    exact ⟨_, CubeGrid.mem_cover.2 ⟨y, hy, rfl⟩⟩
  -- Two components joined in the linking through common touched members: the connected
  -- components of the cubes over their enlargements are joined.
  have hlink {Y Y' : Finset g.Idx} (hYY' : (M.componentLinks dep).ReachableIn M.components Y Y')
      (hY : Y ∈ M.components) {x x' : G.Idx} (hx : x ∈ CubeGrid.cover g G (Cubes.enlarge Y))
      (hx' : x' ∈ CubeGrid.cover g G (Cubes.enlarge Y')) :
      Γ.ReachableIn S (.inl (Cubes.component M.polymer x))
        (.inl (Cubes.component M.polymer x')) := by
    induction hYY' generalizing x' with
    | refl => rw [h.component_eq_of_mem_cover_enlarge hgG hY hx hx']
    | @tail Y₁ Y₂ _ h₁₂ ih =>
      obtain ⟨-, W, hW, hY₁W, hY₂W⟩ := (componentLinks_adj dep M).1 h₁₂.1
      obtain ⟨x₁, hx₁⟩ := hcover h₁₂.2.1
      obtain ⟨x₂, hx₂⟩ := hcover h₁₂.2.2
      rw [h.component_eq_of_mem_cover_enlarge hgG h₁₂.2.2
        (CubeGrid.cover_mono (Cubes.subset_enlarge Y₂) hx₂) hx']
      exact (ih (CubeGrid.cover_mono (Cubes.subset_enlarge Y₁) hx₁)).trans
        ((hadj h₁₂.2.1 hW hY₁W hx₁).trans (hadj h₁₂.2.2 hW hY₂W hx₂).symm)
  -- Any two cubes of `M` have joined connected components.
  have hpoly {u v : G.Idx} (hu : u ∈ M.polymer) (hv : v ∈ M.polymer) :
      Γ.ReachableIn S (.inl (Cubes.component M.polymer u))
        (.inl (Cubes.component M.polymer v)) := by
    refine h.isMarkedPolymer.reachableIn_component Sum.inl (fun P a ha b hb _ _ ↦ ?_) hu hv
    obtain ⟨Y, hY, haY⟩ := CubeGrid.mem_markCover.1 ha
    obtain ⟨Y', hY', hbY'⟩ := CubeGrid.mem_markCover.1 hb
    have hYc : Y ∈ M.components := (M.groups dep).le P.2 hY
    have hY'Y : Y' ∈ (M.groups dep).part Y := (M.groups dep).part_eq_of_mem P.2 hY ▸ hY'
    rw [groups, mem_part_componentsIn] at hY'Y
    exact hlink hY'Y.2.2 hYc haY hbY'
  -- Every vertex is joined to the connected component of a fixed cube of `M`.
  obtain ⟨x₀, hx₀⟩ := h.polymer_nonempty
  have hroot : ∀ a ∈ S, Γ.ReachableIn S (.inl (Cubes.component M.polymer x₀)) a := by
    rintro (Q | W) ha
    · rw [hS, mem_coe, inl_mem_disjSum, Cubes.mem_components] at ha
      obtain ⟨x, hx, rfl⟩ := ha
      exact hpoly hx₀ hx
    · rw [hS, mem_coe, inr_mem_disjSum] at ha
      obtain ⟨Y, hY, hYW⟩ := ht W ha
      obtain ⟨x, hx⟩ := hcover hY
      exact (hpoly hx₀ (h.cover_subset hY hx)).trans (hadj hY ha hYW hx)
  exact connected_induce_iff_reachableIn.2
    ⟨⟨_, hq hx₀⟩, fun a ha b hb ↦ (hroot a ha).symm.trans (hroot b hb)⟩

end MarkedConstituent

end CoreLean.WilsonLoop
