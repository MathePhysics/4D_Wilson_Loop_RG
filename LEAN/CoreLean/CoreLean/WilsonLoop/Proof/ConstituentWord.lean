module

public import CoreLean.WilsonLoop.Proof.MarkedWord
public import CoreLean.WilsonLoop.Proof.MemberlessVertices

/-!
# The marked word of one marked polymer — [WL] `lem:word-expansion`, `prop:marked-size`

A marked polymer `M` of a term (`MarkedConstituent`) carries its components and the members
`𝔅(M)` which they touch. Its groups `G ∈ 𝔊(M)` are the classes of the components linked through
common touched members (`MarkedConstituent.groups`). This file reads from it the data
`MarkedWord` of the groups which [WL] `prop:marked-size` uses: the components of each group, the
members `𝔅(G)` which they touch, and the counts `n(M)` and `#(G_M)`.

## Main definitions

* `MarkedConstituent.groupMembers dep M P`: the members `𝔅(G)` of `𝔅(M)` touched by a
  component of the group `P`.
* `MarkedConstituent.IsMarked.markedWord`: the marked word of a marked polymer, indexed by its
  groups.

## Main statements

* `MarkedConstituent.disjoint_groupMembers`: distinct groups touch disjoint sets of members.
* `MarkedConstituent.IsMarked.exists_markedWord`: the marked word has the touched members
  `𝔅(M)`, the number `n(M)` of the components and the number `#(G_M)` of their cubes, and `M` is
  marked internally by the supports of its groups, all of which lie in `M`.
* `StepGroup.touchesSites_of_mem_occurringVertices`: the premise on the touched members at an
  occurring polymer vertex.

## Implementation notes

The members of a group are the touched members of `M` which a component of the group touches
([WL] `lem:word-expansion`, "`𝔅(G)` the set of the members touched by the components of `G`").
A member touched by components of two groups links them, so the groups coincide. The cube count
of the word is the number of cubes of the union of the components, since the components share no
cube. All the groups of `M` have their supports `D_G` in `M`, so the links of
[WL] `prop:marked-polymers` through `𝔊(M)` are all the links (`Cubes.isInternallyMarked_iff`).

## References

[WL] `lem:word-expansion`, `prop:marked-polymers`, `prop:marked-size`, `eq:polymer-activity`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop

namespace MarkedConstituent

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {ι : Type*} (dep : ι → Finset (Site n))
  (v : MarkedConstituent g G ι)

/-- **The members `𝔅(G)` of a group** ([WL] `lem:word-expansion`): the touched members of the
marked polymer which a component of the group `P` touches. -/
def groupMembers (P : Finset (Finset g.Idx)) : Finset ι :=
  {W ∈ v.touched | ∃ Y ∈ P, g.TouchesSites Y (dep W)}

variable {dep v}

theorem mem_groupMembers {P : Finset (Finset g.Idx)} {W : ι} :
    W ∈ v.groupMembers dep P ↔ W ∈ v.touched ∧ ∃ Y ∈ P, g.TouchesSites Y (dep W) :=
  mem_filter

/-- **Two components touching a common touched member lie in one group** ([WL]
`sec:localisation-expansion`: two components are linked if they touch a common member). -/
theorem mem_part_groups_of_touchesSites {Y Y' : Finset g.Idx} (hY : Y ∈ v.components)
    (hY' : Y' ∈ v.components) {W : ι} (hW : W ∈ v.touched) (hYW : g.TouchesSites Y (dep W))
    (hY'W : g.TouchesSites Y' (dep W)) : Y' ∈ (v.groups dep).part Y := by
  rw [groups, SimpleGraph.mem_part_componentsIn]
  refine ⟨hY, hY', ?_⟩
  obtain rfl | hne := eq_or_ne Y Y'
  · rfl
  · exact SimpleGraph.Adj.reachableIn ((componentLinks_adj dep v).2 ⟨hne, W, hW, hYW, hY'W⟩) hY hY'

/-- **Distinct groups touch disjoint sets of members** ([WL] `lem:word-expansion`: a member
touched by a component of `G` "is touched by no component of another group"). -/
theorem disjoint_groupMembers {P P' : Finset (Finset g.Idx)} (hP : P ∈ (v.groups dep).parts)
    (hP' : P' ∈ (v.groups dep).parts) (hne : P ≠ P') :
    Disjoint (v.groupMembers dep P) (v.groupMembers dep P') := by
  refine disjoint_left.2 fun W hW hW' ↦ hne ?_
  obtain ⟨hWt, Y, hYP, hYW⟩ := mem_groupMembers.1 hW
  obtain ⟨-, Y', hYP', hY'W⟩ := mem_groupMembers.1 hW'
  have hY := (v.groups dep).le hP hYP
  have hY' := (v.groups dep).le hP' hYP'
  have h := mem_part_groups_of_touchesSites hY hY' hWt hYW hY'W
  rw [(v.groups dep).part_eq_of_mem hP hYP] at h
  exact ((v.groups dep).part_eq_of_mem hP h).symm.trans ((v.groups dep).part_eq_of_mem hP' hYP')

/-- **The marked word of a marked polymer** ([WL] `lem:word-expansion`, `prop:marked-size`),
indexed by its groups `G ∈ 𝔊(M)`: each group has its components and the members `𝔅(G)` which
they touch. -/
def IsMarked.markedWord (h : v.IsMarked dep) : MarkedWord g (v.groups dep).parts ι where
  parts P := P
  members P := v.groupMembers dep P
  nonempty P := (v.groups dep).nonempty_of_mem_parts P.2
  cubes_nonempty P _ hY := h.nonempty_of_mem_components ((v.groups dep).le P.2 hY)
  disjoint P P' hPP' := disjoint_groupMembers P.2 P'.2 (Subtype.coe_ne_coe.2 hPP')

variable (h : v.IsMarked dep)

@[simp] theorem IsMarked.markedWord_parts (P : (v.groups dep).parts) :
    h.markedWord.parts P = P :=
  rfl

@[simp] theorem IsMarked.markedWord_members (P : (v.groups dep).parts) :
    h.markedWord.members P = v.groupMembers dep P :=
  rfl

/-- **The touched members of the word are `𝔅(M)`** when every touched member is touched by a
component, as in a valid term (`TermConstituent.TouchingValid`). -/
theorem IsMarked.touched_markedWord [DecidableEq ι]
    (ht : ∀ W ∈ v.touched, v.TouchesSites (dep W)) : h.markedWord.touched univ = v.touched := by
  ext W
  simp only [MarkedWord.touched, mem_biUnion, mem_univ, true_and, markedWord_members,
    mem_groupMembers]
  refine ⟨fun ⟨_, hW, _⟩ ↦ hW, fun hW ↦ ?_⟩
  obtain ⟨Y, hY, hYW⟩ := ht W hW
  obtain ⟨P, hP, hYP⟩ := (v.groups dep).exists_mem hY
  exact ⟨⟨P, hP⟩, hW, Y, hYP, hYW⟩

/-- **The number `n(M)` of the components** of [WL] `prop:marked-size`. -/
theorem IsMarked.componentCount_markedWord : h.markedWord.componentCount univ = #v.components := by
  rw [MarkedWord.componentCount]
  simp only [markedWord_parts]
  rw [sum_coe_sort (v.groups dep).parts card, (v.groups dep).sum_card_parts]

/-- **The number `#(G_M)` of the cubes of the components** of [WL] `prop:marked-size`: the
components share no cube. -/
theorem IsMarked.cubeCount_markedWord :
    h.markedWord.cubeCount univ = #(v.components.sup id) := by
  classical
  have hd : ∀ S ⊆ v.components, #(S.sup id) = ∑ Y ∈ S, #Y := fun S hS ↦ by
    rw [sup_eq_biUnion, card_biUnion (t := id) fun Y hY Y' hY' hne ↦ disjoint_coe.1
      ((h.isComponentFamily.2 (hS hY) (hS hY') hne).disjoint)]
    rfl
  rw [MarkedWord.cubeCount]
  simp only [MarkedWord.cubes, markedWord_parts]
  rw [sum_coe_sort (v.groups dep).parts fun P ↦ #(P.sup id), hd _ subset_rfl]
  conv_rhs => rw [← (v.groups dep).biUnion_parts, sum_biUnion (v.groups dep).disjoint]
  exact sum_congr rfl fun P hP ↦ hd P ((v.groups dep).le hP)

/-- **Every group of `M` is a mark of `M`** ([WL] `prop:marked-polymers`: `𝔊(M)` for the
supports of the word is the set of all the groups of `M`). -/
theorem IsMarked.marksIn_markedWord :
    Cubes.marksIn (fun P ↦ CubeGrid.cover g G (h.markedWord.support P)) v.polymer = univ :=
  eq_univ_of_forall fun P ↦ Cubes.mem_marksIn.2 (h.markCover_subset P.1 P.2)

/-- **A marked polymer is marked internally by the supports of its word** ([WL]
`prop:marked-polymers`): its components are linked through the sets `D_G` of its groups. -/
theorem IsMarked.isInternallyMarked_markedWord :
    Cubes.IsInternallyMarked (fun P ↦ CubeGrid.cover g G (h.markedWord.support P)) v.polymer :=
  (Cubes.isInternallyMarked_iff fun P _ ↦ h.markCover_subset P.1 P.2).2 h.isMarkedPolymer

/-- **The marked word of one marked polymer** ([WL] `lem:word-expansion`, `prop:marked-size`,
`eq:polymer-activity`): a marked polymer whose touched members are touched by its components has
a marked word indexed by its groups, with the components of each group, the members `𝔅(G)`, the
touched members `𝔅(M)`, the number `n(M)` of the components and the number `#(G_M)` of their
cubes; all its groups are marks of `M`, and `M` is marked internally by their supports. -/
theorem IsMarked.exists_markedWord [DecidableEq ι] (h : v.IsMarked dep)
    (ht : ∀ W ∈ v.touched, v.TouchesSites (dep W)) :
    ∃ w : MarkedWord g (v.groups dep).parts ι,
      (∀ P, w.parts P = P.val) ∧
      (∀ P W, W ∈ w.members P ↔ W ∈ v.touched ∧ ∃ Y ∈ P.val, g.TouchesSites Y (dep W)) ∧
      w.touched univ = v.touched ∧ w.componentCount univ = #v.components ∧
      w.cubeCount univ = #(v.components.sup id) ∧
      Cubes.marksIn (fun P ↦ CubeGrid.cover g G (w.support P)) v.polymer = univ ∧
      Cubes.IsInternallyMarked (fun P ↦ CubeGrid.cover g G (w.support P)) v.polymer :=
  ⟨h.markedWord, fun _ ↦ rfl, fun _ _ ↦ mem_groupMembers, h.touched_markedWord ht,
    h.componentCount_markedWord, h.cubeCount_markedWord, h.marksIn_markedWord,
    h.isInternallyMarked_markedWord⟩

end MarkedConstituent

/-! ### The occurring polymer vertices -/

section Step

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk' : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  {v : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
    (TermGroup C γ t.label.ord_le)}

namespace StepGroup

/-- **The touched members of an occurring polymer vertex are touched by its components**
([WL] `lem:word-expansion`: `𝔅(M)` is the set of the members touched by the components). -/
theorem touchesSites_of_mem_occurringVertices (hv : .inr v ∈ occurringVertices hk' F P) :
    ∀ W ∈ v.touched, v.TouchesSites W.body := by
  obtain ⟨A, hA⟩ := mem_occurringVertices.1 hv
  obtain ⟨M, hM, rfl⟩ := A.exists_forgetLinks_eq_of_mem_vertexSet hA
  exact A.isTerm.touchingValid.touchesSites_of_mem_touched M hM

end StepGroup

end Step

end CoreLean.WilsonLoop
