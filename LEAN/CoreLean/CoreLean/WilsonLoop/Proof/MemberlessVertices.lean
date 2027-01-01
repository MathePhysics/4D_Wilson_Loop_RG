module

public import CoreLean.WilsonLoop.Proof.PolymerVertexSum
public import CoreLean.WilsonLoop.Proof.StepGroupSize

/-!
# Polymer vertices without members and their encoding

The count of [WL] `prop:rooted-sums`(iv) sums over the polymer vertices of the groups of a step
whose set of touched members is empty. `Cubes.MemberlessVertexData` encodes such a family of
vertices by its polymer, the union of its components and its retained clusters. This file
constructs the encoding for every set of polymer vertices without members
(`MarkedConstituent.IsMemberlessQuadruple`), in particular for every set of occurring vertices
without touched members.

## Main statements

* `SimpleGraph.ReachableIn.of_sup_fromSets`: a walk which uses the cliques of a family of sets
  becomes a walk of the graph, if each set is joined inside the set of the walk.
* `Cubes.IsMarkedPolymer.isConn`: a marked polymer whose sets `D_G` are connected and lie in it
  is connected.
* `MarkedConstituent.IsMarked.isConn_polymer`: a marked polymer which touches no member is
  connected ([WL] `prop:rooted-sums`(iv): "`M` is connected").
* `MarkedConstituent.IsMemberlessQuadruple`: a polymer vertex without members, with the
  properties which the count of [WL] `prop:rooted-sums`(iv) uses.
* `MarkedConstituent.eq_of_sup_components_eq`: a polymer vertex whose components form a family of
  components is determined by its polymer, the union of its components, its touched members and
  its retained clusters.
* `MarkedConstituent.exists_memberlessVertexData`: the encoding of [WL] `prop:rooted-sums`(iv) for
  the polymer vertices without members.
* `StepGroup.isMemberlessQuadruple_of_mem_occurringVertices`: an occurring vertex without touched
  members is a polymer vertex without members.
* `StepGroup.eq_of_mem_occurringVertices`: an occurring vertex is determined by its polymer, the
  union of its components, its touched members and its retained clusters.
* `StepGroup.exists_memberlessVertexData`: the encoding of [WL] `prop:rooted-sums`(iv) for the
  occurring vertices without touched members.

## Implementation notes

An occurring vertex is a marked constituent of a group after forgetting its link choices
(`MarkedConstituent.forgetLinks`). Its components form a family of components, so they are the
components of their union (`SimpleGraph.parts_componentsIn_sup`). Without touched members the
components are not linked, every group is a single component `Y`, and its set `D_G` is the cover
of the enlargement of `Y`, a connected union of cubes inside the polymer.

## References

[WL] `lem:word-expansion`, `prop:marked-polymers`, `lem:group-covering`, `prop:rooted-sums`(iv),
the proof of `thm:size-bound`.
-/

@[expose] public section

open Finset SimpleGraph

/-! ### Walks through the cliques of a family of sets -/

namespace SimpleGraph

variable {α ι S : Type*} [Membership α S] {Γ : SimpleGraph α} {D : ι → S} {s : Set α} {a b : α}

/-- **A walk through the cliques of a family of sets is a walk of the graph** when any two vertices
of `s` in a common set `D i` are joined inside `s` in `Γ`: each edge of `fromSets D` is replaced by
such a walk. -/
theorem ReachableIn.of_sup_fromSets (h : (Γ ⊔ fromSets D).ReachableIn s a b)
    (hD : ∀ i, ∀ u ∈ D i, ∀ v ∈ D i, u ∈ s → v ∈ s → Γ.ReachableIn s u v) :
    Γ.ReachableIn s a b := by
  induction h with
  | refl => rfl
  | @tail u v _ huv ih =>
    refine ih.trans ?_
    rcases huv.1 with hΓ | hF
    · exact hΓ.reachableIn huv.2.1 huv.2.2
    · obtain ⟨-, i, hu, hv⟩ := fromSets_adj.1 hF
      exact hD i u hu v hv huv.2.1 huv.2.2

/-- **The induced graph stays connected without the cliques of a family of sets** if any two
vertices of `s` in a common set `D i` are joined inside `s` in `Γ`. -/
theorem Connected.induce_of_sup_fromSets (h : ((Γ ⊔ fromSets D).induce s).Connected)
    (hD : ∀ i, ∀ u ∈ D i, ∀ v ∈ D i, u ∈ s → v ∈ s → Γ.ReachableIn s u v) :
    (Γ.induce s).Connected := by
  obtain ⟨hne, hs⟩ := connected_induce_iff_reachableIn.1 h
  exact connected_induce_iff_reachableIn.2
    ⟨hne, fun a ha b hb ↦ (hs a ha b hb).of_sup_fromSets hD⟩

end SimpleGraph

namespace CoreLean.WilsonLoop

/-! ### Connected marked polymers -/

namespace Cubes

variable {m : ℕ} {𝔊 : Type*} {D : 𝔊 → Finset (Fin 4 → ZMod m)} {M : Finset (Fin 4 → ZMod m)}

/-- **A marked polymer with connected sets `D_G` inside it is connected** (Core,
`lem:fluctuation-identity`): a link through a set `D_G` is replaced by a walk inside `D_G`. -/
theorem IsMarkedPolymer.isConn (h : IsMarkedPolymer D M) (hD : ∀ x, IsConn (D x))
    (hDM : ∀ x, D x ⊆ M) : IsConn M :=
  h.1.induce_of_sup_fromSets fun x u hu v hv _ _ ↦
    (((connected_induce_iff_reachableIn.1 (hD x)).2 u hu v hv).mono le_rfl
      (coe_subset.2 (hDM x)))

end Cubes

/-! ### Marked polymers without touched members -/

namespace MarkedConstituent

variable {n : ℕ} [NeZero n] {g G : CubeGrid n} {Q : Type*} {dep : Q → Finset (Site n)}
  {M : MarkedConstituent g G Q}

/-- **The components of a marked polymer are the components of their union** (the sets `𝔜` of
[WL] `lem:word-expansion` are determined by the set of their cubes). -/
theorem IsMarked.parts_componentsIn_sup (h : M.IsMarked dep) :
    ((wallGraph (ZMod g.num)).componentsIn (M.components.sup id)).parts = M.components :=
  SimpleGraph.parts_componentsIn_sup h.isComponentFamily

/-- A marked polymer has a component ([WL] `prop:marked-polymers`: `𝔊(M) ≠ ∅`). -/
theorem IsMarked.components_nonempty (h : M.IsMarked dep) : M.components.Nonempty := by
  obtain ⟨⟨P, hP⟩, -⟩ := h.isMarkedPolymer.2
  obtain ⟨Y, hY⟩ := (M.groups dep).nonempty_of_mem_parts hP
  exact ⟨Y, (M.groups dep).le hP hY⟩

/-- The union of the components of a marked polymer is nonempty. -/
theorem IsMarked.sup_components_nonempty (h : M.IsMarked dep) :
    (M.components.sup id).Nonempty := by
  obtain ⟨Y, hY⟩ := h.components_nonempty
  obtain ⟨y, hy⟩ := h.nonempty_of_mem_components hY
  exact ⟨y, mem_sup.2 ⟨Y, hY, hy⟩⟩

/-- The cubes of the components of a marked polymer lie in it, read on the finer grid. -/
theorem IsMarked.sup_components_subset_refine (h : M.IsMarked dep) :
    M.components.sup id ⊆ CubeGrid.refine g G M.polymer :=
  Finset.sup_le fun _ hY ↦ CubeGrid.cover_subset_iff.1 (h.cover_subset hY)

/-- **Without touched members every group is a single component**: the components are not linked
([WL] `sec:localisation-expansion`, the groups are the classes of the linking through common
touched members). -/
theorem eq_singleton_of_mem_groups (ht : M.touched = ∅) {P : Finset (Finset g.Idx)}
    (hP : P ∈ (M.groups dep).parts) {Y : Finset g.Idx} (hY : Y ∈ P) : P = {Y} := by
  have hreach {Y Y'} (h : (M.componentLinks dep).ReachableIn M.components Y Y') : Y = Y' := by
    induction h with
    | refl => rfl
    | tail _ huv ih => simp [componentLinks_adj, ht] at huv
  rw [← (M.groups dep).part_eq_of_mem hP hY]
  ext Y'
  rw [groups, SimpleGraph.mem_part_componentsIn, mem_singleton]
  refine ⟨fun h ↦ (hreach h.2.2).symm, ?_⟩
  rintro rfl
  exact ⟨(M.groups dep).le hP hY, (M.groups dep).le hP hY, .rfl⟩

/-- **A marked polymer which touches no member is connected** ([WL] `prop:rooted-sums`(iv):
"`M` is connected"). The set `D_G` of a group `{Y}` is the cover of the enlargement of the
connected component `Y`, hence connected, and it lies in `M`. -/
theorem IsMarked.isConn_polymer (h : M.IsMarked dep) (ht : M.touched = ∅)
    (hgG : g.side ∣ G.side) : Cubes.IsConn M.polymer := by
  refine h.isMarkedPolymer.isConn (fun P ↦ ?_) fun P ↦ h.markCover_subset P.1 P.2
  obtain ⟨Y, hY⟩ := (M.groups dep).nonempty_of_mem_parts P.2
  rw [eq_singleton_of_mem_groups ht P.2 hY, CubeGrid.markCover, sup_singleton, id]
  exact CubeGrid.IsConn.cover hgG
    (Cubes.IsConn.enlarge (h.isComponentFamily.1 Y ((M.groups dep).le P.2 hY)))

end MarkedConstituent

/-! ### The occurring vertices -/

section Step

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

/-- **A union of `n` cubes of `π_{k+1}` consists of `L⁴ n` cubes of `π_k`** (Core, the remark after
`def:grids`). -/
theorem CubeSystem.card_refine_pi_succ
    (X : Finset (C.pi (k + 1) hk').Idx) :
    #(CubeGrid.refine (C.pi k hk) (C.pi (k + 1) hk') X) = C.L ^ 4 * #X := by
  rw [CubeGrid.card_refine (C.pi_side_dvd_pi_of_le (Nat.le_succ k) hk'),
    C.pi_side_div (Nat.le_succ k) hk hk', Nat.succ_sub (le_refl k), Nat.sub_self, pow_one,
    mul_comm]

/-! ### Polymer vertices without members -/

namespace MarkedConstituent

variable {v v' : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}

omit [DecidableEq κ] in
/-- **A polymer vertex is determined by its polymer, the union of its components, its touched
members and its retained clusters** ([WL] `prop:rooted-sums`(iv),(v): "the sets `𝔜_v` are
determined by the sets of their cubes"), for marked constituents without link choices whose
components form a family of components. -/
theorem eq_of_sup_components_eq (hv : v.forgetLinks = v) (hv' : v'.forgetLinks = v')
    (hY : (wallGraph (ZMod (C.pi k hk).num)).IsComponentFamily v.components)
    (hY' : (wallGraph (ZMod (C.pi k hk).num)).IsComponentFamily v'.components)
    (hp : v.polymer = v'.polymer) (hc : v.components.sup id = v'.components.sup id)
    (ht : v.touched = v'.touched) (hcl : v.clusters = v'.clusters) : v = v' := by
  have hcomp : v.components = v'.components := by
    rw [← parts_componentsIn_sup hY, hc, parts_componentsIn_sup hY']
  rw [← hv, ← hv']
  exact forgetLinks_eq_forgetLinks hp hcomp ht hcl

variable (v) in
/-- **A polymer vertex without members** ([WL] the polymer vertices before `prop:rooted-sums`,
with `𝔅_v = ∅`, in `prop:rooted-sums`(iv)): a marked constituent without link choices, so that it
is its quadruple `(M, 𝔜_v, ∅, 𝒦_v)`, which touches no member, whose polymer `M` is connected,
whose components form a nonempty family of components of cubes of `π_k` in `M`, and whose
retained clusters are incompatible with `M`. No occurrence in a term is asked for: these are the
properties which the count of `prop:rooted-sums`(iv) uses. -/
structure IsMemberlessQuadruple : Prop where
  /-- The vertex carries no link choices: it is its quadruple. -/
  forgetLinks_eq : v.forgetLinks = v
  /-- The vertex touches no member: `𝔅_v = ∅`. -/
  touched_eq : v.touched = ∅
  /-- The polymer `M` is connected. -/
  isConn_polymer : Cubes.IsConn v.polymer
  /-- The components are connected, and no two have a cube or a wall in common. -/
  isComponentFamily : (wallGraph (ZMod (C.pi k hk).num)).IsComponentFamily v.components
  /-- The set `𝔜_v` of components is nonempty. -/
  components_nonempty : v.components.Nonempty
  /-- The components are unions of cubes of `π_k` in `M`. -/
  sup_components_subset :
    v.components.sup id ⊆ CubeGrid.refine (C.pi k hk) (C.pi (k + 1) hk') v.polymer
  /-- The retained clusters are incompatible with `M`. -/
  clusterNotSim : ∀ Γ ∈ v.clusters, Cubes.ClusterNotSim Γ v.polymer

omit [DecidableEq κ] in
/-- The union of the components of a polymer vertex without members is nonempty. -/
theorem IsMemberlessQuadruple.sup_components_nonempty (h : v.IsMemberlessQuadruple) :
    (v.components.sup id).Nonempty := by
  obtain ⟨Y, hY⟩ := h.components_nonempty
  obtain ⟨⟨y, hy⟩⟩ := (h.isComponentFamily.1 Y hY).nonempty
  exact ⟨y, mem_sup.2 ⟨Y, hY, hy⟩⟩

omit [DecidableEq κ] in
/-- **The encoding of the polymer vertices without members** ([WL] `prop:rooted-sums`(iv) and
the proof of `thm:size-bound`): such a vertex is determined by its polymer, which is connected,
the nonempty union of its components, a subset of the `L⁴ #M` cubes of `π_k` in `M`, and its
retained clusters, which are incompatible with `M`. The collar clusters of `prop:collar-count`
are not recorded here. -/
theorem exists_memberlessVertexData
    (U : Set (MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)))
    (ν Λ r c κ' : ℝ) (hU : ∀ v ∈ U, v.IsMemberlessQuadruple)
    (hΛ : 1 ≤ Λ) (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hr : 10 ≤ r)
    (hκ : (C.L : ℝ) ^ 4 * Real.exp (-κ') ≤ 1)
    (hc : (6 * Real.exp 1 + 1) * c + 1 / 800 ≤ 1) :
    ∃ D : Cubes.MemberlessVertexData U (fun v ↦ v.polymer) (C.pi k hk).Idx C.L ν Λ r c κ',
      D.fine = CubeGrid.refine (C.pi k hk) (C.pi (k + 1) hk') ∧
      D.selected = (fun v ↦ v.components.sup id) ∧ D.links = (fun v ↦ v.clusters) ∧
      D.collar = (fun _ ↦ ∅) := by
  refine ⟨{
    fine := CubeGrid.refine (C.pi k hk) (C.pi (k + 1) hk')
    selected := fun v ↦ v.components.sup id
    links := fun v ↦ v.clusters
    collar := fun _ ↦ ∅
    injOn := ?_
    isConn := fun v hv ↦ (hU v hv).isConn_polymer
    card_fine_le := fun v _ ↦ (C.card_refine_pi_succ v.polymer).le
    fine_nonempty_subset := fun v hv ↦
      ⟨(hU v hv).sup_components_nonempty, (hU v hv).sup_components_subset⟩
    link_notSim := fun v hv ↦ (hU v hv).clusterNotSim
    collar_notSim := fun _ _ _ hΓ ↦ absurd hΓ (notMem_empty _)
    one_le := hΛ
    reserve_le := hν
    ten_le_rate := hr
    component_le := hκ
    cost_le := hc }, rfl, rfl, rfl, rfl⟩
  intro v hv v' hv' he
  simp only [Prod.mk.injEq] at he
  exact eq_of_sup_components_eq (hU v hv).forgetLinks_eq (hU v' hv').forgetLinks_eq
    (hU v hv).isComponentFamily (hU v' hv').isComponentFamily he.1 he.2.1
    ((hU v hv).touched_eq.trans (hU v' hv').touched_eq.symm) he.2.2.1

end MarkedConstituent

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}

namespace StepGroup

variable {v v' : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
  (TermGroup C γ t.label.ord_le)}

/-- An occurring polymer vertex has no link choices left ([WL] `sec:count`). -/
theorem forgetLinks_eq_of_mem_occurringVertices (hv : .inr v ∈ occurringVertices hk' F P) :
    v.forgetLinks = v := by
  obtain ⟨A, hA⟩ := mem_occurringVertices.1 hv
  obtain ⟨M, -, rfl⟩ := A.exists_forgetLinks_eq_of_mem_vertexSet hA
  exact M.forgetLinks_forgetLinks

/-- **An occurring polymer vertex is a marked polymer** ([WL] `prop:marked-polymers`). -/
theorem isMarked_of_mem_occurringVertices (hv : .inr v ∈ occurringVertices hk' F P) :
    v.IsMarked fun W : TermGroup C γ t.label.ord_le ↦ W.body := by
  obtain ⟨A, hA⟩ := mem_occurringVertices.1 hv
  obtain ⟨M, hM, rfl⟩ := A.exists_forgetLinks_eq_of_mem_vertexSet hA
  exact (MarkedConstituent.isMarked_congr (M := M) (M' := M.forgetLinks) rfl rfl rfl).1
    (A.isTerm.isMarked hM)

/-- **The retained clusters of an occurring polymer vertex are incompatible with its polymer**
([WL] `eq:link-factor`, `eq:vacuum-occurrences`). -/
theorem clusterNotSim_of_mem_occurringVertices (hv : .inr v ∈ occurringVertices hk' F P)
    {Γ : Multiset (Finset (C.pi (k + 1) hk').Idx)} (hΓ : Γ ∈ v.clusters) :
    Cubes.ClusterNotSim Γ v.polymer := by
  obtain ⟨A, hA⟩ := mem_occurringVertices.1 hv
  obtain ⟨M, hM, rfl⟩ := A.exists_forgetLinks_eq_of_mem_vertexSet hA
  rw [MarkedConstituent.clusters_forgetLinks] at hΓ
  exact (A.isTerm.carriersValid.carriesValidly M hM).clusterNotSim hΓ

/-- **An occurring polymer vertex is determined by its polymer, the union of its components, its
touched members and its retained clusters** ([WL] `prop:rooted-sums`(iv),(v): "the sets `𝔜_v`
are determined by the sets of their cubes"). -/
theorem eq_of_mem_occurringVertices (hv : .inr v ∈ occurringVertices hk' F P)
    (hv' : .inr v' ∈ occurringVertices hk' F P) (hp : v.polymer = v'.polymer)
    (hc : v.components.sup id = v'.components.sup id) (ht : v.touched = v'.touched)
    (hcl : v.clusters = v'.clusters) : v = v' :=
  MarkedConstituent.eq_of_sup_components_eq (forgetLinks_eq_of_mem_occurringVertices hv)
    (forgetLinks_eq_of_mem_occurringVertices hv')
    (isMarked_of_mem_occurringVertices hv).isComponentFamily
    (isMarked_of_mem_occurringVertices hv').isComponentFamily hp hc ht hcl

/-- **An occurring polymer vertex without touched members is a polymer vertex without members**
([WL] `prop:rooted-sums`(iv)). -/
theorem isMemberlessQuadruple_of_mem_occurringVertices
    (hv : .inr v ∈ occurringVertices hk' F P) (ht : v.touched = ∅) :
    v.IsMemberlessQuadruple where
  forgetLinks_eq := forgetLinks_eq_of_mem_occurringVertices hv
  touched_eq := ht
  isConn_polymer := (isMarked_of_mem_occurringVertices hv).isConn_polymer ht
    (C.pi_side_dvd_pi_of_le (Nat.le_succ k) hk')
  isComponentFamily := (isMarked_of_mem_occurringVertices hv).isComponentFamily
  components_nonempty := (isMarked_of_mem_occurringVertices hv).components_nonempty
  sup_components_subset := (isMarked_of_mem_occurringVertices hv).sup_components_subset_refine
  clusterNotSim _ := clusterNotSim_of_mem_occurringVertices hv

/-- **The encoding of the occurring vertices without touched members** ([WL]
`prop:rooted-sums`(iv) and the proof of `thm:size-bound`): the case of
`MarkedConstituent.exists_memberlessVertexData` for occurring vertices. -/
theorem exists_memberlessVertexData
    (U : Set (MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk')
      (TermGroup C γ t.label.ord_le))) (ν Λ r c κ' : ℝ)
    (hU : ∀ v ∈ U, .inr v ∈ occurringVertices hk' F P ∧ v.touched = ∅)
    (hΛ : 1 ≤ Λ) (hν : ν ≤ 1 / (1.2 * 10 ^ 6 * Λ)) (hr : 10 ≤ r)
    (hκ : (C.L : ℝ) ^ 4 * Real.exp (-κ') ≤ 1)
    (hc : (6 * Real.exp 1 + 1) * c + 1 / 800 ≤ 1) :
    ∃ D : Cubes.MemberlessVertexData U (fun v ↦ v.polymer) (C.pi k t.label.ord_le).Idx
      C.L ν Λ r c κ',
      D.fine = CubeGrid.refine (C.pi k t.label.ord_le) (C.pi (k + 1) hk') ∧
      D.selected = (fun v ↦ v.components.sup id) ∧ D.links = (fun v ↦ v.clusters) ∧
      D.collar = (fun _ ↦ ∅) :=
  MarkedConstituent.exists_memberlessVertexData U ν Λ r c κ'
    (fun v hv ↦ isMemberlessQuadruple_of_mem_occurringVertices (hU v hv).1 (hU v hv).2)
    hΛ hν hr hκ hc

end StepGroup

end Step

end CoreLean.WilsonLoop
