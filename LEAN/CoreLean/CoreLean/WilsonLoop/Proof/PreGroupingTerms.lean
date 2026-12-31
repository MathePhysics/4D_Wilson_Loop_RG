module

public import CoreLean.WilsonLoop.Proof.TermValidity

/-!
# The terms of `eq:pre-grouping` and their validity — [WL] `sec:groups-of-step`

Inserting the link, vacuum and old-occurrence expansions (`eq:link-expansion`,
`eq:vacuum-occurrences`, `eq:old-occurrences`) into `eq:pre-grouping`, [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:groups-of-step`) obtains a
sum over the *terms* `t = (𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))`: a family `𝔅` of the step `k`, a set `𝔜` of
active components (`lem:word-expansion`), a set `𝔐` of marked polymers (`prop:marked-polymers`),
a set `𝓛` of links and a set `𝒪` of vacuum occurrences, each with the marked polymer which carries
it, and the old occurrences.  This file defines these terms (`PreGroupingTerm`), their validity in
[WL]'s terms (`PreGroupingTerm.IsValid`), and their constituents
(`PreGroupingTerm.toConstituents`), which are a valid set of constituents; the converse, the
bijection `t ↦ 𝔉` and the rearrangement of `prop:regrouping` are in
`Proof/PreGroupingRegrouping.lean`. The clusters of the old occurrences, of the links and of the
vacuum occurrences are clusters for predicates `IsOld`, `IsVac` fixed at the instantiation (the
clusters of the reference gas of the step `k`, `DressedLoopForm.IsReferenceCluster`, and the
clusters of vacuum polymers, `Cubes.IsCluster`), so that the valid terms are [WL]'s.

## Main definitions

* `CoreLean.WilsonLoop.PreGroupingTerm`: a term of `eq:pre-grouping` with the expansions inserted.
* `PreGroupingTerm.marked t M`: the marked polymer `M` of `t` with its components, its touched
  members `𝔅(M)`, and the links and vacuum occurrences which it carries.
* `PreGroupingTerm.IsValid Inc R IsOld IsVac t`: the validity of a term.
* `PreGroupingTerm.toConstituents`: the constituents of a term.

## Main statements

* `PreGroupingTerm.IsValid.mem_part_groups_marked_iff`: the groups of a marked polymer of a valid
  term are [WL]'s groups `G ∈ 𝔊(M)`, the classes of all the components linked through the members.
* `PreGroupingTerm.IsValid.pairwise_admissible`, `PreGroupingTerm.IsValid.isTerm`: the constituents
  of a valid term are a valid set of constituents.

## Implementation notes

* **The old occurrences** enter by their occurrence vertices `(Γ, n)`, `n ≥ 1` (the graph of the
  multiplicities, `Finsupp.IsGraph`), as in `DressedLoopForm.OldVertexSet`; the sequences
  `(Γ_j)` with the factor `1 / m!` of `eq:old-occurrences` are grouped by their multiplicities.
* **The carriers** of the links and the vacuum occurrences are part of the term, as [WL] retains
  each choice in the index; the weights `1 / #T` of the choices are numerical factors.
* **The clusters** of the links and the vacuum occurrences are multisets of polymers, and those of
  the old occurrences multisets of groups: [WL]'s finite sequences with the factor `1 / n!`, for
  the weights of the clusters as multisets (`HardCoreGas.clusterWeight`).  Which multisets are
  clusters is the parameter `IsOld`, resp. `IsVac`.
* **The contribution** of a term is an arbitrary function of its constituents here.  That it is
  the word `w_{k+1}(𝔉)` of the insertions `Y_𝒢` of its groups, and that the sum over the terms is
  `⟨F⟩` of `eq:pre-grouping`, are the remaining steps of `eq:regrouped`.

## References

* [WL] `eq:pre-grouping`, `eq:link-expansion`, `eq:vacuum-occurrences`, `eq:old-occurrences`,
  `lem:word-expansion`, `prop:marked-polymers`, `def:groups-of-step`, `prop:regrouping`,
  `eq:regrouped`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open PolymerGrid

section Step

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

variable (γ hk hk') in
/-- **A term of `eq:pre-grouping` with the expansions inserted** ([WL] `sec:groups-of-step`,
`t = (𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))`): the members `𝔅` (groups of the step `k`), the occurrence vertices
`(Γ, n)` of its old occurrences, the components `𝔜` (unions of cubes of `π_k`), the marked
polymers `𝔐` (unions of cubes of `π_{k+1}`), the links `(T, 𝒞)` and the vacuum occurrences `𝒞`,
each with the marked polymer which carries it. -/
@[ext]
structure PreGroupingTerm where
  /-- The family `𝔅` of the step `k`. -/
  members : Finset (TermGroup C γ hk)
  /-- The occurrence vertices `(Γ, n)` of the old occurrences. -/
  occurrences : Finset (Multiset (TermGroup C γ hk) × ℕ)
  /-- The components `𝔜`. -/
  components : Finset (Finset (C.pi k hk).Idx)
  /-- The marked polymers `𝔐`. -/
  polymers : Finset (Finset (C.pi (k + 1) hk').Idx)
  /-- The links `(T, 𝒞)`, each with its carrier. -/
  links : Finset (Finset (C.pi (k + 1) hk').Idx ×
    (Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx)))
  /-- The vacuum occurrences `𝒞`, each with its carrier. -/
  vacuum : Finset (Finset (C.pi (k + 1) hk').Idx × Multiset (Finset (C.pi (k + 1) hk').Idx))

namespace PreGroupingTerm

variable (t : PreGroupingTerm γ hk hk')

/-- **The components of a marked polymer** of a term: the components of `𝔜` which lie in it, read
on the grid `π_{k+1}`. -/
def componentsIn (M : Finset (C.pi (k + 1) hk').Idx) : Finset (Finset (C.pi k hk).Idx) :=
  {Y ∈ t.components | CubeGrid.cover (C.pi k hk) (C.pi (k + 1) hk') Y ⊆ M}

/-- **A marked polymer of a term with what it carries** ([WL] `def:groups-of-step`): the union `M`
of cubes, the components of `𝔜` in it, the members `𝔅(M)` which they touch, and the links and
vacuum occurrences of which it is the carrier. -/
def marked (M : Finset (C.pi (k + 1) hk').Idx) :
    MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk) where
  polymer := M
  components := t.componentsIn M
  touched := {W ∈ t.members | ∃ Y ∈ t.componentsIn M, (C.pi k hk).TouchesSites Y W.body}
  links := {l ∈ t.links | l.1 = M}.image Prod.snd
  vacuum := {o ∈ t.vacuum | o.1 = M}.image Prod.snd

@[simp] theorem marked_polymer (M : Finset (C.pi (k + 1) hk').Idx) : (t.marked M).polymer = M :=
  rfl

@[simp] theorem marked_components (M : Finset (C.pi (k + 1) hk').Idx) :
    (t.marked M).components = t.componentsIn M :=
  rfl

theorem marked_injective : Function.Injective t.marked := fun _ _ h ↦
  congrArg MarkedConstituent.polymer h

variable {t} {M : Finset (C.pi (k + 1) hk').Idx}

omit [DecidableEq κ] in
theorem mem_componentsIn {Y : Finset (C.pi k hk).Idx} :
    Y ∈ t.componentsIn M ↔
      Y ∈ t.components ∧ CubeGrid.cover (C.pi k hk) (C.pi (k + 1) hk') Y ⊆ M :=
  mem_filter

theorem mem_marked_touched {W : TermGroup C γ hk} :
    W ∈ (t.marked M).touched ↔ W ∈ t.members ∧ (t.marked M).TouchesSites W.body :=
  mem_filter

theorem mem_marked_links {l} : l ∈ (t.marked M).links ↔ (M, l) ∈ t.links := by
  simp only [marked, mem_image, mem_filter]
  exact ⟨fun ⟨x, ⟨hx, e⟩, hl⟩ ↦ e ▸ hl ▸ hx, fun h ↦ ⟨_, ⟨h, rfl⟩, rfl⟩⟩

theorem mem_marked_vacuum {𝒞} : 𝒞 ∈ (t.marked M).vacuum ↔ (M, 𝒞) ∈ t.vacuum := by
  simp only [marked, mem_image, mem_filter]
  exact ⟨fun ⟨x, ⟨hx, e⟩, hl⟩ ↦ e ▸ hl ▸ hx, fun h ↦ ⟨_, ⟨h, rfl⟩, rfl⟩⟩

variable (t) in
/-- **The constituents of a term** ([WL] `sec:groups-of-step`): its members, its occurrence
vertices, and its marked polymers with what they carry. -/
def toConstituents : Finset (TermConstituent γ hk hk') :=
  (t.members.disjSum t.occurrences).disjSum (t.polymers.map ⟨t.marked, t.marked_injective⟩)

@[simp] theorem inl_inl_mem_toConstituents {W : TermGroup C γ hk} :
    (.inl (.inl W) : TermConstituent γ hk hk') ∈ t.toConstituents ↔ W ∈ t.members := by
  simp [toConstituents]

@[simp] theorem inl_inr_mem_toConstituents {v : Multiset (TermGroup C γ hk) × ℕ} :
    (.inl (.inr v) : TermConstituent γ hk hk') ∈ t.toConstituents ↔ v ∈ t.occurrences := by
  simp [toConstituents]

theorem inr_mem_toConstituents
    {M' : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)} :
    (.inr M' : TermConstituent γ hk hk') ∈ t.toConstituents ↔
      ∃ M ∈ t.polymers, t.marked M = M' := by
  simp [toConstituents]

@[simp] theorem inr_marked_mem_toConstituents :
    (.inr (t.marked M) : TermConstituent γ hk hk') ∈ t.toConstituents ↔ M ∈ t.polymers := by
  rw [inr_mem_toConstituents]
  exact ⟨fun ⟨_, hM, e⟩ ↦ t.marked_injective e ▸ hM, fun h ↦ ⟨M, h, rfl⟩⟩

variable (Inc R : TermGroup C γ hk → TermGroup C γ hk → Prop)
  (IsOld : Multiset (TermGroup C γ hk) → Prop)
  (IsVac : Multiset (Finset (C.pi (k + 1) hk').Idx) → Prop) (t)

/-- **The validity of a term of `eq:pre-grouping`** ([WL] `sec:groups-of-step`), for the
incompatibility `Inc` and the compatibility `R` of the groups of the step `k`, the clusters
`IsOld` of the old occurrences (at the instantiation, the clusters of the reference gas of the step
`k`, `DressedLoopForm.IsReferenceCluster`) and the clusters `IsVac` of the links and the vacuum
occurrences (the clusters of vacuum polymers, `Cubes.IsCluster`):
* `𝔅` is a family of the step `k` (its members pairwise `R`);
* the old occurrences are a graph of multiplicities of clusters `IsOld` incompatible with a member
  of `𝔅` (`eq:old-occurrences`);
* `𝔜` is a set of `lem:word-expansion`: connected unions of cubes of `π_k`, pairwise compatible,
  each active for `𝔅`;
* `𝔐` is a set of `prop:marked-polymers`: pairwise compatible marked polymers whose sets `𝔊(M)`
  partition the groups of `𝔜` (every component lies in one, and the components of two of them
  touch no common member);
* a link `(T, 𝒞)` has `T ⊆ 𝔐` and a cluster `IsVac` incompatible with every member of `T`, and is
  carried by a member of `T` (`eq:link-expansion`);
* a vacuum occurrence is a cluster `IsVac` incompatible with at least two members of `𝔐`
  (`s(𝒞) ≥ 2`, `eq:vacuum-occurrences`), and is carried by one of them;
* a link and a vacuum occurrence have one carrier. -/
structure IsValid : Prop where
  /-- The members are pairwise compatible. -/
  pairwise_members : (t.members : Set (TermGroup C γ hk)).Pairwise R
  /-- The occurrence vertices are a graph of multiplicities. -/
  isGraph_occurrences : Finsupp.IsGraph t.occurrences
  /-- The cluster of an old occurrence is a cluster `IsOld`. -/
  isOld : ∀ v ∈ t.occurrences, IsOld v.1
  /-- An old occurrence is incompatible with a member. -/
  exists_incompatible : ∀ v ∈ t.occurrences, ∃ q ∈ v.1, ∃ W ∈ t.members, Inc q W
  /-- The components are connected and pairwise compatible. -/
  isComponentFamily : (wallGraph (ZMod (C.pi k hk).num)).IsComponentFamily t.components
  /-- Every component is active. -/
  active : ∀ Y ∈ t.components,
    (∃ p : Σ c, Fin (γ c).length, (C.pi k hk).cubeOf ((γ p.1).get p.2).posCoord.2 ∈ Y) ∨
      ∃ W ∈ t.members, (C.pi k hk).TouchesSites Y W.body
  /-- The marked polymers are pairwise compatible. -/
  pairwise_polymers : (t.polymers : Set (Finset (C.pi (k + 1) hk').Idx)).Pairwise
    fun M M' ↦ ¬NotSim M M'
  /-- Every marked polymer satisfies the conditions of `prop:marked-polymers`. -/
  isMarked : ∀ M ∈ t.polymers, (t.marked M).IsMarked fun W : TermGroup C γ hk ↦ W.body
  /-- Every component lies in a marked polymer. -/
  exists_cover_subset : ∀ Y ∈ t.components, ∃ M ∈ t.polymers,
    CubeGrid.cover (C.pi k hk) (C.pi (k + 1) hk') Y ⊆ M
  /-- Two marked polymers whose components touch a common member coincide. -/
  eq_of_touchesSites : ∀ M ∈ t.polymers, ∀ M' ∈ t.polymers, ∀ W ∈ t.members,
    (t.marked M).TouchesSites W.body → (t.marked M').TouchesSites W.body → M = M'
  /-- A link is carried by a member of its set `T`. -/
  carrier_mem_links : ∀ l ∈ t.links, l.1 ∈ l.2.1
  /-- The set `T` of a link consists of marked polymers. -/
  subset_polymers_of_mem_links : ∀ l ∈ t.links, l.2.1 ⊆ t.polymers
  /-- The cluster of a link is a cluster `IsVac`. -/
  isVac_of_mem_links : ∀ l ∈ t.links, IsVac l.2.2
  /-- The cluster of a link is incompatible with every member of its set `T`. -/
  notSim_of_mem_links : ∀ l ∈ t.links, ∀ P ∈ l.2.1, Cubes.ClusterNotSim l.2.2 P
  /-- A link has one carrier. -/
  injOn_links : Set.InjOn Prod.snd (t.links : Set (Finset (C.pi (k + 1) hk').Idx ×
    (Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx))))
  /-- A vacuum occurrence is a cluster `IsVac`. -/
  isVac_of_mem_vacuum : ∀ o ∈ t.vacuum, IsVac o.2
  /-- A vacuum occurrence is carried by a marked polymer with which it is incompatible. -/
  carrier_mem_vacuum : ∀ o ∈ t.vacuum, o.1 ∈ t.polymers ∧ Cubes.ClusterNotSim o.2 o.1
  /-- A vacuum occurrence is incompatible with two distinct marked polymers. -/
  exists_ne_of_mem_vacuum : ∀ o ∈ t.vacuum, ∃ M₁ ∈ t.polymers, ∃ M₂ ∈ t.polymers, M₁ ≠ M₂ ∧
    Cubes.ClusterNotSim o.2 M₁ ∧ Cubes.ClusterNotSim o.2 M₂
  /-- A vacuum occurrence has one carrier. -/
  injOn_vacuum : Set.InjOn Prod.snd
    (t.vacuum : Set (Finset (C.pi (k + 1) hk').Idx × Multiset (Finset (C.pi (k + 1) hk').Idx)))

variable {Inc R IsOld IsVac t}

/-- **The constituents of a valid term are pairwise admissible.** -/
theorem IsValid.pairwise_admissible (h : t.IsValid Inc R IsOld IsVac) :
    (t.toConstituents : Set (TermConstituent γ hk hk')).Pairwise
      (TermConstituent.Admissible R) := by
  rintro ((W | v) | M) ha ((W' | v') | M') hb hne <;> simp only [mem_coe] at ha hb <;>
    try trivial
  · simp only [inl_inl_mem_toConstituents] at ha hb
    exact h.pairwise_members ha hb fun e ↦ hne (e ▸ rfl)
  · simp only [inl_inr_mem_toConstituents] at ha hb
    exact h.isGraph_occurrences.2 ha hb fun e ↦ hne (e ▸ rfl)
  · obtain ⟨P, hP, rfl⟩ := inr_mem_toConstituents.1 ha
    obtain ⟨P', hP', rfl⟩ := inr_mem_toConstituents.1 hb
    have hPP' : P ≠ P' := fun e ↦ hne (e ▸ rfl)
    refine ⟨h.pairwise_polymers hP hP' hPP', disjoint_left.2 fun l hl hl' ↦ hPP' ?_,
      disjoint_left.2 fun 𝒞 h𝒞 h𝒞' ↦ hPP' ?_⟩
    · exact congrArg Prod.fst (h.injOn_links (mem_marked_links.1 hl) (mem_marked_links.1 hl') rfl)
    · exact congrArg Prod.fst
        (h.injOn_vacuum (mem_marked_vacuum.1 h𝒞) (mem_marked_vacuum.1 h𝒞') rfl)

/-- **The constituents of a valid term form a valid term** (`TermConstituent.IsTerm`). -/
theorem IsValid.isTerm (h : t.IsValid Inc R IsOld IsVac) :
    TermConstituent.IsTerm Inc IsOld IsVac t.toConstituents := by
  refine ⟨⟨⟨fun v hv ↦ ?_, fun M hM ↦ ?_⟩, fun M hM ↦ ?_, fun M hM l hl P hP ↦ ?_,
    fun M hM 𝒞 h𝒞 ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨q, hq, W, hW, hqW⟩ := h.exists_incompatible v (inl_inr_mem_toConstituents.1 hv)
    exact ⟨q, hq, W, inl_inl_mem_toConstituents.2 hW, hqW⟩
  · obtain ⟨P, -, rfl⟩ := inr_mem_toConstituents.1 hM
    refine ⟨fun l hl ↦ ?_, fun l hl ↦ ?_, fun 𝒞 h𝒞 ↦ ?_⟩
    · exact h.carrier_mem_links _ (mem_marked_links.1 hl)
    · exact h.notSim_of_mem_links _ (mem_marked_links.1 hl)
    · exact (h.carrier_mem_vacuum _ (mem_marked_vacuum.1 h𝒞)).2
  · obtain ⟨P, hP, rfl⟩ := inr_mem_toConstituents.1 hM
    exact (h.isMarked P hP).polymer_nonempty
  · obtain ⟨P', -, rfl⟩ := inr_mem_toConstituents.1 hM
    exact ⟨t.marked P, inr_marked_mem_toConstituents.2
      (h.subset_polymers_of_mem_links _ (mem_marked_links.1 hl) hP), rfl⟩
  · obtain ⟨P, -, rfl⟩ := inr_mem_toConstituents.1 hM
    obtain ⟨M₁, h₁, M₂, h₂, hne, hZ₁, hZ₂⟩ :=
      h.exists_ne_of_mem_vacuum _ (mem_marked_vacuum.1 h𝒞)
    exact ⟨t.marked M₁, t.marked M₂, inr_marked_mem_toConstituents.2 h₁,
      inr_marked_mem_toConstituents.2 h₂, t.marked_injective.ne hne, hZ₁, hZ₂⟩
  · rintro ((W | v) | M) ha
    · trivial
    · exact ⟨h.isGraph_occurrences.1 v (inl_inr_mem_toConstituents.1 ha),
        h.isOld v (inl_inr_mem_toConstituents.1 ha)⟩
    · obtain ⟨P, hP, rfl⟩ := inr_mem_toConstituents.1 ha
      exact ⟨h.isMarked P hP, fun l hl ↦ h.isVac_of_mem_links _ (mem_marked_links.1 hl),
        fun 𝒞 h𝒞 ↦ h.isVac_of_mem_vacuum _ (mem_marked_vacuum.1 h𝒞)⟩
  · refine ⟨fun M hM W hW ↦ ?_, fun M hM W hW ↦ ?_, fun M hM W hW hMW ↦ ?_, fun M hM Y hY ↦ ?_,
      fun M M' hM hM' W hW hW' ↦ ?_⟩ <;> obtain ⟨P, hP, rfl⟩ := inr_mem_toConstituents.1 hM
    · exact (mem_marked_touched.1 hW).2
    · exact inl_inl_mem_toConstituents.2 (mem_marked_touched.1 hW).1
    · exact mem_marked_touched.2 ⟨inl_inl_mem_toConstituents.1 hW, hMW⟩
    · exact (h.active Y (mem_componentsIn.1 hY).1).imp_right fun ⟨W, hW, hYW⟩ ↦
        ⟨W, inl_inl_mem_toConstituents.2 hW, hYW⟩
    · obtain ⟨P', hP', rfl⟩ := inr_mem_toConstituents.1 hM'
      rw [mem_marked_touched] at hW hW'
      rw [h.eq_of_touchesSites P hP P' hP' W hW.1 hW.2 hW'.2]

/-- **The groups of a marked polymer of a valid term are [WL]'s groups `G ∈ 𝔊(M)`**
(`lem:word-expansion`, `prop:marked-polymers`): the groups of `t.marked M`, computed from the
components in `M` linked through the members which they touch, are the classes of all the
components of the term linked through common members of `𝔅`, that is, of the linked graph of the
expansion of the words in the union `⋃𝔜` of the components
(`MarkedConstituent.mem_part_groups_iff`), which contain a component in `M`.  A linking through a
member `W` stays in `M` because the marked polymers whose components touch `W` coincide
(`IsValid.eq_of_touchesSites`). -/
theorem IsValid.mem_part_groups_marked_iff (h : t.IsValid Inc R IsOld IsVac) (hM : M ∈ t.polymers)
    {Y Y' : Finset (C.pi k hk).Idx} (hY : Y ∈ t.componentsIn M) (hY' : Y' ∈ t.components)
    {a b : (C.pi k hk).Idx} (ha : a ∈ Y) (hb : b ∈ Y') :
    Y' ∈ ((t.marked M).groups fun W : TermGroup C γ hk ↦ W.body).part Y ↔
      (wallGraph (ZMod (C.pi k hk).num) ⊔ SimpleGraph.fromSets fun W : t.members ↦
        (C.pi k hk).meeting (siteNbhd W.1.body 1)).ReachableIn
          (t.components.sup id : Finset (C.pi k hk).Idx) a b := by
  have hYt : Y ∈ t.components := (mem_componentsIn.1 hY).1
  rw [← h.isComponentFamily.reachableIn_fromMeets_iff hYt hY' ha hb, MarkedConstituent.groups,
    SimpleGraph.mem_part_componentsIn, marked_components]
  -- a linking through a member leaves no marked polymer
  have hcl : ∀ u ∈ (t.componentsIn M : Set (Finset (C.pi k hk).Idx)),
      ∀ v ∈ (t.components : Set (Finset (C.pi k hk).Idx)),
        (SimpleGraph.fromMeets fun W : t.members ↦
          (C.pi k hk).meeting (siteNbhd W.1.body 1)).Adj u v → v ∈ t.componentsIn M := by
    intro u hu v hv huv
    obtain ⟨-, ⟨W, hW⟩, hWu, hWv⟩ := SimpleGraph.fromMeets_adj.1 huv
    obtain ⟨M', hM', hvM'⟩ := h.exists_cover_subset v hv
    obtain rfl := h.eq_of_touchesSites M hM M' hM' W hW ⟨u, hu, not_disjoint_iff.2 hWu⟩
      ⟨v, mem_componentsIn.2 ⟨hv, hvM'⟩, not_disjoint_iff.2 hWv⟩
    exact mem_componentsIn.2 ⟨hv, hvM'⟩
  constructor
  · rintro ⟨-, -, hr⟩
    refine hr.mono (fun u v huv ↦ ?_) (coe_subset.2 (filter_subset _ _))
    obtain ⟨hne, W, hW, hWu, hWv⟩ := (MarkedConstituent.componentLinks_adj _ _).1 huv
    exact SimpleGraph.fromMeets_adj.2 ⟨hne, ⟨W, (mem_marked_touched.1 hW).1⟩,
      not_disjoint_iff.1 hWu, not_disjoint_iff.1 hWv⟩
  · intro hr
    have hr' := hr.of_closed hY hcl
    refine ⟨hY, hr'.mem hY,
      Relation.ReflTransGen.mono (fun u v ⟨huv, hu, hv⟩ ↦ ⟨?_, hu, hv⟩) _ _ hr'⟩
    obtain ⟨hne, ⟨W, hW⟩, hWu, hWv⟩ := SimpleGraph.fromMeets_adj.1 huv
    rw [← not_disjoint_iff] at hWu hWv
    exact (MarkedConstituent.componentLinks_adj _ _).2
      ⟨hne, W, mem_marked_touched.2 ⟨hW, u, hu, hWu⟩, hWu, hWv⟩

end PreGroupingTerm

end Step

end CoreLean.WilsonLoop
