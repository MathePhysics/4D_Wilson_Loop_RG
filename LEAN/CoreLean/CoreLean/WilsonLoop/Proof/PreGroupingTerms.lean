module

public import CoreLean.WilsonLoop.Proof.TermValidity

/-!
# The terms of `eq:pre-grouping` and the regrouping — [WL] `prop:regrouping`

Inserting the link, vacuum and old-occurrence expansions (`eq:link-expansion`,
`eq:vacuum-occurrences`, `eq:old-occurrences`) into `eq:pre-grouping`, [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:groups-of-step`) obtains a
sum over the *terms* `t = (𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))`: a family `𝔅` of the step `k`, a set `𝔜` of
active components (`lem:word-expansion`), a set `𝔐` of marked polymers (`prop:marked-polymers`),
a set `𝓛` of links and a set `𝒪` of vacuum occurrences, each with the marked polymer which carries
it, and the old occurrences.  This file defines these terms (`PreGroupingTerm`), their validity in
[WL]'s terms (`PreGroupingTerm.IsValid`), and the bijection onto the valid sets of constituents
(`PreGroupingTerm.constituentsEquiv`), and with it proves the bijection and the rearrangement of
the proof of `prop:regrouping`: `t ↦ 𝔉` is a bijection onto [WL]'s sets of pairwise compatible
groups of the step `k + 1` (`PreGroupingTerm.groupsEquiv`), and under the convergence of the sum
over the terms the sum over these sets converges to it (`PreGroupingTerm.hasSum_regrouping`).  The
clusters of the old occurrences, of the links and of the vacuum occurrences are clusters for
predicates `IsOld`, `IsVac` fixed at the instantiation (the clusters of the reference gas of the
step `k`, `DressedLoopForm.IsReferenceCluster`, and the clusters of vacuum polymers,
`Cubes.IsCluster`), so that the valid terms are [WL]'s.

## Main definitions

* `CoreLean.WilsonLoop.PreGroupingTerm`: a term of `eq:pre-grouping` with the expansions inserted.
* `PreGroupingTerm.marked t M`: the marked polymer `M` of `t` with its components, its touched
  members `𝔅(M)`, and the links and vacuum occurrences which it carries.
* `PreGroupingTerm.IsValid Inc R IsOld IsVac t`: the validity of a term.
* `PreGroupingTerm.toConstituents`, `PreGroupingTerm.ofConstituents`: the constituents of a term,
  and the term of a set of constituents.
* `PreGroupingTerm.constituentsEquiv`: the valid terms are the valid sets of constituents.
* `PreGroupingTerm.groupsEquiv`: **the bijection `t ↦ 𝔉` of `prop:regrouping`**.

## Main statements

* `PreGroupingTerm.IsValid.mem_part_groups_marked_iff`: the groups of a marked polymer of a valid
  term are [WL]'s groups `G ∈ 𝔊(M)`, the classes of all the components linked through the members.
* `PreGroupingTerm.IsValid.pairwise_admissible`, `PreGroupingTerm.IsValid.isTerm`: the constituents
  of a valid term are a valid set of constituents; `PreGroupingTerm.isValid_ofConstituents`: and
  conversely; `PreGroupingTerm.ofConstituents_toConstituents`,
  `PreGroupingTerm.toConstituents_ofConstituents`: the two maps are inverse to each other.
* `PreGroupingTerm.hasSum_regrouping`: **the rearrangement of the proof of [WL]
  `prop:regrouping`**: if the contributions of the terms are summable, the sum over the sets of
  pairwise compatible groups of the contributions of their unions converges to the sum over the
  terms; `PreGroupingTerm.hasSum_regrouping_of_summable_norm`: under [WL]'s absolute convergence.
* `PreGroupingTerm.hasSum_regrouping_mul`, `PreGroupingTerm.hasSum_regrouping_mul_of_summable_norm`:
  the same with the numerical factors distributed over the groups.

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
  notSim_of_mem_links : ∀ l ∈ t.links, ∀ P ∈ l.2.1, ∃ Z ∈ l.2.2, NotSim Z P
  /-- A link has one carrier. -/
  injOn_links : Set.InjOn Prod.snd (t.links : Set (Finset (C.pi (k + 1) hk').Idx ×
    (Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx))))
  /-- A vacuum occurrence is a cluster `IsVac`. -/
  isVac_of_mem_vacuum : ∀ o ∈ t.vacuum, IsVac o.2
  /-- A vacuum occurrence is carried by a marked polymer with which it is incompatible. -/
  carrier_mem_vacuum : ∀ o ∈ t.vacuum, o.1 ∈ t.polymers ∧ ∃ Z ∈ o.2, NotSim Z o.1
  /-- A vacuum occurrence is incompatible with two distinct marked polymers. -/
  exists_ne_of_mem_vacuum : ∀ o ∈ t.vacuum, ∃ M₁ ∈ t.polymers, ∃ M₂ ∈ t.polymers, M₁ ≠ M₂ ∧
    (∃ Z ∈ o.2, NotSim Z M₁) ∧ ∃ Z ∈ o.2, NotSim Z M₂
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

/-! ### The term of a set of constituents -/

variable (γ hk hk') in
/-- **The term of a set of constituents**, the inverse of `toConstituents` on the valid terms
(`ofConstituents_toConstituents`, `toConstituents_ofConstituents`): its members and occurrence
vertices, the components and the polymers of its marked constituents, and their links and vacuum
occurrences with them as carriers. -/
def ofConstituents (s : Finset (TermConstituent γ hk hk')) : PreGroupingTerm γ hk hk' where
  members := s.toLeft.toLeft
  occurrences := s.toLeft.toRight
  components := s.toRight.sup MarkedConstituent.components
  polymers := s.toRight.image MarkedConstituent.polymer
  links := s.toRight.biUnion fun M ↦ M.links.image (Prod.mk M.polymer)
  vacuum := s.toRight.biUnion fun M ↦ M.vacuum.image (Prod.mk M.polymer)

variable {s : Finset (TermConstituent γ hk hk')}

omit [DecidableEq κ] in
@[simp] theorem mem_ofConstituents_members {W : TermGroup C γ hk} :
    W ∈ (ofConstituents γ hk hk' s).members ↔ .inl (.inl W) ∈ s := by
  simp [ofConstituents]

omit [DecidableEq κ] in
@[simp] theorem mem_ofConstituents_occurrences {v : Multiset (TermGroup C γ hk) × ℕ} :
    v ∈ (ofConstituents γ hk hk' s).occurrences ↔ .inl (.inr v) ∈ s := by
  simp [ofConstituents]

omit [DecidableEq κ] in
theorem mem_ofConstituents_components {Y : Finset (C.pi k hk).Idx} :
    Y ∈ (ofConstituents γ hk hk' s).components ↔ ∃ M, .inr M ∈ s ∧ Y ∈ M.components := by
  simp [ofConstituents]

omit [DecidableEq κ] in
theorem mem_ofConstituents_polymers {P : Finset (C.pi (k + 1) hk').Idx} :
    P ∈ (ofConstituents γ hk hk' s).polymers ↔ ∃ M, .inr M ∈ s ∧ M.polymer = P := by
  simp [ofConstituents]

omit [DecidableEq κ] in
theorem mem_ofConstituents_links {l} :
    l ∈ (ofConstituents γ hk hk' s).links ↔
      ∃ M, .inr M ∈ s ∧ M.polymer = l.1 ∧ l.2 ∈ M.links := by
  simp only [ofConstituents, mem_biUnion, mem_toRight, mem_image]
  exact ⟨fun ⟨M, hM, x, hx, e⟩ ↦ ⟨M, hM, e ▸ rfl, e ▸ hx⟩,
    fun ⟨M, hM, e, hl⟩ ↦ ⟨M, hM, l.2, hl, Prod.ext e rfl⟩⟩

omit [DecidableEq κ] in
theorem mem_ofConstituents_vacuum {o} :
    o ∈ (ofConstituents γ hk hk' s).vacuum ↔
      ∃ M, .inr M ∈ s ∧ M.polymer = o.1 ∧ o.2 ∈ M.vacuum := by
  simp only [ofConstituents, mem_biUnion, mem_toRight, mem_image]
  exact ⟨fun ⟨M, hM, x, hx, e⟩ ↦ ⟨M, hM, e ▸ rfl, e ▸ hx⟩,
    fun ⟨M, hM, e, hl⟩ ↦ ⟨M, hM, o.2, hl, Prod.ext e rfl⟩⟩

/-- **A valid term is the term of its constituents.** -/
theorem ofConstituents_toConstituents (h : t.IsValid Inc R IsOld IsVac) :
    ofConstituents γ hk hk' t.toConstituents = t := by
  ext x
  · simp
  · simp
  · simp only [mem_ofConstituents_components, inr_mem_toConstituents]
    constructor
    · rintro ⟨_, ⟨P, -, rfl⟩, hx⟩
      exact (mem_componentsIn.1 hx).1
    · intro hx
      obtain ⟨P, hP, hxP⟩ := h.exists_cover_subset x hx
      exact ⟨_, ⟨P, hP, rfl⟩, mem_componentsIn.2 ⟨hx, hxP⟩⟩
  · simp only [mem_ofConstituents_polymers, inr_mem_toConstituents]
    exact ⟨fun ⟨_, ⟨P, hP, rfl⟩, e⟩ ↦ e ▸ hP, fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩
  · simp only [mem_ofConstituents_links, inr_mem_toConstituents]
    constructor
    · rintro ⟨_, ⟨P, -, rfl⟩, rfl, hx⟩
      exact mem_marked_links.1 hx
    · intro hx
      have hP := h.subset_polymers_of_mem_links x hx (h.carrier_mem_links x hx)
      exact ⟨_, ⟨x.1, hP, rfl⟩, rfl, mem_marked_links.2 hx⟩
  · simp only [mem_ofConstituents_vacuum, inr_mem_toConstituents]
    constructor
    · rintro ⟨_, ⟨P, -, rfl⟩, rfl, hx⟩
      exact mem_marked_vacuum.1 hx
    · intro hx
      exact ⟨_, ⟨x.1, (h.carrier_mem_vacuum x hx).1, rfl⟩, rfl, mem_marked_vacuum.2 hx⟩

variable (hs : (s : Set (TermConstituent γ hk hk')).Pairwise (TermConstituent.Admissible R))
  (h : TermConstituent.IsTerm Inc IsOld IsVac s)
include hs h

/-- **A marked polymer of a valid set of constituents is the marked polymer of its term**: its
components are those of the term in it, its touched members those which they touch, and its links
and vacuum occurrences those of which it is the carrier. -/
theorem marked_ofConstituents
    {M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)} (hM : .inr M ∈ s) :
    (ofConstituents γ hk hk' s).marked M.polymer = M := by
  have hc : (ofConstituents γ hk hk' s).componentsIn M.polymer = M.components := by
    ext Y
    rw [mem_componentsIn, mem_ofConstituents_components]
    constructor
    · rintro ⟨⟨M', hM', hY⟩, hYM⟩
      have hM'M := TermConstituent.eq_of_not_disjoint_polymer hs hM' hM <| by
        obtain ⟨y, hy⟩ := (h.isMarked hM').nonempty_of_mem_components hY
        have hy' : CubeGrid.parent (C.pi k hk) (C.pi (k + 1) hk') y ∈
            CubeGrid.cover (C.pi k hk) (C.pi (k + 1) hk') Y := CubeGrid.mem_cover.2 ⟨y, hy, rfl⟩
        exact not_disjoint_iff.2 ⟨_, (h.isMarked hM').cover_subset hY hy', hYM hy'⟩
      exact hM'M ▸ hY
    · exact fun hY ↦ ⟨⟨M, hM, hY⟩, (h.isMarked hM).cover_subset hY⟩
  have hp {M'} (hM' : .inr M' ∈ s) (e : M'.polymer = M.polymer) : M' = M :=
    h.eq_of_polymer_eq hs hM' hM e
  ext x
  · rfl
  · rw [marked_components, hc]
  · rw [mem_marked_touched, mem_ofConstituents_members, MarkedConstituent.touchesSites_iff,
      marked_components, hc, ← MarkedConstituent.touchesSites_iff]
    exact ⟨fun ⟨hW, hMW⟩ ↦ h.touchingValid.mem_touched M hM x hW hMW,
      fun hx ↦ ⟨h.touchingValid.mem_of_mem_touched M hM x hx,
        h.touchingValid.touchesSites_of_mem_touched M hM x hx⟩⟩
  · rw [mem_marked_links, mem_ofConstituents_links]
    exact ⟨fun ⟨M', hM', e, hx⟩ ↦ hp hM' e ▸ hx, fun hx ↦ ⟨M, hM, rfl, hx⟩⟩
  · rw [mem_marked_vacuum, mem_ofConstituents_vacuum]
    exact ⟨fun ⟨M', hM', e, hx⟩ ↦ hp hM' e ▸ hx, fun hx ↦ ⟨M, hM, rfl, hx⟩⟩

/-- **A valid set of constituents is the set of the constituents of its term.** -/
theorem toConstituents_ofConstituents : (ofConstituents γ hk hk' s).toConstituents = s := by
  ext ((W | v) | M)
  · simp
  · simp
  · rw [inr_mem_toConstituents]
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨M', hM', rfl⟩ := mem_ofConstituents_polymers.1 hP
      rwa [marked_ofConstituents hs h hM']
    · exact fun hM ↦ ⟨M.polymer, mem_ofConstituents_polymers.2 ⟨M, hM, rfl⟩,
        marked_ofConstituents hs h hM⟩

/-- **The term of a valid set of constituents is valid.** -/
theorem isValid_ofConstituents : (ofConstituents γ hk hk' s).IsValid Inc R IsOld IsVac := by
  have hm {P} (hP : P ∈ (ofConstituents γ hk hk' s).polymers) :
      ∃ M, .inr M ∈ s ∧ M.polymer = P ∧ (ofConstituents γ hk hk' s).marked P = M := by
    obtain ⟨M, hM, rfl⟩ := mem_ofConstituents_polymers.1 hP
    exact ⟨M, hM, rfl, marked_ofConstituents hs h hM⟩
  have hne {M M' : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}
      (hM : .inr M ∈ s) (hM' : .inr M' ∈ s) (hMM' : M ≠ M') :
      M.polymer ≠ M'.polymer := fun e ↦ hMM' (h.eq_of_polymer_eq hs hM hM' e)
  refine ⟨fun W hW W' hW' hWW' ↦ ?_, ⟨fun v hv ↦ ?_, fun v hv v' hv' hvv' ↦ ?_⟩, fun v hv ↦ ?_,
    fun v hv ↦ ?_, ⟨fun Y hY ↦ ?_, fun Y hY Y' hY' hYY' ↦ ?_⟩, fun Y hY ↦ ?_,
    fun P hP P' hP' hPP' ↦ ?_, fun P hP ↦ ?_, fun Y hY ↦ ?_, fun P hP P' hP' W hW hPW hP'W ↦ ?_,
    fun l hl ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_, fun l hl l' hl' e ↦ ?_,
    fun o ho ↦ ?_, fun o ho ↦ ?_, fun o ho ↦ ?_, fun o ho o' ho' e ↦ ?_⟩
  · simp only [mem_coe, mem_ofConstituents_members] at hW hW'
    exact hs hW hW' fun e ↦ hWW' (Sum.inl_injective (Sum.inl_injective e))
  · exact (h.isValidConstituent_inl_inr (mem_ofConstituents_occurrences.1 hv)).1
  · simp only [mem_coe, mem_ofConstituents_occurrences] at hv hv'
    exact hs hv hv' fun e ↦ hvv' (Sum.inr_injective (Sum.inl_injective e))
  · exact (h.isValidConstituent_inl_inr (mem_ofConstituents_occurrences.1 hv)).2
  · obtain ⟨q, hq, W, hW, hqW⟩ :=
      h.carriersValid.exists_incompatible v (mem_ofConstituents_occurrences.1 hv)
    exact ⟨q, hq, W, mem_ofConstituents_members.2 hW, hqW⟩
  · obtain ⟨M, hM, hYM⟩ := mem_ofConstituents_components.1 hY
    exact (h.isMarked hM).isComponentFamily.1 Y hYM
  · obtain ⟨M, hM, hYM⟩ := mem_ofConstituents_components.1 hY
    obtain ⟨M', hM', hY'M'⟩ := mem_ofConstituents_components.1 hY'
    obtain rfl | hMM' := eq_or_ne M M'
    · exact (h.isMarked hM).isComponentFamily.2 hYM hY'M' hYY'
    · exact (h.isMarked hM).separated (h.isMarked hM') (by_contra fun hd ↦
        hMM' (TermConstituent.eq_of_not_disjoint_polymer hs hM hM' hd)) hYM hY'M'
  · obtain ⟨M, hM, hYM⟩ := mem_ofConstituents_components.1 hY
    exact (h.touchingValid.active M hM Y hYM).imp_right fun ⟨W, hW, hYW⟩ ↦
      ⟨W, mem_ofConstituents_members.2 hW, hYW⟩
  · obtain ⟨M, hM, rfl, -⟩ := hm hP
    obtain ⟨M', hM', rfl, -⟩ := hm hP'
    exact (hs hM hM' fun e ↦ hPP' (by rw [Sum.inr_injective e])).1
  · obtain ⟨M, hM, -, e⟩ := hm hP
    rw [e]
    exact h.isMarked hM
  · obtain ⟨M, hM, hYM⟩ := mem_ofConstituents_components.1 hY
    exact ⟨M.polymer, mem_ofConstituents_polymers.2 ⟨M, hM, rfl⟩,
      (h.isMarked hM).cover_subset hYM⟩
  · obtain ⟨M, hM, rfl, e⟩ := hm hP
    obtain ⟨M', hM', rfl, e'⟩ := hm hP'
    rw [e] at hPW
    rw [e'] at hP'W
    rw [mem_ofConstituents_members] at hW
    rw [h.touchingValid.eq_of_mem_touched M M' hM hM' W
      (h.touchingValid.mem_touched M hM W hW hPW) (h.touchingValid.mem_touched M' hM' W hW hP'W)]
  · obtain ⟨M, hM, e, hl⟩ := mem_ofConstituents_links.1 hl
    exact e ▸ (h.carriersValid.carriesValidly M hM).polymer_mem_of_mem_links _ hl
  · obtain ⟨M, hM, -, hl⟩ := mem_ofConstituents_links.1 hl
    intro P hP
    obtain ⟨M', hM', rfl⟩ := h.exists_mem_of_mem_links M hM _ hl P hP
    exact mem_ofConstituents_polymers.2 ⟨M', hM', rfl⟩
  · obtain ⟨M, hM, -, hl⟩ := mem_ofConstituents_links.1 hl
    exact h.isVac_of_mem_links hM hl
  · obtain ⟨M, hM, -, hl⟩ := mem_ofConstituents_links.1 hl
    exact (h.carriersValid.carriesValidly M hM).notSim_of_mem_links _ hl
  · obtain ⟨M, hM, e₁, h₁⟩ := mem_ofConstituents_links.1 hl
    obtain ⟨M', hM', e₂, h₂⟩ := mem_ofConstituents_links.1 hl'
    obtain rfl : M = M' := by
      by_contra hMM'
      exact disjoint_left.1 (hs hM hM' fun e ↦ hMM' (Sum.inr_injective e)).2.1 h₁ (e ▸ h₂)
    exact Prod.ext (e₁.symm.trans e₂) e
  · obtain ⟨M, hM, -, ho⟩ := mem_ofConstituents_vacuum.1 ho
    exact h.isVac_of_mem_vacuum hM ho
  · obtain ⟨M, hM, e, ho⟩ := mem_ofConstituents_vacuum.1 ho
    exact ⟨mem_ofConstituents_polymers.2 ⟨M, hM, e⟩,
      e ▸ (h.carriersValid.carriesValidly M hM).notSim_of_mem_vacuum _ ho⟩
  · obtain ⟨M, hM, -, ho⟩ := mem_ofConstituents_vacuum.1 ho
    obtain ⟨M₁, M₂, h₁, h₂, h₁₂, hZ₁, hZ₂⟩ := h.exists_ne_of_mem_vacuum M hM _ ho
    exact ⟨_, mem_ofConstituents_polymers.2 ⟨M₁, h₁, rfl⟩, _,
      mem_ofConstituents_polymers.2 ⟨M₂, h₂, rfl⟩, hne h₁ h₂ h₁₂, hZ₁, hZ₂⟩
  · obtain ⟨M, hM, e₁, h₁⟩ := mem_ofConstituents_vacuum.1 ho
    obtain ⟨M', hM', e₂, h₂⟩ := mem_ofConstituents_vacuum.1 ho'
    obtain rfl : M = M' := by
      by_contra hMM'
      exact disjoint_left.1 (hs hM hM' fun e ↦ hMM' (Sum.inr_injective e)).2.2 h₁ (e ▸ h₂)
    exact Prod.ext (e₁.symm.trans e₂) e

omit hs h

/-! ### The bijection `t ↦ 𝔉` and the regrouping -/

variable (Inc R IsOld IsVac) in
/-- **The valid terms are the valid sets of constituents** ([WL] `sec:groups-of-step`): a term goes
to its constituents (`toConstituents`), a set of constituents to its term (`ofConstituents`). -/
def constituentsEquiv :
    {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ≃
      {s : Finset (TermConstituent γ hk hk') //
        (s : Set _).Pairwise (TermConstituent.Admissible R) ∧
          TermConstituent.IsTerm Inc IsOld IsVac s} where
  toFun t := ⟨t.1.toConstituents, t.2.pairwise_admissible, t.2.isTerm⟩
  invFun s := ⟨ofConstituents γ hk hk' s.1, isValid_ofConstituents s.2.1 s.2.2⟩
  left_inv t := Subtype.ext (ofConstituents_toConstituents t.2)
  right_inv s := Subtype.ext (toConstituents_ofConstituents s.2.1 s.2.2)

@[simp] theorem coe_constituentsEquiv_apply
    (t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac}) :
    (constituentsEquiv Inc R IsOld IsVac t : Finset (TermConstituent γ hk hk')) =
      t.1.toConstituents :=
  rfl

@[simp] theorem coe_constituentsEquiv_symm_apply
    (s : {s : Finset (TermConstituent γ hk hk') //
      (s : Set _).Pairwise (TermConstituent.Admissible R) ∧
        TermConstituent.IsTerm Inc IsOld IsVac s}) :
    ((constituentsEquiv Inc R IsOld IsVac).symm s : PreGroupingTerm γ hk hk') =
      ofConstituents γ hk hk' s.1 :=
  rfl

variable [DecidableEq (TermConstituent γ hk hk')]

variable (Inc R IsOld IsVac) in
/-- **The bijection `t ↦ 𝔉` of [WL] `prop:regrouping`**: a valid term goes to the set of its
groups of the step `k + 1` (the merge classes of its constituents), which is a set of pairwise
compatible groups, and every such set is the set of the groups of exactly one term, the union of
their data. -/
noncomputable def groupsEquiv :
    {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ≃
      {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} :=
  (constituentsEquiv Inc R IsOld IsVac).trans
    (TermConstituent.groupFamilyEquiv TermConstituent.isLocalValidity_isTerm)

/-- The groups of a term are the merge classes of its constituents. -/
@[simp] theorem coe_groupsEquiv_apply
    (t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac}) :
    (groupsEquiv Inc R IsOld IsVac t : Finset (Finset (TermConstituent γ hk hk'))) =
      (t.1.toConstituents.mergeClasses
        (TermConstituent.mergeData (hk' := hk') Inc).merging).parts :=
  rfl

/-- The constituents of the term of a set of pairwise compatible groups are the union of their
constituents. -/
@[simp] theorem toConstituents_groupsEquiv_symm_apply
    (𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
      TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉}) :
    ((groupsEquiv Inc R IsOld IsVac).symm 𝔉 : PreGroupingTerm γ hk hk').toConstituents =
      𝔉.1.sup id :=
  congrArg Subtype.val ((constituentsEquiv Inc R IsOld IsVac).apply_symm_apply
    ((TermConstituent.groupFamilyEquiv TermConstituent.isLocalValidity_isTerm).symm 𝔉))

/-- **[WL] `prop:regrouping`, the rearrangement**: if the contributions `F` of the terms (a
function of their constituents) are summable over the valid terms, the sum over the finite sets `𝔉`
of pairwise compatible groups of the step `k + 1` of the contribution of the union of their
constituents converges, to the sum over the terms.  The term `𝔉 = ∅` is the term without
constituents.  It is the reindexing of a sum by the bijection `t ↦ 𝔉` (`groupsEquiv`), in any
topological additive monoid; [WL]'s hypothesis of absolute convergence enters through
`hasSum_regrouping_of_summable_norm`.  That the contribution of a term is the word `w_{k+1}(𝔉)` of
the insertions of its groups, and that the sum over the terms is `⟨F⟩` of `eq:pre-grouping`, are
the other steps of `eq:regrouped`. -/
theorem hasSum_regrouping {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (F : Finset (TermConstituent γ hk hk') → E)
    (hF : Summable fun t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ↦
      F t.1.toConstituents) :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} ↦
          F (𝔉.1.sup id))
      (∑' t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac},
        F t.1.toConstituents) := by
  have h := ((groupsEquiv Inc R IsOld IsVac).symm.hasSum_iff
    (f := fun t ↦ F t.1.toConstituents)).2 hF.hasSum
  simpa only [Function.comp_def, toConstituents_groupsEquiv_symm_apply] using h

/-- **[WL] `prop:regrouping` under its hypothesis of absolute convergence**: [WL] assumes the
convergence of the products of the absolute values of the numerical factors and of the norms of
the tensors of the terms, which bounds the norms of their contributions; under the convergence of
these norms, in a complete normed group, the sum over the sets of pairwise compatible groups
converges to the sum over the terms. -/
theorem hasSum_regrouping_of_summable_norm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (F : Finset (TermConstituent γ hk hk') → E)
    (hF : Summable fun t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ↦
      ‖F t.1.toConstituents‖) :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} ↦
          F (𝔉.1.sup id))
      (∑' t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac},
        F t.1.toConstituents) :=
  hasSum_regrouping F hF.of_norm

/-- **[WL] `prop:regrouping` with the numerical factors distributed over the groups**: if the
factor `f` of the union of a set of pairwise compatible groups is the product of the factors of
the groups, and the products `f · h` are summable over the valid terms, the sum over the sets `𝔉`
of `∏_{𝒢 ∈ 𝔉} f 𝒢 · h (⋃ 𝔉)` converges to the sum over the terms of `f · h`. -/
theorem hasSum_regrouping_mul {K : Type*} [CommSemiring K] [TopologicalSpace K]
    (f h : Finset (TermConstituent γ hk hk') → K)
    (hf : ∀ 𝔉, TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉 →
      f (𝔉.sup id) = ∏ A ∈ 𝔉, f A)
    (hsum : Summable fun t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ↦
      f t.1.toConstituents * h t.1.toConstituents) :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} ↦
          (∏ A ∈ 𝔉.1, f A) * h (𝔉.1.sup id))
      (∑' t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac},
        f t.1.toConstituents * h t.1.toConstituents) := by
  convert hasSum_regrouping (fun s ↦ f s * h s) hsum using 2 with 𝔉
  rw [hf 𝔉.1 𝔉.2]

/-- **[WL] `prop:regrouping` with the numerical factors distributed over the groups, under its
hypothesis of absolute convergence** (`hasSum_regrouping_mul`). -/
theorem hasSum_regrouping_mul_of_summable_norm {K : Type*} [NormedCommRing K] [CompleteSpace K]
    (f h : Finset (TermConstituent γ hk hk') → K)
    (hf : ∀ 𝔉, TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉 →
      f (𝔉.sup id) = ∏ A ∈ 𝔉, f A)
    (hsum : Summable fun t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ↦
      ‖f t.1.toConstituents * h t.1.toConstituents‖) :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} ↦
          (∏ A ∈ 𝔉.1, f A) * h (𝔉.1.sup id))
      (∑' t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac},
        f t.1.toConstituents * h t.1.toConstituents) :=
  hasSum_regrouping_mul f h hf hsum.of_norm

end PreGroupingTerm

end Step

end CoreLean.WilsonLoop
