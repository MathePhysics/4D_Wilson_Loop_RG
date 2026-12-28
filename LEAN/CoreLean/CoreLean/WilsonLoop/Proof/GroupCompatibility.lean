module

public import CoreLean.WilsonLoop.Proof.TermConstituents

/-!
# The compatibility of the groups of the step — [WL] `def:groups-of-step`, `prop:regrouping`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `def:groups-of-step`) calls
two groups of the step `k + 1`, each given with its constituents, links and occurrences,
*compatible* if their arc sets are disjoint, the domain of every marked polymer of the one is
compatible with the domain of every constituent of the other, the members of the one are compatible
with those of the other as groups of the step `k`, no vacuum occurrence of the one is incompatible
with a marked polymer of the other, and no group of an old occurrence of the one is incompatible
with a member of the other.  The proof of `prop:regrouping` shows that `t ↦ 𝔉` is a bijection
from the terms onto the sets of pairwise compatible groups: the groups of a term are compatible,
and the groups of the union of compatible groups are those groups.

The bijection itself is the general one between the pairwise admissible finite sets of
constituents and the families of compatible merge classes (`Finset.compatibleMergeClassesEquiv`,
for the merging rule `TermConstituent.mergeData` and the admissibility of two constituents in one
term, `TermConstituent.Admissible`).  This file shows that its notion of compatible groups is
[WL]'s: two disjoint groups whose links, vacuum occurrences and old occurrences are carried
validly are compatible in [WL]'s sense iff they are not merged and their constituents are
admissible together (`TermConstituent.groupsCompatible_iff`).

## Main definitions

* `TermConstituent.Admissible R`: two constituents may lie in one term (members related by `R`,
  occurrence vertices with distinct clusters, marked polymers compatible and without a common link
  or vacuum occurrence).
* `TermConstituent.Separated Inc R a b`: the clauses of [WL]'s compatibility of groups between a
  constituent `a` of the one group and a constituent `b` of the other.
* `TermConstituent.GroupsCompatible Inc R A B`: [WL]'s compatibility of two groups.
* `MarkedConstituent.CarriesValidly M`, `TermConstituent.CarriersValid Inc A`: the links and the
  vacuum occurrences of a marked polymer, and the old occurrences of a group, are carried as a term
  requires.

## Main statements

* `TermConstituent.not_tie_of_separated`, `TermConstituent.separated_of_not_tie`: the clauses of
  [WL]'s compatibility exclude the ties (i)–(v), and conversely with the admissibility.
* `TermConstituent.groupsCompatible_iff`: [WL]'s compatibility of two disjoint groups with valid
  carriers is the condition between two members of a family of compatible merge classes: not
  merged, and admissible across.
* `TermConstituent.isCompatibleMergeFamily_iff`: the families of compatible merge classes of the
  constituents are the families of merge-connected, admissible groups which are pairwise disjoint
  and compatible in [WL]'s sense.

## Implementation notes

* **Touching.**  [WL] derives from the compatibility of the domains that no member of the one group
  is touched by a component of a marked polymer of the other (tie (i)): the component lies in the
  polymer, which then meets the dependence set of the member in an open set.  Here a component
  touches a member if it meets the cubes which meet the neighbourhood of radius `1` of its
  dependence set (`MarkedConstituent.TouchesSites`), a reading which enlarges [WL]'s by one and is
  not implied by the compatibility of the domains; the condition is therefore one of the clauses of
  `Separated`.
* **The members across** are related by an arbitrary relation `R`: [WL]'s compatibility as groups of
  the step `k`, or, as for the members of a family, compatibility with disjoint intervals.

## References

* [WL] `def:groups-of-step` and the remarks after it, `prop:regrouping` and its proof.
-/

@[expose] public section

open Finset

namespace CoreLean

/-! ### Incompatible unions of cubes -/

namespace PolymerGrid

variable {N : ℕ} {X X' Y Y' : Finset (Cube N)}

/-- **Incompatibility grows with the sets.** -/
theorem NotSim.mono (h : NotSim X X') (hX : X ⊆ Y) (hX' : X' ⊆ Y') : NotSim Y Y' :=
  let ⟨c, hc, c', hc', h⟩ := h
  ⟨c, hX hc, c', hX' hc', h⟩

/-- **Incompatibility is symmetric.** -/
theorem notSim_comm : NotSim X X' ↔ NotSim X' X := by
  have h {X X' : Finset (Cube N)} : NotSim X X' → NotSim X' X := fun ⟨c, hc, c', hc', h⟩ ↦
    ⟨c', hc', c, hc, h.elim (fun e ↦ .inl e.symm) fun h ↦ .inr h.symm⟩
  exact ⟨h, h⟩

/-- **A union is incompatible with a set iff one of its parts is.** -/
theorem notSim_union_left : NotSim (X ∪ Y) X' ↔ NotSim X X' ∨ NotSim Y X' := by
  simp only [NotSim, mem_union, or_and_right, exists_or]

/-- **A set is incompatible with a union iff it is incompatible with one of its parts.** -/
theorem notSim_union_right : NotSim X (Y ∪ Y') ↔ NotSim X Y ∨ NotSim X Y' := by
  rw [notSim_comm, notSim_union_left, notSim_comm, notSim_comm (X := Y')]

/-- **A union of a family is incompatible with a set iff one of its members is.** -/
theorem notSim_sup_left {ι : Type*} {s : Finset ι} {f : ι → Finset (Cube N)} :
    NotSim (s.sup f) X' ↔ ∃ i ∈ s, NotSim (f i) X' := by
  simp only [NotSim, mem_sup]
  constructor
  · rintro ⟨c, ⟨i, hi, hc⟩, h⟩
    exact ⟨i, hi, c, hc, h⟩
  · rintro ⟨i, hi, c, hc, h⟩
    exact ⟨c, ⟨i, hi, hc⟩, h⟩

/-- **A set is incompatible with the union of a family iff it is incompatible with one of its
members.** -/
theorem notSim_sup_right {ι : Type*} {s : Finset ι} {f : ι → Finset (Cube N)} :
    NotSim X (s.sup f) ↔ ∃ i ∈ s, NotSim X (f i) := by
  rw [notSim_comm, notSim_sup_left]
  simp only [notSim_comm (X' := X)]

end PolymerGrid

namespace WilsonLoop

open PolymerGrid

/-! ### The carriers of a group -/

namespace MarkedConstituent

variable {n : ℕ} {g G : CubeGrid n} {Q : Type*} (M M' : MarkedConstituent g G Q)

/-- **A marked polymer carries its links and vacuum occurrences validly** ([WL]
`sec:groups-of-step`): a link `(T, 𝒞)` which it carries has it in `T` and a cluster `𝒞` which is
incompatible with every member of `T`; a vacuum occurrence which it carries is incompatible with
it. -/
structure CarriesValidly : Prop where
  /-- The carrier of a link belongs to its set `T`. -/
  polymer_mem_of_mem_links : ∀ l ∈ M.links, M.polymer ∈ l.1
  /-- The cluster of a link is incompatible with every member of its set `T`. -/
  notSim_of_mem_links : ∀ l ∈ M.links, ∀ P ∈ l.1, ∃ Z ∈ l.2, NotSim Z P
  /-- A vacuum occurrence is incompatible with its carrier. -/
  notSim_of_mem_vacuum : ∀ 𝒞 ∈ M.vacuum, ∃ Z ∈ 𝒞, NotSim Z M.polymer

/-- A polymer of the cluster of a carried link lies in the domain. -/
theorem subset_domain_of_mem_links {l : Finset (Finset G.Idx) × Multiset (Finset G.Idx)}
    (hl : l ∈ M.links) {Z : Finset G.Idx} (hZ : Z ∈ l.2) : Z ⊆ M.domain :=
  (Multiset.le_sup hZ).trans (M.sup_subset_domain hl)

/-- **The domains of two marked polymers are incompatible iff** their polymers are, or a link of
the one is incompatible with the polymer of the other, or two of their links are incompatible. -/
theorem notSim_domain_iff :
    NotSim M.domain M'.domain ↔ NotSim M.polymer M'.polymer ∨ M.LinkMeets M' ∨ M'.LinkMeets M := by
  simp only [domain, LinkMeets, notSim_union_left, notSim_union_right, notSim_sup_left,
    notSim_sup_right]
  constructor
  · rintro ((h | ⟨l, hl, h⟩) | ⟨l', hl', h | ⟨l, hl, h⟩⟩)
    · exact .inl h
    · exact .inr (.inl ⟨l, hl, .inl h⟩)
    · exact .inr (.inr ⟨l', hl', .inl (notSim_comm.1 h)⟩)
    · exact .inr (.inl ⟨l, hl, .inr ⟨l', hl', h⟩⟩)
  · rintro (h | ⟨l, hl, h | ⟨l', hl', h⟩⟩ | ⟨l', hl', h | ⟨l, hl, h⟩⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr ⟨l, hl, h⟩)
    · exact .inr ⟨l', hl', .inr ⟨l, hl, h⟩⟩
    · exact .inr ⟨l', hl', .inl (notSim_comm.1 h)⟩
    · exact .inr ⟨l', hl', .inr ⟨l, hl, notSim_comm.1 h⟩⟩

end MarkedConstituent

section Step

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace TermConstituent

variable (Inc R : TermGroup C γ hk → TermGroup C γ hk → Prop)

/-- **The admissibility of two constituents in one term** ([WL] `prop:regrouping`): two members
are related by `R` and two occurrence vertices have distinct clusters (`OccurrenceAdmissible`); two
marked polymers are compatible ("the marked polymers of `𝔐` are pairwise compatible") and carry no
common link and no common vacuum occurrence (a link or a vacuum occurrence of a term has one
carrier); a member or an occurrence vertex and a marked polymer are admissible together. -/
def Admissible : TermConstituent γ hk hk' → TermConstituent γ hk hk' → Prop
  | .inl a, .inl b => OccurrenceAdmissible R a b
  | .inr M, .inr M' =>
    ¬NotSim M.polymer M'.polymer ∧ Disjoint M.links M'.links ∧ Disjoint M.vacuum M'.vacuum
  | _, _ => True

/-- **The clauses of [WL]'s compatibility of groups between two constituents** ([WL]
`def:groups-of-step`), for a constituent `a` of the one group and `b` of the other:
* a marked polymer `M` and a member `W`: the domain of `M` is compatible with the dependence set of
  `W`, and no component of `M` touches `W` (see the implementation notes);
* a marked polymer and an occurrence vertex: the domain of `M` is compatible with the dependence
  sets of the groups of the cluster;
* two marked polymers: their domains are compatible, and no vacuum occurrence of the first is
  incompatible with the second;
* two members: they are related by `R` ("compatible, as groups of the step `k`");
* an occurrence vertex and a member: no group of the cluster is incompatible with the member (for
  `Inc`).
Two occurrence vertices, and a member and a marked polymer or an occurrence vertex in this order,
are not constrained ("Two old occurrences of different groups are thus not required to be
compatible with each other"). -/
def Separated : TermConstituent γ hk hk' → TermConstituent γ hk hk' → Prop
  | .inr M, .inl (.inl W) => ¬M.DomainMeetsSites W.body ∧ ¬M.TouchesSites W.body
  | .inr M, .inl (.inr v) => ∀ q ∈ v.1, ¬M.DomainMeetsSites q.body
  | .inr M, .inr M' =>
    ¬NotSim M.domain M'.domain ∧ ∀ 𝒞 ∈ M.vacuum, ∀ Z ∈ 𝒞, ¬NotSim Z M'.polymer
  | .inl (.inl W), .inl (.inl W') => R W W'
  | .inl (.inr v), .inl (.inl W) => ∀ q ∈ v.1, ¬Inc q W
  | _, _ => True

/-- **[WL]'s compatibility of two groups of the step `k + 1`** ([WL] `def:groups-of-step`): their
arc sets (`ArcMergeData.arcSet` for `mergeData`) are disjoint, and the clauses of `Separated` hold
between every constituent of the one and every constituent of the other, in both orders. -/
def GroupsCompatible (A B : Set (TermConstituent γ hk hk')) : Prop :=
  Disjoint ((mergeData (hk' := hk') Inc).arcSet A) ((mergeData Inc).arcSet B) ∧
    ∀ a ∈ A, ∀ b ∈ B, Separated Inc R a b ∧ Separated Inc R b a

variable {Inc R}

theorem GroupsCompatible.symm {A B : Set (TermConstituent γ hk hk')}
    (h : GroupsCompatible Inc R A B) : GroupsCompatible Inc R B A :=
  ⟨h.1.symm, fun b hb a ha ↦ (h.2 a ha b hb).symm⟩

variable (Inc) in
/-- **The carriers of a group are valid** ([WL] `sec:groups-of-step`): every occurrence vertex of
`A` has a group incompatible (for `Inc`) with a member of `A`, and every marked polymer of `A`
carries its links and vacuum occurrences validly.  These conditions of validity of a term are local
to its groups, as the ties (ii) and (v) keep the carriers with what they carry. -/
structure CarriersValid (A : Set (TermConstituent γ hk hk')) : Prop where
  /-- An occurrence vertex is incompatible with a member of the group. -/
  exists_incompatible : ∀ v, .inl (.inr v) ∈ A → ∃ q ∈ v.1, ∃ W, .inl (.inl W) ∈ A ∧ Inc q W
  /-- A marked polymer carries its links and vacuum occurrences validly. -/
  carriesValidly : ∀ M, .inr M ∈ A → MarkedConstituent.CarriesValidly M

/-- **Separated constituents are not tied**, the first carrying its links validly. -/
theorem not_tie_of_separated {a b : TermConstituent γ hk hk'}
    (ha : ∀ M, a = .inr M → M.CarriesValidly) (h : Separated Inc R a b) : ¬Tie Inc a b := by
  intro ht
  rcases a with ((W | v) | M) <;> rcases b with ((W' | v') | M') <;>
    simp only [Tie] at ht <;> simp only [Separated] at h
  · obtain ⟨q, hq, hqW⟩ := ht
    exact h q hq hqW
  · rcases ht with hT | hD
    exacts [h.2 hT, h.1 hD]
  · obtain ⟨q, hq, hD⟩ := ht
    exact h q hq hD
  · have hM := ha M rfl
    rcases ht with (⟨l, hl, hP⟩ | ⟨𝒞, h𝒞, Z, hZ, hZM⟩) | hL
    · obtain ⟨Z, hZ, hZP⟩ := hM.notSim_of_mem_links l hl _ hP
      exact h.1 (hZP.mono (M.subset_domain_of_mem_links hl hZ) M'.polymer_subset_domain)
    · exact h.2 𝒞 h𝒞 Z hZ hZM
    · exact h.1 ((M.notSim_domain_iff M').2 (.inr (.inl hL)))

/-- **Constituents which are neither tied nor inadmissible are separated.** -/
theorem separated_of_not_tie {a b : TermConstituent γ hk hk'} (hab : ¬Tie Inc a b)
    (hba : ¬Tie Inc b a) (h : Admissible R a b) : Separated Inc R a b := by
  rcases a with ((W | v) | M) <;> rcases b with ((W' | v') | M') <;>
    simp only [Separated, Tie, Admissible, OccurrenceAdmissible, not_or, not_exists,
      not_and] at hab hba h ⊢
  · exact h
  · exact hab
  · exact ⟨hab.2, hab.1⟩
  · exact hab
  · refine ⟨fun hD ↦ ?_, fun 𝒞 h𝒞 Z hZ hZM ↦ hab.1 (.inr ⟨𝒞, h𝒞, Z, hZ, hZM⟩)⟩
    rcases (M.notSim_domain_iff M').1 hD with hP | hL | hL
    exacts [h.1 hP, hab.2 hL, hba.2 hL]

variable {A B : Set (TermConstituent γ hk hk')}

/-- **The constituents of compatible groups with valid carriers are admissible together**: the
domains of their marked polymers are compatible, so a link or a vacuum occurrence is not carried
twice, and an old cluster of the one is incompatible with no member of the other, while one of the
other is incompatible with a member of its own group, so that the clusters differ. -/
theorem admissible_of_groupsCompatible (hB : CarriersValid Inc B) (hA : CarriersValid Inc A)
    (h : GroupsCompatible Inc R A B) {a b : TermConstituent γ hk hk'} (ha : a ∈ A) (hb : b ∈ B) :
    Admissible R a b := by
  have hs := h.2 a ha b hb
  rcases a with ((W | v) | M) <;> rcases b with ((W' | v') | M') <;>
    simp only [Admissible, OccurrenceAdmissible] <;> simp only [Separated] at hs
  · exact hs.1
  · rintro hvv'
    obtain ⟨q, hq, W, hW, hqW⟩ := hB.exists_incompatible v' hb
    exact (h.2 _ ha _ hW).1 q (hvv' ▸ hq) hqW
  · have hM := hA.carriesValidly M ha
    have hM' := hB.carriesValidly M' hb
    refine ⟨fun hP ↦ hs.1.1 (hP.mono M.polymer_subset_domain M'.polymer_subset_domain),
      Finset.disjoint_left.2 fun l hl hl' ↦ ?_, Finset.disjoint_left.2 fun 𝒞 h𝒞 h𝒞' ↦ ?_⟩
    · obtain ⟨Z, hZ, hZM⟩ :=
        hM'.notSim_of_mem_links l hl' _ (hM.polymer_mem_of_mem_links l hl)
      exact hs.2.1 (hZM.mono (M'.subset_domain_of_mem_links hl' hZ) M.polymer_subset_domain)
    · obtain ⟨Z, hZ, hZM'⟩ := hM'.notSim_of_mem_vacuum 𝒞 h𝒞'
      exact hs.1.2 𝒞 h𝒞 Z hZ hZM'

/-- **[WL]'s compatibility of groups is the condition between two members of a family of
compatible merge classes** ([WL] `prop:regrouping`, the bijection `t ↦ 𝔉`): two disjoint groups
whose carriers are valid are compatible iff they are not merged (no tie across, disjoint arc sets)
and their constituents are admissible together.  The groups of a term are therefore compatible,
and the groups of the union of compatible groups are those groups. -/
theorem groupsCompatible_iff (hAB : Disjoint A B) (hA : CarriersValid Inc A)
    (hB : CarriersValid Inc B) :
    GroupsCompatible Inc R A B ↔ ¬(mergeData (hk' := hk') Inc).merging A B ∧
      ∀ a ∈ A, ∀ b ∈ B, Admissible R a b ∧ Admissible R b a := by
  constructor
  · intro h
    refine ⟨?_, fun a ha b hb ↦ ⟨admissible_of_groupsCompatible hB hA h ha hb,
      admissible_of_groupsCompatible hA hB h.symm hb ha⟩⟩
    rw [ArcMergeData.merging_apply, not_or, not_not]
    refine ⟨?_, h.1⟩
    rintro ⟨a, ha, b, hb, hadj⟩
    rcases ((ties_adj Inc).1 hadj).2 with hab | hba
    · exact not_tie_of_separated (fun M hM ↦ hA.carriesValidly M (hM ▸ ha)) (h.2 a ha b hb).1 hab
    · exact not_tie_of_separated (fun M hM ↦ hB.carriesValidly M (hM ▸ hb)) (h.2 a ha b hb).2 hba
  · rintro ⟨hm, hadm⟩
    rw [ArcMergeData.merging_apply, not_or, not_not] at hm
    refine ⟨hm.2, fun a ha b hb ↦ ?_⟩
    have hne : a ≠ b := fun e ↦ Set.disjoint_left.1 hAB ha (e ▸ hb)
    have hab : ¬Tie Inc a b := fun t ↦ hm.1 ⟨a, ha, b, hb, (ties_adj Inc).2 ⟨hne, .inl t⟩⟩
    have hba : ¬Tie Inc b a := fun t ↦ hm.1 ⟨a, ha, b, hb, (ties_adj Inc).2 ⟨hne, .inr t⟩⟩
    exact ⟨separated_of_not_tie hab hba (hadm a ha b hb).1,
      separated_of_not_tie hba hab (hadm a ha b hb).2⟩

/-- **The families of compatible groups of the step `k + 1`** ([WL] `prop:regrouping`): for groups
with valid carriers, the families of compatible merge classes of the constituents (for the rule
`mergeData` and the admissibility in one term) are the families of merge-connected groups of
admissible constituents which are pairwise disjoint and compatible in [WL]'s sense. -/
theorem isCompatibleMergeFamily_iff {𝔉 : Finset (Finset (TermConstituent γ hk hk'))}
    (h𝔉 : ∀ A ∈ 𝔉, CarriersValid Inc (A : Set (TermConstituent γ hk hk'))) :
    Finset.IsCompatibleMergeFamily (mergeData (hk' := hk') Inc).merging (Admissible R) 𝔉 ↔
      (∀ A ∈ 𝔉, A.IsMergeConnected (mergeData (hk' := hk') Inc).merging ∧
        (A : Set (TermConstituent γ hk hk')).Pairwise (Admissible R)) ∧
      (𝔉 : Set (Finset (TermConstituent γ hk hk'))).Pairwise fun A B ↦
        Disjoint A B ∧ GroupsCompatible Inc R A B := by
  constructor
  · intro h
    refine ⟨fun A hA ↦ ⟨h.isMergeConnected A hA, h.pairwise_mem A hA⟩,
      fun A hA B hB hne ↦ ⟨(h.pairwise hA hB hne).1, ?_⟩⟩
    obtain ⟨hd, hm, hadm⟩ := h.pairwise hA hB hne
    refine (groupsCompatible_iff (Finset.disjoint_coe.2 hd) (h𝔉 A hA) (h𝔉 B hB)).2
      ⟨hm, fun a ha b hb ↦ ⟨hadm a ha b hb, (h.pairwise hB hA hne.symm).2.2 b hb a ha⟩⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun A hA ↦ (h₁ A hA).1, fun A hA ↦ (h₁ A hA).2, fun A hA B hB hne ↦ ?_⟩
    obtain ⟨hd, hc⟩ := h₂ hA hB hne
    obtain ⟨hm, hadm⟩ :=
      (groupsCompatible_iff (Finset.disjoint_coe.2 hd) (h𝔉 A hA) (h𝔉 B hB)).1 hc
    exact ⟨hd, hm, fun a ha b hb ↦ (hadm a ha b hb).1⟩

end TermConstituent

end Step

end WilsonLoop

end CoreLean
