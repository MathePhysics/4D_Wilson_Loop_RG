module

public import CoreLean.WilsonLoop.Proof.GroupCompatibility

/-!
# The regrouping of the terms of the step — [WL] `prop:regrouping`

Inserting the link, vacuum and old-occurrence expansions into `eq:pre-grouping`, [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:groups-of-step`) writes
`⟨F⟩` as a sum over the *terms* `t`, and the proof of `prop:regrouping` rearranges it as a sum over
the finite sets `𝔉` of pairwise compatible groups of the step `k + 1`: "the contribution of a term
`t` is `w_{k+1}(𝔉)` for the set `𝔉` of its groups", and "`t ↦ 𝔉` is a bijection onto the sets of
pairwise compatible groups".

Here a term is a finite set of constituents (`TermConstituent`), pairwise admissible in one term
(`TermConstituent.Admissible`) and valid for a condition `V` of validity of a term which is local
to its groups (the conditions which are not pairwise: `T ⊆ 𝔐` for a link, the counts `s(𝒞)`,
and with them the carriers, `TermConstituent.CarriersValid`).  This file proves the bijection
`t ↦ 𝔉` onto [WL]'s sets of pairwise compatible groups (`TermConstituent.IsGroupFamily`, with
[WL]'s compatibility `TermConstituent.GroupsCompatible`), and the rearrangement of the sums over
the terms which it gives: of any function of the terms, and of a factor multiplicative over the
groups times an arbitrary one, the form of `eq:regrouped` in which the numerical factors of a term
are distributed over its groups.

## Main definitions

* `TermConstituent.IsGroupFamily Inc R V 𝔉`: `𝔉` is a finite set of pairwise disjoint and pairwise
  compatible groups of the step `k + 1`, each merge connected, of pairwise admissible constituents,
  and valid.
* `TermConstituent.IsGroupLocal Inc R V`: the condition `V` on the terms is local to their groups;
  `TermConstituent.IsGroupLocal.and`, `TermConstituent.isGroupLocal_forall_mem`: conjunctions, and
  conditions on every constituent.
* `TermConstituent.IsLocalValidity Inc R V`: the validity `V` of the terms is local to their
  groups and gives valid carriers; `TermConstituent.IsLocalValidity.and`: strengthened by a
  condition local to the groups.
* `TermConstituent.groupFamilyEquiv`: the bijection `t ↦ 𝔉` from the valid terms onto these sets.
* `TermConstituent.IsValidTerm Inc s`: the validity of a term between its constituents (valid
  carriers, nonempty marked polymers, `T ⊆ 𝔐`, `s(𝒞) ≥ 2`).

## Main statements

* `TermConstituent.isCompatibleMergeFamily_and_iff_isGroupFamily`: the families of compatible merge
  classes of valid groups are [WL]'s sets of pairwise compatible groups.
* `TermConstituent.tsum_eq_tsum_isGroupFamily`, `TermConstituent.summable_iff_isGroupFamily`: a sum
  over the valid terms is the sum over the sets of pairwise compatible groups of the value at their
  unions.
* `TermConstituent.tsum_mul_eq_tsum_isGroupFamily`: with a factor multiplicative over the groups,
  the sum over the sets of pairwise compatible groups of the products of the factors of the groups.
* `TermConstituent.isLocalValidity_isValidTerm`: the validity of a term is local to its groups, so
  that the above apply to it.

## Implementation notes

The rearrangement needs no summability: it is the reindexing of an unconditional sum by a
bijection.  [WL]'s hypothesis of absolute convergence is what makes the sum over the terms the
value `⟨F⟩` of `eq:pre-grouping`, through the expansions inserted into it; that step is not part
of this file.

## References

* [WL] `def:groups-of-step`, `prop:regrouping` and its proof, `eq:regrouped`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

section Step

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace TermConstituent

variable (Inc R : TermGroup C γ hk → TermGroup C γ hk → Prop)
  (V : Finset (TermConstituent γ hk hk') → Prop)

/-- **A set of pairwise compatible groups of the step `k + 1`** ([WL] `prop:regrouping`, the sets
`𝔉` of `eq:regrouped`), each given with its constituents: every group is merge connected for the
rule of `def:groups-of-step` (one group of itself), its constituents are pairwise admissible in one
term, and it is valid (`V`); two groups are disjoint and compatible in [WL]'s sense
(`GroupsCompatible`).

Disjointness is not among [WL]'s clauses.  For valid groups (nonempty marked polymers, valid
carriers) and an irreflexive `R` it follows from them: a marked polymer common to two groups, being
nonempty, has its domain incompatible with itself; a common member is not related to itself by
`R`; and a common occurrence vertex is incompatible with a member of its own group, which the
clause on the old occurrences excludes.  For an arbitrary `R` it does not follow, and it is what
makes `t ↦ 𝔉` injective, so it is stated. -/
structure IsGroupFamily (𝔉 : Finset (Finset (TermConstituent γ hk hk'))) : Prop where
  /-- Every group is one group of itself. -/
  isMergeConnected : ∀ A ∈ 𝔉, A.IsMergeConnected (mergeData (hk' := hk') Inc).merging
  /-- The constituents of a group are pairwise admissible in one term. -/
  pairwise_admissible : ∀ A ∈ 𝔉, (A : Set (TermConstituent γ hk hk')).Pairwise (Admissible R)
  /-- Every group is valid. -/
  valid : ∀ A ∈ 𝔉, V A
  /-- Two groups are disjoint and compatible. -/
  pairwise : (𝔉 : Set (Finset (TermConstituent γ hk hk'))).Pairwise fun A B ↦
    Disjoint A B ∧ GroupsCompatible Inc R A B

variable {Inc R V}

/-- The empty set of groups: the term without constituents. -/
@[simp]
theorem isGroupFamily_empty : IsGroupFamily Inc R V ∅ :=
  ⟨by simp, by simp, by simp, by simp⟩

/-- **The families of compatible merge classes of valid groups are [WL]'s sets of pairwise
compatible groups** ([WL] `prop:regrouping`), for a validity which gives valid carriers. -/
theorem isCompatibleMergeFamily_and_iff_isGroupFamily
    (hV : ∀ A, V A → CarriersValid Inc (A : Set (TermConstituent γ hk hk')))
    {𝔉 : Finset (Finset (TermConstituent γ hk hk'))} :
    Finset.IsCompatibleMergeFamily (mergeData (hk' := hk') Inc).merging (Admissible R) 𝔉 ∧
        (∀ A ∈ 𝔉, V A) ↔ IsGroupFamily Inc R V 𝔉 := by
  constructor
  · rintro ⟨h, hv⟩
    obtain ⟨h₁, h₂⟩ := (isCompatibleMergeFamily_iff_groupsCompatible fun A hA ↦ hV A (hv A hA)).1 h
    exact ⟨fun A hA ↦ (h₁ A hA).1, fun A hA ↦ (h₁ A hA).2, hv, h₂⟩
  · intro h
    exact ⟨(isCompatibleMergeFamily_iff_groupsCompatible fun A hA ↦ hV A (h.valid A hA)).2
      ⟨fun A hA ↦ ⟨h.isMergeConnected A hA, h.pairwise_admissible A hA⟩, h.pairwise⟩, h.valid⟩

variable [DecidableEq (TermConstituent γ hk hk')]

variable (Inc R V) in
/-- **A condition on the terms local to their groups** ([WL] `prop:regrouping`): the union of a
family of compatible merge classes of the constituents satisfies `V` iff each class does.  The
conditions of validity which are not pairwise (`T ⊆ 𝔐` for a link, the counts `s(𝒞)`, the touched
members of a marked polymer) are of this kind, because they concern constituents which the ties
keep in one group. -/
def IsGroupLocal : Prop :=
  ∀ 𝔉, Finset.IsCompatibleMergeFamily (mergeData (hk' := hk') Inc).merging (Admissible R) 𝔉 →
    (V (𝔉.sup id) ↔ ∀ A ∈ 𝔉, V A)

/-- **A conjunction of conditions local to the groups is local to the groups.** -/
theorem IsGroupLocal.and {W : Finset (TermConstituent γ hk hk') → Prop}
    (hV : IsGroupLocal Inc R V) (hW : IsGroupLocal Inc R W) :
    IsGroupLocal Inc R fun s ↦ V s ∧ W s := fun 𝔉 h𝔉 ↦ by
  simp only [hV 𝔉 h𝔉, hW 𝔉 h𝔉, ← forall₂_and]

/-- **A condition on every constituent is local to the groups**, and to any family. -/
theorem isGroupLocal_forall_mem (P : TermConstituent γ hk hk' → Prop) :
    IsGroupLocal Inc R fun s ↦ ∀ a ∈ s, P a := fun 𝔉 _ ↦ by
  simp only [mem_sup, id]
  exact ⟨fun h A hA a ha ↦ h a ⟨A, hA, ha⟩, fun h a ⟨A, hA, ha⟩ ↦ h A hA a ha⟩

variable (Inc R V) in
/-- **A validity of the terms local to their groups** ([WL] `prop:regrouping`): it is local to the
groups (`IsGroupLocal`), and a valid group carries its links, vacuum occurrences and old
occurrences validly. -/
structure IsLocalValidity : Prop where
  /-- A union of compatible merge classes is valid iff each class is. -/
  isGroupLocal : IsGroupLocal Inc R V
  /-- A valid group has valid carriers. -/
  carriersValid : ∀ A, V A → CarriersValid Inc (A : Set (TermConstituent γ hk hk'))

/-- **A local validity strengthened by a condition local to the groups** is a local validity. -/
theorem IsLocalValidity.and {W : Finset (TermConstituent γ hk hk') → Prop}
    (hV : IsLocalValidity Inc R V) (hW : IsGroupLocal Inc R W) :
    IsLocalValidity Inc R fun s ↦ V s ∧ W s :=
  ⟨hV.isGroupLocal.and hW, fun A h ↦ hV.carriersValid A h.1⟩

/-- **A local validity is one under every equivalent form.** -/
theorem IsLocalValidity.congr {W : Finset (TermConstituent γ hk hk') → Prop}
    (hV : IsLocalValidity Inc R V) (h : ∀ s, V s ↔ W s) : IsLocalValidity Inc R W := by
  obtain rfl : V = W := funext fun s ↦ propext (h s)
  exact hV

/-- **The bijection `t ↦ 𝔉` of [WL] `prop:regrouping`**: for a validity of the terms local to their
groups, a valid term (a pairwise admissible valid finite set of constituents) goes to the set of
its groups, the merge classes of its constituents, and a set of pairwise compatible groups to the
union of their constituents. -/
noncomputable def groupFamilyEquiv (hV : IsLocalValidity Inc R V) :
    {s : Finset (TermConstituent γ hk hk') // (s : Set _).Pairwise (Admissible R) ∧ V s} ≃
      {𝔉 : Finset (Finset (TermConstituent γ hk hk')) // IsGroupFamily Inc R V 𝔉} :=
  (Finset.compatibleMergeClassesEquivOfLocal _ _ V hV.isGroupLocal).trans <|
    Equiv.subtypeEquivRight fun _ ↦ isCompatibleMergeFamily_and_iff_isGroupFamily hV.carriersValid

variable {hV : IsLocalValidity Inc R V}

/-- The groups of a term are the merge classes of its constituents. -/
@[simp]
theorem coe_groupFamilyEquiv_apply
    (s : {s : Finset (TermConstituent γ hk hk') // (s : Set _).Pairwise (Admissible R) ∧ V s}) :
    (groupFamilyEquiv hV s : Finset (Finset (TermConstituent γ hk hk'))) =
      (s.1.mergeClasses (mergeData (hk' := hk') Inc).merging).parts :=
  rfl

/-- The term of a set of pairwise compatible groups is the union of their constituents. -/
@[simp]
theorem coe_groupFamilyEquiv_symm_apply
    (𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) // IsGroupFamily Inc R V 𝔉}) :
    ((groupFamilyEquiv hV).symm 𝔉 : Finset (TermConstituent γ hk hk')) =
      𝔉.1.sup id :=
  rfl

section Sum

variable {M : Type*} [AddCommMonoid M] [TopologicalSpace M]

/-- **The rearrangement of [WL] `prop:regrouping`**: a sum over the valid terms is the sum over the
sets of pairwise compatible groups of the value at the union of their constituents.  No
summability is needed. -/
theorem tsum_eq_tsum_isGroupFamily
    (hV : IsLocalValidity Inc R V) (F : Finset (TermConstituent γ hk hk') → M) :
    ∑' t : {s : Finset (TermConstituent γ hk hk') // (s : Set _).Pairwise (Admissible R) ∧ V s},
        F t =
      ∑' 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) // IsGroupFamily Inc R V 𝔉},
        F (𝔉.1.sup id) :=
  ((groupFamilyEquiv hV).symm.tsum_eq fun t ↦ F t).symm

/-- The sum over the valid terms converges iff the sum over the sets of pairwise compatible groups
does. -/
theorem summable_iff_isGroupFamily
    (hV : IsLocalValidity Inc R V) (F : Finset (TermConstituent γ hk hk') → M) :
    Summable (fun t : {s : Finset (TermConstituent γ hk hk') //
        (s : Set _).Pairwise (Admissible R) ∧ V s} ↦ F t) ↔
      Summable fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        IsGroupFamily Inc R V 𝔉} ↦ F (𝔉.1.sup id) :=
  ((groupFamilyEquiv hV).symm.summable_iff (f := fun t : {s : Finset (TermConstituent γ hk hk') //
    (s : Set _).Pairwise (Admissible R) ∧ V s} ↦ F t)).symm

variable {K : Type*} [CommSemiring K] [TopologicalSpace K]

/-- **The rearrangement behind [WL] `eq:regrouped`, with the factors distributed over the groups**:
if the factor `f` of the union of a set of pairwise compatible groups is the product of the factors
of the groups (the numerical factors of a term: `u_λ`, `v_𝒞`, `φ_k(Γ)`, the weights of the
choices), the sum over the valid terms of `f t · h t` is the sum over the sets `𝔉` of pairwise
compatible groups of `∏_{𝒢 ∈ 𝔉} f 𝒢 · h (⋃ 𝔉)`.  The factor `h` is arbitrary: the part of a term
which is not a product over its groups (the word of its insertions).  This is the reindexing in the
proof of `prop:regrouping`; that `h (⋃ 𝔉)` is the word `w_{k+1}(𝔉)` of the insertions `Y_𝒢` of the
groups is the remaining step of `eq:regrouped`. -/
theorem tsum_mul_eq_tsum_isGroupFamily
    (hV : IsLocalValidity Inc R V) (f h : Finset (TermConstituent γ hk hk') → K)
    (hf : ∀ 𝔉, IsGroupFamily Inc R V 𝔉 → f (𝔉.sup id) = ∏ A ∈ 𝔉, f A) :
    ∑' t : {s : Finset (TermConstituent γ hk hk') // (s : Set _).Pairwise (Admissible R) ∧ V s},
        f t * h t =
      ∑' 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) // IsGroupFamily Inc R V 𝔉},
        (∏ A ∈ 𝔉.1, f A) * h (𝔉.1.sup id) :=
  (tsum_eq_tsum_isGroupFamily hV fun s ↦ f s * h s).trans <|
    tsum_congr fun 𝔉 ↦ by rw [hf 𝔉.1 𝔉.2]

end Sum

/-! ### The validity of a term -/

/-- **Tied constituents lie in one group**: in a merge family of the constituents, a constituent of
the union which is a constituent of a group, or is tied to one in either order, belongs to that
group. -/
theorem mem_of_tie {𝔉 : Finset (Finset (TermConstituent γ hk hk'))}
    (h𝔉 : Finset.IsMergeFamily (mergeData (hk' := hk') Inc).merging 𝔉) {A : Finset _}
    (hA : A ∈ 𝔉) {a b : TermConstituent γ hk hk'} (ha : a ∈ A) (hb : b ∈ 𝔉.sup id)
    (h : a = b ∨ Tie Inc a b ∨ Tie Inc b a) : b ∈ A := by
  obtain rfl | hab := eq_or_ne a b
  · exact ha
  · exact h𝔉.mem_of_adj hA ha hb <| by
      rw [mergeData_tied, ties_adj]
      exact ⟨hab, h.resolve_left hab⟩

variable (Inc) in
/-- **The validity of a term between its constituents** ([WL] `sec:groups-of-step`): its carriers
are valid (`CarriersValid`: an old cluster is incompatible with a member of the term, a link
`(T, 𝒞)` has its carrier in `T` and a cluster incompatible with every member of `T`, a vacuum
occurrence is incompatible with its carrier), its marked polymers are nonempty
(`prop:marked-polymers`), the set `T` of a link consists of marked polymers of the term ("a
nonempty subset `T ⊂ 𝔐`"), and a vacuum occurrence is incompatible with at least two of them
(`s(𝒞) ≥ 2`, `eq:vacuum-occurrences`).

The conditions of `prop:marked-polymers` and `lem:word-expansion` which concern the groups and
components of the marked polymers (`𝔊(M) ≠ ∅`, the components in `M` and linked, `𝔅(M)` the
members which the components touch, the components active, the sets `𝔊(M)` a partition of the
groups) are not included.  Several of them are relational: the touched members and the activity
refer to the members of the term, and the groups of `lem:word-expansion` are linked through common
touched members, possibly across marked polymers.  They are local to the groups only through the
tie (i) and the compatibility of the marked polymers, which is proved with them
(`TermConstituent.IsTerm`, `TermConstituent.isLocalValidity_isTerm`). -/
structure IsValidTerm (s : Finset (TermConstituent γ hk hk')) : Prop where
  /-- The carriers are valid. -/
  carriersValid : CarriersValid Inc (s : Set (TermConstituent γ hk hk'))
  /-- A marked polymer is nonempty. -/
  polymer_nonempty : ∀ M, .inr M ∈ s → M.polymer.Nonempty
  /-- The set `T` of a link consists of marked polymers of the term. -/
  exists_mem_of_mem_links :
    ∀ M, .inr M ∈ s → ∀ l ∈ M.links, ∀ P ∈ l.1, ∃ M', .inr M' ∈ s ∧ M'.polymer = P
  /-- A vacuum occurrence is incompatible with two distinct marked polymers of the term. -/
  exists_ne_of_mem_vacuum : ∀ M, .inr M ∈ s → ∀ 𝒞 ∈ M.vacuum, ∃ M₁ M₂,
    .inr M₁ ∈ s ∧ .inr M₂ ∈ s ∧ M₁ ≠ M₂ ∧ (∃ Z ∈ 𝒞, PolymerGrid.NotSim Z M₁.polymer) ∧
      ∃ Z ∈ 𝒞, PolymerGrid.NotSim Z M₂.polymer

/-- **A group of a valid term is valid**: what the validity asks of a constituent of a group, the
ties (ii) and (v) keep in that group. -/
theorem IsValidTerm.of_mem {𝔉 : Finset (Finset (TermConstituent γ hk hk'))}
    (h𝔉 : Finset.IsMergeFamily (mergeData (hk' := hk') Inc).merging 𝔉)
    (h : IsValidTerm Inc (𝔉.sup id)) {A : Finset _} (hA : A ∈ 𝔉) : IsValidTerm Inc A := by
  have hsub : A ⊆ 𝔉.sup id := le_sup (f := id) hA
  have hmem {M M'} (hM : .inr M ∈ A) (hM' : .inr M' ∈ 𝔉.sup id) (hc : M.Carries M') :
      (.inr M' : TermConstituent γ hk hk') ∈ A :=
    mem_of_tie h𝔉 hA hM hM' (.inr (.inl (show Tie Inc (.inr M) (.inr M') from .inl hc)))
  refine ⟨⟨fun v hv ↦ ?_, fun M hM ↦ h.carriersValid.carriesValidly M (hsub hM)⟩,
    fun M hM ↦ h.polymer_nonempty M (hsub hM), fun M hM l hl P hP ↦ ?_, fun M hM 𝒞 h𝒞 ↦ ?_⟩
  · obtain ⟨q, hq, W, hW, hqW⟩ := h.carriersValid.exists_incompatible v (hsub hv)
    exact ⟨q, hq, W, mem_of_tie h𝔉 hA hv hW (.inr (.inl ⟨q, hq, hqW⟩)), hqW⟩
  · obtain ⟨M', hM', rfl⟩ := h.exists_mem_of_mem_links M (hsub hM) l hl P hP
    exact ⟨M', hmem hM hM' (.inl ⟨l, hl, hP⟩), rfl⟩
  · obtain ⟨M₁, M₂, h₁, h₂, hne, hZ₁, hZ₂⟩ := h.exists_ne_of_mem_vacuum M (hsub hM) 𝒞 h𝒞
    exact ⟨M₁, M₂, hmem hM h₁ (.inr ⟨𝒞, h𝒞, hZ₁⟩), hmem hM h₂ (.inr ⟨𝒞, h𝒞, hZ₂⟩), hne, hZ₁, hZ₂⟩

omit [DecidableEq κ] in
/-- **The union of valid groups is a valid term.** -/
theorem IsValidTerm.sup {𝔉 : Finset (Finset (TermConstituent γ hk hk'))}
    (h : ∀ A ∈ 𝔉, IsValidTerm Inc A) : IsValidTerm Inc (𝔉.sup id) := by
  have hsub {A : Finset _} (hA : A ∈ 𝔉) : A ⊆ 𝔉.sup id := le_sup (f := id) hA
  have hex {a : TermConstituent γ hk hk'} (ha : a ∈ 𝔉.sup id) : ∃ A ∈ 𝔉, a ∈ A := by
    simpa using mem_sup.1 ha
  refine ⟨⟨fun v hv ↦ ?_, fun M hM ↦ ?_⟩, fun M hM ↦ ?_, fun M hM l hl P hP ↦ ?_,
    fun M hM 𝒞 h𝒞 ↦ ?_⟩ <;> obtain ⟨A, hA, ha⟩ := hex (mem_coe.1 ‹_›)
  · obtain ⟨q, hq, W, hW, hqW⟩ := (h A hA).carriersValid.exists_incompatible v ha
    exact ⟨q, hq, W, hsub hA hW, hqW⟩
  · exact (h A hA).carriersValid.carriesValidly M ha
  · exact (h A hA).polymer_nonempty M ha
  · obtain ⟨M', hM', e⟩ := (h A hA).exists_mem_of_mem_links M ha l hl P hP
    exact ⟨M', hsub hA hM', e⟩
  · obtain ⟨M₁, M₂, h₁, h₂, hne, hZ⟩ := (h A hA).exists_ne_of_mem_vacuum M ha 𝒞 h𝒞
    exact ⟨M₁, M₂, hsub hA h₁, hsub hA h₂, hne, hZ⟩

/-- **The validity of a term is local to its groups** ([WL] `prop:regrouping`: "the number `s(𝒞)`
of a vacuum occurrence, and with it the marked polymer which carries it, is the same in `t` as in
its group"), so that `t ↦ 𝔉` restricts to the valid terms (`groupFamilyEquiv`). -/
theorem isLocalValidity_isValidTerm : IsLocalValidity Inc R (IsValidTerm Inc) where
  isGroupLocal _ h𝔉 := ⟨fun h _ hA ↦ h.of_mem h𝔉.isMergeFamily hA, IsValidTerm.sup⟩
  carriersValid _ h := h.carriersValid

end TermConstituent

end Step

end CoreLean.WilsonLoop
