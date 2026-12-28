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
* `TermConstituent.IsLocalValidity Inc R V`: the validity `V` of the terms is local to their
  groups and gives valid carriers.
* `TermConstituent.groupFamilyEquiv`: the bijection `t ↦ 𝔉` from the valid terms onto these sets.

## Main statements

* `TermConstituent.isCompatibleMergeFamily_and_iff_isGroupFamily`: the families of compatible merge
  classes of valid groups are [WL]'s sets of pairwise compatible groups.
* `TermConstituent.tsum_eq_tsum_isGroupFamily`, `TermConstituent.summable_iff_isGroupFamily`: a sum
  over the valid terms is the sum over the sets of pairwise compatible groups of the value at their
  unions.
* `TermConstituent.tsum_mul_eq_tsum_isGroupFamily`: with a factor multiplicative over the groups,
  the sum over the sets of pairwise compatible groups of the products of the factors of the groups.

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
(`GroupsCompatible`). -/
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
/-- **A validity of the terms local to their groups** ([WL] `prop:regrouping`): the union of a
family of compatible merge classes of the constituents is valid iff each class is (the conditions
of validity which are not pairwise, `T ⊆ 𝔐` for a link and the counts `s(𝒞)`, concern
constituents which the ties keep in one group), and a valid group carries its links, vacuum
occurrences and old occurrences validly. -/
structure IsLocalValidity : Prop where
  /-- A union of compatible merge classes is valid iff each class is. -/
  sup_iff : ∀ 𝔉, Finset.IsCompatibleMergeFamily (mergeData (hk' := hk') Inc).merging
    (Admissible R) 𝔉 → (V (𝔉.sup id) ↔ ∀ A ∈ 𝔉, V A)
  /-- A valid group has valid carriers. -/
  carriersValid : ∀ A, V A → CarriersValid Inc (A : Set (TermConstituent γ hk hk'))

/-- **The bijection `t ↦ 𝔉` of [WL] `prop:regrouping`**: for a validity of the terms local to their
groups, a valid term (a pairwise admissible valid finite set of constituents) goes to the set of
its groups, the merge classes of its constituents, and a set of pairwise compatible groups to the
union of their constituents. -/
noncomputable def groupFamilyEquiv (hV : IsLocalValidity Inc R V) :
    {s : Finset (TermConstituent γ hk hk') // (s : Set _).Pairwise (Admissible R) ∧ V s} ≃
      {𝔉 : Finset (Finset (TermConstituent γ hk hk')) // IsGroupFamily Inc R V 𝔉} :=
  (Finset.compatibleMergeClassesEquivOfLocal _ _ V hV.sup_iff).trans <|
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

/-- **The regrouping of [WL] `eq:regrouped`, with the factors distributed over the groups**: if the
factor `f` of the union of a set of pairwise compatible groups is the product of the factors of
the groups (the numerical factors of a term: `u_λ`, `v_𝒞`, `φ_k(Γ)`, the weights of the choices),
the sum over the valid terms of `f t · h t` is the sum over the sets `𝔉` of pairwise compatible
groups of `∏_{𝒢 ∈ 𝔉} f 𝒢 · h (⋃ 𝔉)`.  The factor `h` is arbitrary: the part of a term which is
not a product over its groups (the word of its insertions). -/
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

end TermConstituent

end Step

end CoreLean.WilsonLoop
