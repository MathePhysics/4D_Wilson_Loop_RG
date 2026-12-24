module

public import CoreLean.WilsonLoop.Core.FamilyInsertions

@[expose] public section

/-!
# The expansion of the word of a family in the localisation parameters, at its factors

[WL] `lem:word-expansion` at the factors of a family `𝔅` of arcs.  The word `w(𝔅)` of `𝔅` ([WL]
`sec:dressed-loops`(c), `IsArcFamily.word`) is the word of the collapsed loops at the transports
`1` between their places and at the factors of `𝔅` (`IsArcFamily.familyLoopsWord_one_factorTensor`):
the transports
`u_c(b)` along the free bonds `b` and the insertions `Y_W ∈ ⨂_{I ∈ 𝓘(W)} 𝒜_I` of the members.  When
these depend on the localisation parameters `s` of the components of cubes of a grid `π_k`, the
transport along a bond `b` on the components which touch a set `bc b` of cubes (in [WL] the cube in
which the bond lies) and the insertion of a member on those which touch its dependence set
`X^+_W`, and analytically on a polydisc of radius `r > 1`, the factors of the collapsed word are
local analytic factors (`IsArcFamily.dependsOnTouching_factorTensor`,
`IsArcFamily.analyticOnNhd_factorTensor`), and the abstract expansion
`familyLoopsWord_apply_one_eq_sum` applies: [WL]'s word of `𝔅` at `s = 1` is `Σ_𝔜 w(𝔅, 𝔜)`
(`IsArcFamily.word_one_eq_sum`), the sum over the active families of components
(`CubeGrid.activeFamilies`) of the terms `w(𝔅, 𝔜)` (`IsArcFamily.expansionTerm`).  The term of
`𝔜 = ∅` is [WL]'s word of `𝔅` at the base point `s = 0` (`IsArcFamily.expansionTerm_empty`), for
`𝔅 = ∅` the product of the leading words (`IsArcFamily.expansionTerm_empty_eq_prod`).

## Main definitions

* `CoreLean.WilsonLoop.CubeGrid.activeFamilies`: the families `𝔜` of the sum, connected, pairwise
  separated and meeting the cubes of a factor; for the cube in which each bond lies, [WL]'s
  families active for `𝔅` (`CubeGrid.mem_activeFamilies_singleton_iff`).
* `CoreLean.WilsonLoop.IsArcFamily.groupTensor`: [WL]'s tensor `Y_G` of a group.
* `CoreLean.WilsonLoop.IsArcFamily.expansionTerm`: [WL]'s term `w(𝔅, 𝔜)`, the word formed from
  the tensors `Y_G` (`IsArcFamily.expansionTerm_eq_glue`).

## Main statements

* `CoreLean.WilsonLoop.IsArcFamily.dependsOnTouching_factorTensor`,
  `CoreLean.WilsonLoop.IsArcFamily.analyticOnNhd_factorTensor`: the factors of the collapsed word
  are local analytic factors.
* `CoreLean.WilsonLoop.IsArcFamily.word_one_eq_sum`: [WL] `eq:word-expansion` for the word of a
  family.
* `CoreLean.WilsonLoop.IsArcFamily.expansionTerm_empty`: its term of `𝔜 = ∅` is the word of the
  family at the base point; `CoreLean.WilsonLoop.IsArcFamily.expansionTerm_empty_eq_prod`: for the
  empty family, the product of the leading words;
  `CoreLean.WilsonLoop.IsArcFamily.paramExp_expansionTerm_empty`,
  `CoreLean.WilsonLoop.IsArcFamily.paramExp_expansionTerm_empty_eq_prod`: the same for any graph
  of the components and any sets of the factors.
* `CoreLean.WilsonLoop.CubeGrid.activeFamilies_congr`,
  `CoreLean.WilsonLoop.IsArcFamily.expansionTerm_congr_dep`: the range and the terms read the
  dependence sets of the members only; `CoreLean.WilsonLoop.IsArcFamily.expansionTerm_empty_family`:
  for the empty family the terms read neither the dependence sets nor the insertions.
* `CoreLean.WilsonLoop.CubeGrid.mem_activeFamilies_iff`: the families of the sum in the terms of
  [WL]'s dependence sets; `CoreLean.WilsonLoop.CubeGrid.mem_activeFamilies_singleton_iff`: for the
  single cube in which each bond lies, [WL]'s range.

## Implementation notes

* The transports `u s c b` are given at every bond `b`, for the sequence `c` (in [WL],
  `π_c(U(b))` at the configuration `e^{iηH(s, B')} U_{k+1}`); the hypotheses bear on the bonds of
  the loops only.  The localisation hypotheses are those of `familyLoopsWord_apply_one_eq_sum`,
  stated on the transports and the insertions instead of on the factors.
* The sum runs over the families `𝔜` of components which meet the cubes of a factor; with the
  dependence sets of [WL] these are the components which meet the cubes `bc b` of a fine bond `b`
  of a loop or touch a member (`CubeGrid.mem_activeFamilies_iff`).  The sets `bc b` are a
  parameter, fixed by the locality of the transports.  For transports at a field with [WL]'s
  locality (b), which read at a bond the component containing the bond, `bc b` is the single cube
  in which the bond lies (the cube of the initial site of the positive bond carrying it), and the
  range is [WL]'s: the components which contain a fine bond of a loop or touch a member.  For
  transports which may read every cube meeting their closed bond, `bc b` is `CubeGrid.bondCubes b`
  and the range is larger.
* The term `w(𝔅, 𝔜)` is defined for every family `𝔜`, through the union `⋃𝔜`; it is [WL]'s
  term on the families of the sum.  Its tensors `Y_G` may differ from [WL]'s (a block holds
  every factor whose set meets the group, `ParamExp.groupTensor`), the term being the same.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:localisation-expansion`,
  `lem:word-expansion`, `eq:word-expansion`; Section `sec:dressed-loops`(b), (c).
-/

open Finset Metric PiTensorProduct SimpleGraph ContinuousMultilinearMap.PartitionSplitting

open scoped TensorProduct

namespace CoreLean.WilsonLoop

open CyclicArc

variable {n : ℕ} [NeZero n] (g : CubeGrid n) {κ : Type*} [Fintype κ] [DecidableEq κ]
  {γ : κ → List (Bond n)} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra ℂ (𝒜 c)]
  [∀ c, FiniteDimensional ℂ (𝒜 c)] {Q : Type*} {ints : Q → Finset (Σ c, CyclicArc (γ c).length)}
  {𝔅 : Finset Q} (bc : Bond n → Finset g.Idx) (dep : Q → Finset (Site n))

omit [∀ c, FiniteDimensional ℂ (𝒜 c)] in
/-- **The factors of the word of a family are local** ([WL] `sec:localisation-expansion`, the
remark after `eq:parameter-expansion`: "a factor of the word therefore has its value at `U_{k+1}`
unless the interior of a component meets the set on which it depends: for a transport, the bonds
of its arc, and for the insertion of a member `W`, the dependence set `X^+_W`"): if the transport
along each bond `b` of a loop depends only on the components touching the cubes `bc b`, and the
insertion of each member only on the components touching the cubes which meet its dependence set,
then each factor of the collapsed word depends only on the components touching its cubes
(`CubeGrid.familyFactorCubes`). -/
theorem IsArcFamily.dependsOnTouching_factorTensor (h : IsArcFamily ints 𝔅)
    {u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c}
    {Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1}
    (hu : ∀ c (j : Fin (γ c).length), ParamExp.DependsOnTouching (wallGraph (ZMod g.num))
      (bc ((γ c).get j)) fun s ↦ u s c ((γ c).get j))
    (hY : ∀ W : 𝔅, ParamExp.DependsOnTouching (wallGraph (ZMod g.num)) (g.meeting (dep W))
      fun s ↦ Y s W)
    (a : familyFactors ints 𝔅) :
    ParamExp.DependsOnTouching (wallGraph (ZMod g.num)) (g.familyFactorCubes γ bc dep a)
      fun s ↦ h.factorTensor (u s) (Y s) a := by
  obtain ⟨x | W, ha⟩ := a
  · simp only [h.factorTensor_inl]
    have hD := ParamExp.DependsOnTouching.comp (fun i : familyFactorPlaces ints 𝔅 (.inl x) ↦
      hu i.1.1 (heads (𝔅.biUnion ints) i.1.1)[i.1.2]) (PiTensorProduct.tprod ℂ)
    refine hD.mono (biUnion_subset.2 fun ⟨i, hi⟩ _ ↦ ?_)
    obtain rfl := mem_familyFactorPlaces_inl.1 hi
    exact subset_rfl
  · intro S p hp
    exact congrArg (h.collapsedInsertion ℂ 𝒜 (inr_mem_familyFactors.1 ha))
      (hY ⟨W, inr_mem_familyFactors.1 ha⟩ S p hp)

/-- **The factors of the word of a family are analytic** where the transports along the bonds of
the loops and the insertions are ([WL] `sec:localisation-expansion`, "The domain of the factors":
for `|s(Δ)| ≤ e^{κ₁}` the configuration `e^{iη𝐇(s, B')}U_{k+1}` is a point of the space of the
step, "and the factors of the words of the step `k` are defined and analytic there", with the
property (c) of the parameters). -/
theorem IsArcFamily.analyticOnNhd_factorTensor (h : IsArcFamily ints 𝔅)
    {u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c}
    {Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1} {U : Set (g.Idx → ℂ)}
    (hu : ∀ c (j : Fin (γ c).length), AnalyticOnNhd ℂ (fun s ↦ u s c ((γ c).get j)) U)
    (hY : ∀ W : 𝔅, AnalyticOnNhd ℂ (fun s ↦ Y s W) U) (a : familyFactors ints 𝔅) :
    AnalyticOnNhd ℂ (fun s ↦ h.factorTensor (u s) (Y s) a) U := by
  obtain ⟨x | W, ha⟩ := a
  · simp only [h.factorTensor_inl]
    exact fun s hs ↦ ((PiTensorProduct.tprodL ℂ (E := fun i : familyFactorPlaces ints 𝔅 (.inl x) ↦
      𝒜 i.1.1)).analyticOnNhd _ (Set.mem_univ _)).comp
      (AnalyticAt.pi fun i : familyFactorPlaces ints 𝔅 (.inl x) ↦
        hu i.1.1 (heads (𝔅.biUnion ints) i.1.1)[i.1.2] s hs)
  · intro s hs
    exact (ContinuousLinearMap.analyticAt (h.collapsedInsertion ℂ 𝒜
      (inr_mem_familyFactors.1 ha)).toLinearIsometry.toContinuousLinearMap _).comp
      (hY ⟨W, inr_mem_familyFactors.1 ha⟩ s hs)

/-- **The cubes of the factors read the dependence sets of the members only**: two assignments
of dependence sets which agree on the members give the same cubes to the factors of the word. -/
theorem CubeGrid.familyFactorCubes_congr {dep' : Q → Finset (Site n)}
    (hdep : ∀ W ∈ 𝔅, dep W = dep' W) {a : (Σ c, Fin (γ c).length) ⊕ Q}
    (ha : a ∈ familyFactors ints 𝔅) :
    g.familyFactorCubes γ bc dep a = g.familyFactorCubes γ bc dep' a := by
  obtain x | W := a
  · rfl
  · simp only [familyFactorCubes_inr, hdep W (inr_mem_familyFactors.1 ha)]

/-! ### The term of a family of components -/

section Term

variable [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily]

variable (ints 𝔅) in
/-- **The active families of components** ([WL] `lem:word-expansion`: "the sum runs over the
finite sets `𝔜` of connected unions of cubes of `π_k` which are active for `𝔅` and no two of which
have a cube or a wall in common, the empty set included"): the families of components of the graph
of the walls of the grid each of which meets the cubes on which a factor of the word of `𝔅`
depends (`CubeGrid.familyFactorCubes`), for the sets `bc b` of cubes of the transports along the
bonds `b`.  With the dependence sets of [WL] these are the components which meet the cubes `bc b`
of a fine bond of a loop or touch a member (`CubeGrid.mem_activeFamilies_iff`).

For `bc b` the cube in which the bond lies (the cube of the initial site of the positive bond
carrying it), the locality of the transports at a field with [WL]'s property (b), this is [WL]'s
range: an active component *contains* a fine bond of a loop or touches a member.  For
`bc = CubeGrid.bondCubes`, the cubes of the two ends of each bond, the range is larger. -/
def CubeGrid.activeFamilies : Finset (Finset (Finset g.Idx)) :=
  (wallGraph (ZMod g.num)).componentFamiliesMeeting
    ((familyFactors ints 𝔅).biUnion (g.familyFactorCubes γ bc dep))

/-- A family is active iff it is a family of components each of which meets the cubes on which a
factor of the word depends. -/
theorem CubeGrid.mem_activeFamilies {𝔜 : Finset (Finset g.Idx)} :
    𝔜 ∈ g.activeFamilies ints 𝔅 bc dep ↔ (wallGraph (ZMod g.num)).IsComponentFamily 𝔜 ∧
      ∀ Z ∈ 𝔜, ¬Disjoint Z ((familyFactors ints 𝔅).biUnion (g.familyFactorCubes γ bc dep)) :=
  SimpleGraph.mem_componentFamiliesMeeting

/-- **The active families of components, at [WL]'s dependence sets**: a family of connected,
pairwise separated sets of cubes each of which meets the cubes `bc b` of a fine bond `b` of a loop
or touches a member (shares a cube with the cubes which meet its dependence set), when the cubes of
the bonds of the intervals of each member touch it
(`CubeGrid.not_disjoint_biUnion_familyFactorCubes_iff`).  For `bc b` the cube in which
the bond lies, this is [WL]'s range: the components contain a fine bond of a loop or touch a
member. -/
theorem CubeGrid.mem_activeFamilies_iff
    (hdep : ∀ W ∈ 𝔅, ∀ I ∈ ints W, ∀ x ∈ places I, bc ((γ x.1).get x.2) ⊆ g.meeting (dep W))
    {𝔜 : Finset (Finset g.Idx)} :
    𝔜 ∈ g.activeFamilies ints 𝔅 bc dep ↔ (wallGraph (ZMod g.num)).IsComponentFamily 𝔜 ∧
      ∀ Z ∈ 𝔜, (∃ x : Σ c, Fin (γ c).length, ¬Disjoint Z (bc ((γ x.1).get x.2))) ∨
        ∃ W ∈ 𝔅, ¬Disjoint Z (g.meeting (dep W)) := by
  simp only [g.mem_activeFamilies, g.not_disjoint_biUnion_familyFactorCubes_iff hdep]

/-- **[WL]'s active families** (`lem:word-expansion`, "active: contains a fine bond of a loop or
touches a member"): for the transports along each bond `b` reading the single cube `Δ b` in which
the bond lies (`bc b = {Δ b}`), a family is active iff it is a family of components each of which
contains the cube of a fine bond of a loop or touches a member, when the cubes of the bonds of the
intervals of each member touch it (`CubeGrid.mem_activeFamilies_iff`). -/
theorem CubeGrid.mem_activeFamilies_singleton_iff {Δ : Bond n → g.Idx}
    (hdep : ∀ W ∈ 𝔅, ∀ I ∈ ints W, ∀ x ∈ places I, Δ ((γ x.1).get x.2) ∈ g.meeting (dep W))
    {𝔜 : Finset (Finset g.Idx)} :
    𝔜 ∈ g.activeFamilies ints 𝔅 (fun b ↦ {Δ b}) dep ↔
      (wallGraph (ZMod g.num)).IsComponentFamily 𝔜 ∧
        ∀ Z ∈ 𝔜, (∃ x : Σ c, Fin (γ c).length, Δ ((γ x.1).get x.2) ∈ Z) ∨
          ∃ W ∈ 𝔅, ¬Disjoint Z (g.meeting (dep W)) := by
  rw [g.mem_activeFamilies_iff (fun b ↦ {Δ b}) dep fun W hW I hI x hx ↦
    singleton_subset_iff.2 (hdep W hW I hI x hx)]
  simp only [disjoint_singleton_right, not_not]

/-- The active families read the dependence sets of the members only. -/
theorem CubeGrid.activeFamilies_congr {dep' : Q → Finset (Site n)}
    (hdep : ∀ W ∈ 𝔅, dep W = dep' W) :
    g.activeFamilies ints 𝔅 bc dep = g.activeFamilies ints 𝔅 bc dep' := by
  rw [activeFamilies, activeFamilies,
    biUnion_congr rfl fun a ha ↦ g.familyFactorCubes_congr bc dep hdep ha]

/-- The empty family is active: the term of `𝔜 = ∅` is in the sum. -/
@[simp]
theorem CubeGrid.empty_mem_activeFamilies : ∅ ∈ g.activeFamilies ints 𝔅 bc dep :=
  SimpleGraph.empty_mem_componentFamiliesMeeting

end Term

section Groups

variable [DecidableEq Q]

/-- **[WL]'s tensor `Y_G` of a group** ([WL], "Arcs and groups" before `lem:word-expansion`: "we
define the tensor `Y_G` by applying the operations `Π_{Y ∈ G} Π_{Δ ⊂ Y} ∫_0^1 ds(Δ) ∂_{s(Δ)}` to
the ordered products, along the pieces of `G`, of the insertions of the members of `𝔅(G)` and of
the transports … between them, at `s(Δ) = 0` for every cube outside the components of `G`"): for
the transports `u_c(b)(s)` along the bonds of the loops and the insertions `Y_W(s)` of the members,
functions of the localisation parameters `s` of the cubes of the grid `g`, and a group `P` of the
factors of the collapsed word over a set `S` of cubes (`ParamExp.factorGroups`, the factors linked
through the cubes on which they depend, `CubeGrid.familyFactorCubes`), the coefficient over the
components of `S` which `P` touches of the tensor product of the factors of `P`
(`ParamExp.groupTensor`).

A group holds every factor whose set of cubes meets it: for `bc b` the cube in which the bond lies
these are the transports along the bonds which lie in the group, as in [WL], while for
`bc = CubeGrid.bondCubes` it also holds the transports along bonds with only one end's cube in the
group, and can differ from [WL]'s `Y_G`, the term `w(𝔅, 𝔜)` they form being the same. -/
noncomputable def IsArcFamily.groupTensor (h : IsArcFamily ints 𝔅) (τ : ∀ c, 𝒜 c →L[ℂ] ℂ)
    (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c) (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1)
    (S : Finset g.Idx) (P : (ParamExp.factorGroups (wallGraph (ZMod g.num)) S
      fun a : familyFactors ints 𝔅 ↦ g.familyFactorCubes γ bc dep a).parts) :
    ⨂[ℂ] a : P.1, ⨂[ℂ] p : familyFactorPlaces ints 𝔅 a, 𝒜 p.1.1 :=
  ParamExp.groupTensor (wallGraph (ZMod g.num))
    (ofPiTensorProduct (familyLoopsWord τ 1 (familyFactorPlaces ints 𝔅) (familyFactors ints 𝔅)))
    (fun a ↦ g.familyFactorCubes γ bc dep a) (fun a s ↦ h.factorTensor (u s) (Y s) a) S P

/-- **[WL]'s term `w(𝔅, 𝔜)`** ([WL] `lem:word-expansion`: "`w(𝔅, 𝔜)` is the word formed, in the
cyclic order of each loop, from the tensors `Y_G` of the groups `G` of `𝔜`, the insertions at
`U_{k+1}` of the untouched members of `𝔅`, and the transports of `U_{k+1}` between them"): for
the transports `u_c(b)(s)` along the bonds of the loops and the insertions `Y_W(s)` of the members,
functions of the localisation parameters `s` of the cubes of the grid `g`, the term of the family
`𝔜` of components in the expansion of the word of `𝔅` (`ParamExp.expansionTerm`): the word of the
collapsed loops at the transports `1` between their places
(`IsArcFamily.familyLoopsWord_one_factorTensor`) formed from the tensors `Y_G` of the groups `G` of
the factors over `⋃𝔜` (`IsArcFamily.groupTensor`), the factors being linked through the cubes on
which they depend (`CubeGrid.familyFactorCubes`, with the cubes `bc b` of the transports along the
bonds `b`), and the untouched factors at the base point `s = 0`
(`IsArcFamily.expansionTerm_eq_glue`).

The term is defined for every family `𝔜`, through the union `⋃𝔜`; it is [WL]'s `w(𝔅, 𝔜)` for the
families of the sum (`CubeGrid.activeFamilies`).  A group's tensor holds every factor whose set of
cubes meets the group; for `bc b` the cube in which the bond lies these are the transports along
the bonds which lie in the group, as in [WL], while for `bc = CubeGrid.bondCubes` the tensors can
differ from [WL]'s `Y_G`, the term `w(𝔅, 𝔜)` being the same. -/
noncomputable def IsArcFamily.expansionTerm (h : IsArcFamily ints 𝔅)
    (τ : ∀ c, 𝒜 c →L[ℂ] ℂ) (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c)
    (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1) (𝔜 : Finset (Finset g.Idx)) : ℂ :=
  ParamExp.expansionTerm (wallGraph (ZMod g.num))
    (ofPiTensorProduct (familyLoopsWord τ 1 (familyFactorPlaces ints 𝔅) (familyFactors ints 𝔅)))
    (fun a : familyFactors ints 𝔅 ↦ g.familyFactorCubes γ bc dep a)
    (fun a s ↦ h.factorTensor (u s) (Y s) a) (𝔜.sup id)

/-- **The term is the word formed from the tensors `Y_G`** ([WL] `lem:word-expansion`): `w(𝔅, 𝔜)`
is the word of the collapsed loops, glued along the groups of the factors over `⋃𝔜`, at the
tensors `Y_G` of the groups (`IsArcFamily.groupTensor`; the part of the untouched factors is their
product at the base point, `ParamExp.groupTensor_eq_of_touchingPart_eq_empty`). -/
theorem IsArcFamily.expansionTerm_eq_glue (h : IsArcFamily ints 𝔅) (τ : ∀ c, 𝒜 c →L[ℂ] ℂ)
    (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c) (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1)
    (𝔜 : Finset (Finset g.Idx)) :
    h.expansionTerm g bc dep τ u Y 𝔜 =
      (ofPiTensorProduct (familyLoopsWord τ 1 (familyFactorPlaces ints 𝔅)
        (familyFactors ints 𝔅))).glue (ParamExp.factorGroups (wallGraph (ZMod g.num)) (𝔜.sup id)
          fun a : familyFactors ints 𝔅 ↦ g.familyFactorCubes γ bc dep a)
        (h.groupTensor g bc dep τ u Y (𝔜.sup id)) :=
  rfl

/-- **The term reads the dependence sets of the members only**: two assignments of dependence
sets which agree on the members give the same term `w(𝔅, 𝔜)`. -/
theorem IsArcFamily.expansionTerm_congr_dep (h : IsArcFamily ints 𝔅) {dep' : Q → Finset (Site n)}
    (hdep : ∀ W ∈ 𝔅, dep W = dep' W) (τ : ∀ c, 𝒜 c →L[ℂ] ℂ)
    (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c) (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1)
    (𝔜 : Finset (Finset g.Idx)) :
    h.expansionTerm g bc dep τ u Y 𝔜 = h.expansionTerm g bc dep' τ u Y 𝔜 := by
  have hD : (fun a : familyFactors ints 𝔅 ↦ g.familyFactorCubes γ bc dep a) =
      fun a : familyFactors ints 𝔅 ↦ g.familyFactorCubes γ bc dep' a :=
    funext fun a ↦ g.familyFactorCubes_congr bc dep hdep a.2
  rw [expansionTerm, expansionTerm, hD]

/-- **For the empty family the term reads neither the dependence sets nor the insertions**: the
family has no members. -/
theorem IsArcFamily.expansionTerm_empty_family (h : IsArcFamily ints (∅ : Finset Q))
    (dep' : Q → Finset (Site n)) (τ : ∀ c, 𝒜 c →L[ℂ] ℂ) (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c)
    (Y Y' : (g.Idx → ℂ) → ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W, 𝒜 I.1.1)
    (𝔜 : Finset (Finset g.Idx)) :
    h.expansionTerm g bc dep τ u Y 𝔜 = h.expansionTerm g bc dep' τ u Y' 𝔜 := by
  rw [h.expansionTerm_congr_dep g bc dep (dep' := dep') (by simp),
    show Y = Y' from funext fun _ ↦ funext fun W ↦ isEmptyElim W]

end Groups

/-- **[WL] `eq:word-expansion` for the word of a family** ([WL] `lem:word-expansion` at the factors
of `Φ_𝔅(s)`): [WL]'s word `w(𝔅)` of a family of arcs (`IsArcFamily.word`) at the configuration
`s = 1`, at the transports `u_c(b)(s)` along the bonds of the loops and at the insertions
`Y_W(s) ∈ ⨂_{I ∈ 𝓘(W)} 𝒜_I`, is `Σ_𝔜 w(𝔅, 𝔜)` (`IsArcFamily.expansionTerm`), the sum over the
finite sets `𝔜` of connected unions of cubes of the grid `π_k` which meet the cubes of a factor
and are pairwise separated, the empty set included (`CubeGrid.activeFamilies`); its term of
`𝔜 = ∅` is [WL]'s word at the base point (`IsArcFamily.expansionTerm_empty`).

The transport along each bond `b` of a loop depends only on the components touching the cubes
`bc b` (in [WL] the cube in which the bond lies, which gives [WL]'s range) and the insertion of
each member only on those touching the cubes which meet its dependence set `dep W` ([WL]: property
(b) of the parameters and `def:dressed-loop`(iii)), analytically on the polydisc of a radius
`r > 1`. -/
theorem IsArcFamily.word_one_eq_sum [DecidableEq Q]
    [DecidablePred (wallGraph (ZMod g.num)).IsComponentFamily] (h : IsArcFamily ints 𝔅)
    (τ : ∀ c, 𝒜 c →L[ℂ] ℂ) {u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c}
    {Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1}
    (hu : ∀ c (j : Fin (γ c).length), ParamExp.DependsOnTouching (wallGraph (ZMod g.num))
      (bc ((γ c).get j)) fun s ↦ u s c ((γ c).get j))
    (hY : ∀ W : 𝔅, ParamExp.DependsOnTouching (wallGraph (ZMod g.num)) (g.meeting (dep W))
      fun s ↦ Y s W)
    {r : ℝ} (hr : 1 < r)
    (hua : ∀ c (j : Fin (γ c).length), AnalyticOnNhd ℂ (fun s ↦ u s c ((γ c).get j)) (ball 0 r))
    (hYa : ∀ W : 𝔅, AnalyticOnNhd ℂ (fun s ↦ Y s W) (ball 0 r)) :
    h.word τ (u 1) (Y 1) =
      ∑ 𝔜 ∈ g.activeFamilies ints 𝔅 bc dep, h.expansionTerm g bc dep τ u Y 𝔜 :=
  (h.familyLoopsWord_one_factorTensor τ (u 1) (Y 1)).symm.trans <|
    familyLoopsWord_apply_one_eq_sum g _ dep τ 1
      (h.dependsOnTouching_factorTensor g bc dep hu hY) hr (h.analyticOnNhd_factorTensor g hua hYa)

omit [NeZero n] in
/-- **The term of `𝔜 = ∅` is [WL]'s word of the family at the base point**, for any graph `Γ` of
the components and any sets `D a` of the factors (`ParamExp.expansionTerm_empty`): over no
component every factor is untouched, and the term is [WL]'s word at the transports and the
insertions at `s = 0`.  At the graph of the walls and the cubes of the factors this is
`IsArcFamily.expansionTerm_empty`. -/
theorem IsArcFamily.paramExp_expansionTerm_empty [DecidableEq Q]
    (h : IsArcFamily ints 𝔅) (Γ : SimpleGraph g.Idx) (D : familyFactors ints 𝔅 → Finset g.Idx)
    (τ : ∀ c, 𝒜 c →L[ℂ] ℂ) (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c)
    (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1) :
    ParamExp.expansionTerm Γ (ofPiTensorProduct (familyLoopsWord τ 1 (familyFactorPlaces ints 𝔅)
        (familyFactors ints 𝔅))) D (fun a s ↦ h.factorTensor (u s) (Y s) a) ∅ =
      h.word τ (u 0) (Y 0) :=
  (ParamExp.expansionTerm_empty Γ D _ _).trans (h.familyLoopsWord_one_factorTensor τ (u 0) (Y 0))

omit [NeZero n] in
/-- **For the empty family the term of `𝔜 = ∅` is the product of the leading words**, for any
graph `Γ` of the components and any sets `D a` of the factors: the term is `Π_c τ_c(u_0(γ_c))`,
the transports `u_0` around the loops at the base point `s = 0`.  At the graph of the walls and
the cubes of the factors this is `IsArcFamily.expansionTerm_empty_eq_prod`. -/
theorem IsArcFamily.paramExp_expansionTerm_empty_eq_prod [DecidableEq Q]
    (h : IsArcFamily ints (∅ : Finset Q)) (Γ : SimpleGraph g.Idx)
    (D : familyFactors ints ∅ → Finset g.Idx) (τ : ∀ c, 𝒜 c →L[ℂ] ℂ)
    (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c)
    (Y : (g.Idx → ℂ) → ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W, 𝒜 I.1.1) :
    ParamExp.expansionTerm Γ (ofPiTensorProduct (familyLoopsWord τ 1 (familyFactorPlaces ints ∅)
        (familyFactors ints ∅))) D (fun a s ↦ h.factorTensor (u s) (Y s) a) ∅ =
      ∏ c, τ c ((γ c).map (u 0 c)).prod :=
  (h.paramExp_expansionTerm_empty g Γ D τ u Y).trans (h.word_empty τ (u 0) (Y 0))

/-- **The term of `𝔜 = ∅` is [WL]'s word of the family at the base point** ([WL]
`lem:word-expansion`: "the term `𝔜 = ∅` is the word of `𝔅` at `U_{k+1}`"): over no component
every factor is untouched, and `w(𝔅, ∅)` is [WL]'s word at the transports and the insertions at
`s = 0`. -/
@[simp]
theorem IsArcFamily.expansionTerm_empty [DecidableEq Q] (h : IsArcFamily ints 𝔅)
    (τ : ∀ c, 𝒜 c →L[ℂ] ℂ) (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c)
    (Y : (g.Idx → ℂ) → ∀ W : 𝔅, ⨂[ℂ] I : ints W, 𝒜 I.1.1) :
    h.expansionTerm g bc dep τ u Y ∅ = h.word τ (u 0) (Y 0) :=
  h.paramExp_expansionTerm_empty g _ _ τ u Y

/-- **For the empty family the term of `𝔜 = ∅` is the product of the leading words** ([WL]
`lem:word-expansion`: "for `𝔅 = ∅` it is the product of the leading words of the step `k + 1`"):
`w(∅, ∅) = Π_c τ_c(u_0(γ_c))`, the transports `u_0` around the loops at the base point `s = 0`
(in [WL] at `U_{k+1}`; for the loops of an ensemble, the observable,
`Ensemble.word_empty_eq_observable`). -/
theorem IsArcFamily.expansionTerm_empty_eq_prod [DecidableEq Q]
    (h : IsArcFamily ints (∅ : Finset Q)) (τ : ∀ c, 𝒜 c →L[ℂ] ℂ)
    (u : (g.Idx → ℂ) → ∀ c, Bond n → 𝒜 c)
    (Y : (g.Idx → ℂ) → ∀ W : (∅ : Finset Q), ⨂[ℂ] I : ints W, 𝒜 I.1.1) :
    h.expansionTerm g bc dep τ u Y ∅ = ∏ c, τ c ((γ c).map (u 0 c)).prod :=
  h.paramExp_expansionTerm_empty_eq_prod g _ _ τ u Y

end CoreLean.WilsonLoop
