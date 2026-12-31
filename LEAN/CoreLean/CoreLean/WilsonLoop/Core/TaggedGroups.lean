module

public import CoreLean.WilsonLoop.Core.FamilyPlaces

/-!
# Groups with a tag and a size — [WL] `sec:dressed-loops`(a), `def:dressed-loop`(vii)

A group of a term of [WL] (`sec:dressed-loops`(a)) is more than its geometry: a group made at a
step carries the constituents, links and occurrences from which it was made (`def:groups-of-step`),
and two groups with the same localisation domains and intervals may differ in their insertions and
in their compatibility with the other groups.  The groups of a term are countably many: they are
finite sets of constituents, clusters and sequences.  A `TaggedGroup` is a group of insertions
(`InsertionGroup`, its geometry) together with a *tag* in a type `τ`, which tells apart the groups
of equal geometry, and its *size* `σ(W) ≥ 1`.

The size is data, fixed at the step at which the group is made ([WL] `sec:dressed-loops`(a): "fixed
at the step `j`").  For the groups of an ordinary step it is the geometric count
`#_j(X_W) + n_j(W)/M` (`InsertionGroup.size`, here `TaggedGroup.geomSize`); for the groups which
the `𝐑`-operation makes it is the number of Supplement `S-eq:operation-group-size`, which may be
smaller.  The class of dressed loops asks `#_j(X_W) + n_j(W)/M ≤ u_⋆ σ(W)` with a constant
`u_⋆ ≥ 1` (`def:dressed-loop`(vii)); that bound is a clause of the class, not of the group.

## Main definitions

* `CoreLean.WilsonLoop.TaggedGroup g γ τ`: a group of insertions on the grid `g` and the loops `γ`,
  with a tag in `τ` and a size `σ(W) ≥ 1`.
* `TaggedGroup.geomSize`: the geometric count `#(X_W) + n(W)/M` of its geometry.
* `InsertionGroup.toTaggedGroup`: a group of an ordinary step, with its geometric count as its
  size.

## Main statements

* `TaggedGroup.size_pos`, `TaggedGroup.one_le_geomSize`, `TaggedGroup.card_domain_le_geomSize`,
  `InsertionGroup.card_domain_le_size`: `σ(W) > 0`, and the domain has at most
  `#_j(X_W) + n_j(W)/M ≥ 1` cubes.
* `InsertionGroup.instIsEmpty`, `TaggedGroup.instIsEmpty`, `InsertionGroup.nonempty_index`: over no
  loops there is no group.
* `CoreLean.WilsonLoop.IsInsertionFamily.isArcFamily_geom`: a family of groups of any type, read
  through their geometry, is a family of arcs.

## Implementation notes

The structure extends `InsertionGroup`, so that the notions of the geometry (`domain`, `places`,
`intervals`, `dependenceSet`, `traversals`, …) apply to a tagged group by the dot notation, through
`TaggedGroup.toInsertionGroup`.  The field `size` shadows `InsertionGroup.size`: for a tagged group
`W.size` is the size `σ(W)` of [WL], and `W.geomSize M` the geometric count.  The groups of a term
take their tags in `ℕ` (`CoreLean.WilsonLoop.TermGroup`): every countable set of tags embeds there.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:dressed-loops`(a),
  `def:dressed-loop`(vii), `def:groups-of-step`; Supplement `S-eq:operation-group-size`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

variable {n : ℕ} (g : CubeGrid n) {κ : Type*} (γ : κ → List (Bond n)) (τ : Type*)

/-- **A group of a term** ([WL] `sec:dressed-loops`(a)): a group of insertions on the grid `g`
(the grid `π_j` of the step `j` at which it is made) and the loops `γ`, its geometry, with a tag
in `τ`, which tells apart groups of equal geometry (in [WL] they differ by their constituents), and
its size `σ(W) ≥ 1`, fixed at the step at which it is made. -/
@[ext]
structure TaggedGroup extends InsertionGroup g γ where
  /-- The tag, which tells apart the groups of equal geometry. -/
  tag : τ
  /-- The size `σ(W)` ([WL] `sec:dressed-loops`(a), `def:dressed-loop`(vii)). -/
  size : ℝ
  /-- The size is at least `1` (the geometric count of a group of an ordinary step is, and so is
  the size of a group made by the `𝐑`-operation, Supplement `S-eq:operation-group-size`). -/
  one_le_size : 1 ≤ size

/-! ### Groups over no loops -/

namespace InsertionGroup

variable {g γ}

/-- **A group has a loop**, so the loops are indexed by a nonempty type: the index of the loop of
one of its intervals. -/
theorem nonempty_index (W : InsertionGroup g γ) : Nonempty κ :=
  ⟨W.intervals_nonempty.choose.1⟩

-- The home of this instance and of `nonempty_index` is next to `InsertionGroup`
-- (`Core/InsertionGroups.lean`); they are here to spare the many dependents of that file a
-- rebuild.
/-- **Over no loops there is no group**: a group has an interval on one of the loops. -/
instance instIsEmpty [IsEmpty κ] : IsEmpty (InsertionGroup g γ) :=
  ⟨fun W ↦ (W.nonempty_index).elim isEmptyElim⟩

end InsertionGroup

namespace TaggedGroup

variable {g γ τ} (W : TaggedGroup g γ τ)

/-- The size of a group is positive. -/
theorem size_pos : 0 < W.size :=
  zero_lt_one.trans_le W.one_le_size

/-- The size of a group is nonnegative. -/
theorem size_nonneg : 0 ≤ W.size :=
  W.size_pos.le

/-- **Over no loops there is no tagged group** (`InsertionGroup.instIsEmpty`). -/
instance instIsEmpty [IsEmpty κ] : IsEmpty (TaggedGroup g γ τ) :=
  ⟨fun W ↦ isEmptyElim W.toInsertionGroup⟩

/-- **A tagged group has a loop** (`InsertionGroup.nonempty_index`). -/
theorem nonempty_index (W : TaggedGroup g γ τ) : Nonempty κ :=
  W.toInsertionGroup.nonempty_index

variable [DecidableEq κ]

-- The home of this lemma is next to `InsertionGroup.size` (`Core/InsertionGroups.lean`); it is
-- here to spare the many dependents of that file a rebuild.
/-- **The domain of a group has at most `#_j(X_W) + n_j(W)/M` cubes**: its size
`InsertionGroup.size` is at least the number of the cubes of its domain. -/
theorem _root_.CoreLean.WilsonLoop.InsertionGroup.card_domain_le_size (W : InsertionGroup g γ)
    (M : ℕ) : (W.domain.card : ℝ) ≤ W.size M :=
  le_add_of_nonneg_right (by positivity)

/-- **The geometric count of a group** `#_j(X_W) + n_j(W)/M` ([WL] `sec:dressed-loops`(a)), for the
block size `M`: the size `InsertionGroup.size` of its geometry.  [WL] bounds it by `u_⋆ σ(W)`
(`def:dressed-loop`(vii)). -/
noncomputable abbrev geomSize (M : ℕ) : ℝ :=
  W.toInsertionGroup.size M

/-- The geometric count is at least `1` (`InsertionGroup.one_le_size`, for the dot notation on a
tagged group). -/
theorem one_le_geomSize (M : ℕ) : 1 ≤ W.geomSize M :=
  W.toInsertionGroup.one_le_size M

/-- The domain has at most `#_j(X_W) + n_j(W)/M` cubes (`InsertionGroup.card_domain_le_size`,
for the dot notation on a tagged group, whose field `size` shadows `InsertionGroup.size`). -/
theorem card_domain_le_geomSize (M : ℕ) : (W.domain.card : ℝ) ≤ W.geomSize M :=
  W.toInsertionGroup.card_domain_le_size M

end TaggedGroup

/-! ### The groups of an ordinary step -/

namespace InsertionGroup

variable {g γ τ} [DecidableEq κ]

/-- **The tagged group of an ordinary step** ([WL] `sec:dressed-loops`(a)): the group `W` with the
tag `i` and its geometric count `#_j(X_W) + n_j(W)/M` as its size, which is the size [WL] gives
the groups made at an ordinary step; it satisfies `def:dressed-loop`(vii) with `u_⋆ = 1`
(`geomSize_toTaggedGroup`). -/
@[simps toInsertionGroup tag size]
noncomputable def toTaggedGroup (W : InsertionGroup g γ) (i : τ) (M : ℕ) : TaggedGroup g γ τ where
  toInsertionGroup := W
  tag := i
  size := W.size M
  one_le_size := W.one_le_size M

/-- The geometric count of the tagged group of an ordinary step is its size. -/
@[simp]
theorem geomSize_toTaggedGroup (W : InsertionGroup g γ) (i : τ) (M : ℕ) :
    (W.toTaggedGroup i M).geomSize M = (W.toTaggedGroup i M).size :=
  rfl

end InsertionGroup

/-! ### Families of groups read through their geometry -/

section Family

variable {g γ} {Q : Type*} {grid : Q → CubeGrid n} (geom : ∀ W, InsertionGroup (grid W) γ)
  {Incompatible : Q → Q → Prop}

/-- **A family of groups is a family of arcs** ([WL] `sec:dressed-loops`(a)), for groups of any
type `Q` read through their geometry `geom W`, an `InsertionGroup` on a grid `grid W` (the groups
of a term, `Σ j, TaggedGroup (π j) γ τ`, with `geom W = W.2.toInsertionGroup`): their intervals
are nonempty sets of pairwise disjoint nonempty arcs, and the intervals of a family are pairwise
disjoint.

This is `IsInsertionFamily.isArcFamily` (`Core/FamilyPlaces.lean`) for groups read through a
geometry, which it supersedes: its home is there, under that name, replacing the case
`geom W = W.2` on `Σ j, InsertionGroup (π j) γ`; it is here to spare the many dependents of that
file a rebuild. -/
theorem IsInsertionFamily.isArcFamily_geom [DecidableEq κ] {𝔅 : Finset Q}
    (h : IsInsertionFamily Incompatible (fun W ↦ (geom W).places) 𝔅) :
    IsArcFamily (fun W ↦ (geom W).intervals) 𝔅 :=
  isArcFamily_iff.2 ⟨fun W _ ↦ (geom W).intervals_nonempty, fun W _ ↦ (geom W).len_pos, by
    rintro ⟨W, I⟩ hx ⟨W', I'⟩ hx' hne
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe] at hx hx'
    by_cases hWW : W = W'
    · subst hWW
      exact (geom W).pairwiseDisjoint_places hx.2 hx'.2 fun he ↦ hne (by rw [he])
    · exact (h.pairwiseDisjoint hx.1 hx'.1 hWW).mono ((geom W).places_subset_of_mem hx.2)
        ((geom W').places_subset_of_mem hx'.2)⟩

end Family

end CoreLean.WilsonLoop
