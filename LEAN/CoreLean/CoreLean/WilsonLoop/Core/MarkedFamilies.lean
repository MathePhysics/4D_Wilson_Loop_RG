module

public import CoreLean.WilsonLoop.Core.LinkedClasses

@[expose] public section

/-!
# Families of marked polymers — the bijection behind `eq:marked-polymer-sum`

The polymer representation of a fluctuation integral with marked factors (Core, `Continuum Limit
Drafts/BALABAN_CORE.tex`, `lem:fluctuation-identity`(iv), `eq:marked-polymer-sum`) is a sum over
the pairs `(𝔐, 𝒵)` of a finite set `𝔐` of marked polymers whose sets `𝔊(M)` of marks form a
partition of the marks and a finite set `𝒵` of polymers, all members pairwise compatible.  The
Core's proof: the linked classes of a union `Z ⊇ D^#` of cubes are the marked polymers of a family
`𝔐` and the polymers of a family `𝒵`, and conversely the linked classes of the union of the
members of such a pair `(𝔐, 𝒵)` are its members.  This file gives these notions for any family
`D` of nonempty unions of cubes and proves the bijection as an identity of finite sums.

## Main definitions

* `CoreLean.WilsonLoop.Cubes.markedClasses D Z`, `Cubes.unmarkedClasses D Z`: the linked classes
  `C` of `Z` with a nonempty, respectively empty, set `𝔊(C)` of marks.
* `Cubes.IsMarkedFamily D 𝔐`: `𝔐` is a finite set of pairwise compatible marked polymers whose
  sets `𝔊(M)` form a partition of the marks.
* `Cubes.IsCompatibleFamily 𝔐 𝒵`: `𝒵` is a finite set of pairwise compatible polymers, each
  compatible with every member of `𝔐`; `Cubes.compatibleWith P 𝔐`: the members of `P` compatible
  with every member of `𝔐`.

## Main statements

* `Cubes.isMarkedFamily_markedClasses`, `Cubes.isComponentFamily_unmarkedClasses`: for
  `Z ⊇ D^#`, the classes with marks form a family of marked polymers, and those without marks a
  family of pairwise compatible polymers compatible with them.
* `Cubes.markedClasses_sup`, `Cubes.unmarkedClasses_sup`: conversely, the marked and unmarked
  classes of the union of the members of such a pair `(𝔐, 𝒵)` are `𝔐` and `𝒵`.
* `Cubes.sum_markedClasses_eq_sum_isMarkedFamily`: **the bijection behind
  `eq:marked-polymer-sum`**: a sum over the unions `Z ⊇ D^#` whose unmarked classes belong to a set
  `P` of a function of the marked and the unmarked classes is the sum over the pairs `(𝔐, 𝒵)`.
* `Cubes.sum_isCompatibleFamily_eq_polymerSum`: the sum over the families `𝒵` of the pairs
  `(𝔐, 𝒵)` is the polymer sum `Ξ(𝔐)` on the polymers compatible with every member of `𝔐`
  (upstream's `CoreLean.PolymerGrid.Xim`, `Cubes.xim_eq_polymerSum_compatibleWith` in
  `Core/MarkedPolymerSum.lean`).

## Implementation notes

* **Compatibility** of unions of cubes is separation in the graph of the walls
  (`Cubes.not_notSim_iff_separated`), and a pairwise compatible set of polymers is a family of
  components in this graph (`Cubes.compat_notSim_iff_isComponentFamily`).
* **Decidability.**  The predicates of the sums are named (`IsMarkedFamily`,
  `IsCompatibleFamily`, `compatibleWith`), so that the classical decidability instances of the
  statements do not depend on the instances found for their unfolded forms.
* **The sets `D_G` are nonempty**, as the sets of `def:fluctuation-data`(iii) are
  (`FluctuationGeometry.IsProper.markedCover_nonempty`): an empty `D_G` would lie in every class.

## References

* Core, `lem:fluctuation-identity` (linked classes, marked polymers, the proof of (iv)),
  `eq:marked-polymer-sum`, `def:polymers`, `lem:marked-expansion` (`Ξ(𝔐)`).
-/

open Finset SimpleGraph

namespace CoreLean.WilsonLoop

namespace Cubes

variable {m : ℕ} {𝔊 : Type*} [Fintype 𝔊] (D : 𝔊 → Finset (Fin 4 → ZMod m))

/-! ### Marked and unmarked classes -/

/-- **The linked classes with marks** of a union `Z` of cubes (Core, the proof of
`lem:fluctuation-identity`(iv)): the classes `C` with a nonempty set `𝔊(C)`, which are marked
polymers (`isMarkedPolymer_of_mem_parts`). -/
noncomputable def markedClasses (Z : Finset (Fin 4 → ZMod m)) : Finset (Finset (Fin 4 → ZMod m)) :=
  {C ∈ (linkedClasses D Z).parts | (marksIn D C).Nonempty}

/-- **The linked classes without marks** of a union `Z` of cubes (Core, the proof of
`lem:fluctuation-identity`(iv)): the classes `C` with `𝔊(C) = ∅`, which are components of `Z` when
`Z ⊇ D^#` (`mem_components_of_marksIn_eq_empty`). -/
noncomputable def unmarkedClasses (Z : Finset (Fin 4 → ZMod m)) :
    Finset (Finset (Fin 4 → ZMod m)) := by
  classical
  exact {C ∈ (linkedClasses D Z).parts | marksIn D C = ∅}

/-- **A family of marked polymers** (Core, `eq:marked-polymer-sum`): a finite set `𝔐` of marked
polymers (`IsMarkedPolymer`), pairwise compatible (sharing no cube and no wall, `def:polymers`),
whose sets `𝔊(M)` of marks form a partition of the marks: every mark belongs to `𝔊(M)` for exactly
one `M ∈ 𝔐`. -/
structure IsMarkedFamily (𝔐 : Finset (Finset (Fin 4 → ZMod m))) : Prop where
  /-- The members are marked polymers. -/
  isMarkedPolymer : ∀ M ∈ 𝔐, IsMarkedPolymer D M
  /-- The members are pairwise compatible: they share no cube and no wall. -/
  pairwise_separated : (𝔐 : Set (Finset (Fin 4 → ZMod m))).Pairwise
    fun M M' ↦ (wallGraph (ZMod m)).Separated (M : Set (Fin 4 → ZMod m)) M'
  /-- The sets `𝔊(M)` form a partition of the marks. -/
  existsUnique_mem_marksIn : ∀ x, ∃! M, M ∈ 𝔐 ∧ x ∈ marksIn D M

/-- **A family of polymers compatible with a family `𝔐`** (Core, `eq:marked-polymer-sum`: the
sets `𝒵` of polymers, "all members pairwise compatible"): `𝒵` is a family of pairwise compatible
polymers (a family of components in the graph of the walls,
`Cubes.compat_notSim_iff_isComponentFamily`), each compatible with every member of `𝔐`. -/
structure IsCompatibleFamily (𝔐 𝒵 : Finset (Finset (Fin 4 → ZMod m))) : Prop where
  /-- The members are pairwise compatible polymers. -/
  isComponentFamily : (wallGraph (ZMod m)).IsComponentFamily 𝒵
  /-- Each member is compatible with every member of `𝔐`. -/
  separated : ∀ Z ∈ 𝒵, ∀ M ∈ 𝔐, (wallGraph (ZMod m)).Separated (Z : Set (Fin 4 → ZMod m)) M

/-- **The members of `P` compatible with every member of `𝔐`** (Core, `lem:marked-expansion`:
the polymers "compatible with every member of `𝔐`", over which `Ξ(𝔐)` is the polymer sum).  The
hard-core gas of the polymers compatible with a family is `HardCoreGas.compatibleWith`
(`Cluster/HardCoreGas.lean`); here `𝔐` need not consist of polymers of `P`. -/
noncomputable def compatibleWith (P 𝔐 : Finset (Finset (Fin 4 → ZMod m))) :
    Finset (Finset (Fin 4 → ZMod m)) := by
  classical
  exact {Z ∈ P | ∀ M ∈ 𝔐, (wallGraph (ZMod m)).Separated (Z : Set (Fin 4 → ZMod m)) M}

variable {D} {Z C : Finset (Fin 4 → ZMod m)} {𝔐 𝒵 P : Finset (Finset (Fin 4 → ZMod m))}

@[simp]
theorem mem_compatibleWith :
    Z ∈ compatibleWith P 𝔐 ↔
      Z ∈ P ∧ ∀ M ∈ 𝔐, (wallGraph (ZMod m)).Separated (Z : Set (Fin 4 → ZMod m)) M := by
  classical
  rw [compatibleWith, mem_filter]

theorem compatibleWith_subset : compatibleWith P 𝔐 ⊆ P := fun _ h ↦ (mem_compatibleWith.1 h).1

@[simp]
theorem compatibleWith_empty : compatibleWith P ∅ = P := by
  ext; simp

/-- **Without marks the only family of marked polymers is `∅`** (Core, `eq:marked-polymer-sum`:
"for `𝔊 = ∅` this is `eq:fluctuation-polymers`"): a marked polymer has a nonempty set of
marks. -/
theorem isMarkedFamily_iff_eq_empty [IsEmpty 𝔊] : IsMarkedFamily D 𝔐 ↔ 𝔐 = ∅ := by
  refine ⟨fun h ↦ eq_empty_of_forall_notMem fun M hM ↦ ?_, ?_⟩
  · obtain ⟨x, -⟩ := (h.isMarkedPolymer M hM).2
    exact isEmptyElim x
  · rintro rfl
    exact ⟨by simp, by simp, isEmptyElim⟩

/-- **Without marks a sum over the families of marked polymers is its term at `∅`**
(`isMarkedFamily_iff_eq_empty`). -/
theorem sum_isMarkedFamily_of_isEmpty [NeZero m] [IsEmpty 𝔊] {M : Type*} [AddCommMonoid M]
    [DecidablePred (IsMarkedFamily D)] (f : Finset (Finset (Fin 4 → ZMod m)) → M) :
    ∑ 𝔐 with IsMarkedFamily D 𝔐, f 𝔐 = f ∅ := by
  rw [show ({𝔐 | IsMarkedFamily D 𝔐} : Finset _) = {∅} by ext; simp [isMarkedFamily_iff_eq_empty],
    sum_singleton]

theorem mem_markedClasses :
    C ∈ markedClasses D Z ↔ C ∈ (linkedClasses D Z).parts ∧ (marksIn D C).Nonempty :=
  mem_filter

theorem mem_unmarkedClasses :
    C ∈ unmarkedClasses D Z ↔ C ∈ (linkedClasses D Z).parts ∧ marksIn D C = ∅ := by
  classical
  rw [unmarkedClasses, mem_filter]

/-- The marked and the unmarked classes are all the linked classes. -/
theorem markedClasses_union_unmarkedClasses (D : 𝔊 → Finset (Fin 4 → ZMod m))
    (Z : Finset (Fin 4 → ZMod m)) :
    markedClasses D Z ∪ unmarkedClasses D Z = (linkedClasses D Z).parts := by
  ext C
  rw [mem_union, mem_markedClasses, mem_unmarkedClasses, ← not_nonempty_iff_eq_empty]
  tauto

/-- `Z` is the union of its marked and its unmarked classes. -/
theorem sup_markedClasses_union_sup_unmarkedClasses (D : 𝔊 → Finset (Fin 4 → ZMod m))
    (Z : Finset (Fin 4 → ZMod m)) :
    (markedClasses D Z).sup id ∪ (unmarkedClasses D Z).sup id = Z := by
  rw [← sup_union, markedClasses_union_unmarkedClasses]
  exact (linkedClasses D Z).sup_parts

/-- A marked and an unmarked class are compatible. -/
theorem separated_of_mem_unmarkedClasses_of_mem_markedClasses {M : Finset (Fin 4 → ZMod m)}
    (hC : C ∈ unmarkedClasses D Z) (hM : M ∈ markedClasses D Z) :
    (wallGraph (ZMod m)).Separated (C : Set (Fin 4 → ZMod m)) M :=
  (separated_of_mem_parts_linkedClasses (mem_unmarkedClasses.1 hC).1 (mem_markedClasses.1 hM).1
    fun h ↦ (mem_markedClasses.1 hM).2.ne_empty (h ▸ (mem_unmarkedClasses.1 hC).2)).1

/-- **The union of the marked classes and that of the unmarked classes are compatible.** -/
theorem separated_sup_markedClasses_sup_unmarkedClasses (D : 𝔊 → Finset (Fin 4 → ZMod m))
    (Z : Finset (Fin 4 → ZMod m)) :
    (wallGraph (ZMod m)).Separated (((markedClasses D Z).sup id : Finset _) : Set _)
      ((unmarkedClasses D Z).sup id : Finset _) :=
  separated_sup_left.2 fun _ hM ↦ separated_sup_right.2 fun _ hC ↦
    (separated_of_mem_unmarkedClasses_of_mem_markedClasses hC hM).symm

section Classes

variable (hD : ∀ x, D x ⊆ Z)
include hD

/-- **The unmarked classes are components** of a union `Z ⊇ D^#` (Core, the proof of
`lem:fluctuation-identity`(iv): "a class `C` with `𝔊(C) = ∅` is a single component"). -/
theorem unmarkedClasses_subset_components : unmarkedClasses D Z ⊆ components Z := fun _ hC ↦
  mem_components_of_marksIn_eq_empty hD (mem_unmarkedClasses.1 hC).1 (mem_unmarkedClasses.1 hC).2

/-- **The unmarked classes of a union `Z ⊇ D^#` are pairwise compatible polymers.** -/
theorem isComponentFamily_unmarkedClasses [NeZero m] :
    (wallGraph (ZMod m)).IsComponentFamily (unmarkedClasses D Z) :=
  ⟨fun _ hC ↦ isConn_of_mem_components (unmarkedClasses_subset_components hD hC),
    fun _ hC _ hC' h ↦
      (separated_of_mem_parts_linkedClasses (mem_unmarkedClasses.1 hC).1
        (mem_unmarkedClasses.1 hC').1 h).1⟩

/-- **The marked classes of a union `Z ⊇ D^#` form a family of marked polymers** (Core, the proof
of `lem:fluctuation-identity`(iv): "a class with `𝔊(C) ≠ ∅` is a marked polymer; the sets `𝔊(C)`
form a partition of `𝔊`; and the classes are pairwise compatible"). -/
theorem isMarkedFamily_markedClasses (hne : ∀ x, (D x).Nonempty) :
    IsMarkedFamily D (markedClasses D Z) := by
  refine ⟨fun _ hM ↦ isMarkedPolymer_of_mem_parts (mem_markedClasses.1 hM).1
      (mem_markedClasses.1 hM).2,
    fun _ hM _ hM' h ↦ (separated_of_mem_parts_linkedClasses (mem_markedClasses.1 hM).1
      (mem_markedClasses.1 hM').1 h).1, fun x ↦ ?_⟩
  obtain ⟨C, ⟨hC, hx⟩, hu⟩ := existsUnique_mem_marksIn (hD x) (hne x)
  exact ⟨C, ⟨mem_markedClasses.2 ⟨hC, x, hx⟩, hx⟩, fun C' ⟨hC', hx'⟩ ↦
    hu C' ⟨(mem_markedClasses.1 hC').1, hx'⟩⟩

/-- `D^#` lies in the union of the marked classes of a union `Z ⊇ D^#`. -/
theorem subset_sup_markedClasses (hne : ∀ x, (D x).Nonempty) (x : 𝔊) :
    D x ⊆ (markedClasses D Z).sup id := by
  obtain ⟨C, ⟨hC, hx⟩, -⟩ := (isMarkedFamily_markedClasses hD hne).existsUnique_mem_marksIn x
  exact (mem_marksIn.1 hx).trans (le_sup (f := id) hC)

end Classes

/-! ### The classes of the union of a pair `(𝔐, 𝒵)` -/

section Pair

variable (h𝔐 : IsMarkedFamily D 𝔐) (h𝒵 : IsCompatibleFamily 𝔐 𝒵)
include h𝔐 h𝒵

/-- A member of `𝔐 ∪ 𝒵` which meets a member `M` of `𝔐` is `M`. -/
theorem IsMarkedFamily.eq_of_not_disjoint {M : Finset (Fin 4 → ZMod m)} (hC : C ∈ 𝔐 ∪ 𝒵)
    (hM : M ∈ 𝔐) (h : ¬Disjoint C M) : C = M := by
  rcases mem_union.1 hC with hC | hC
  · by_contra hne
    exact h (disjoint_coe.1 (h𝔐.pairwise_separated hC hM hne).disjoint)
  · exact absurd (disjoint_coe.1 (h𝒵.separated C hC M hM).disjoint) h

/-- **The members of a pair `(𝔐, 𝒵)` are the components of their union in the graph of the
linking** (Core, the proof of `lem:fluctuation-identity`(iv): "a set `D_G` has cubes only in the
member `M` with `G ∈ 𝔊(M)`, members sharing no cube"). -/
theorem IsMarkedFamily.isComponentFamily_union : (linkGraph D).IsComponentFamily (𝔐 ∪ 𝒵) := by
  classical
  refine ⟨fun C hC ↦ (mem_union.1 hC).elim (fun hC ↦ (h𝔐.isMarkedPolymer C hC).1)
    fun hC ↦ IsConn.connected_induce_linkGraph (h𝒵.isComponentFamily.1 C hC),
    fun C hC C' hC' hCC' ↦ ?_⟩
  dsimp only
  rw [linkGraph, separated_sup_fromSets_iff]
  refine ⟨?_, fun x ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩ ↦ ?_⟩
  · rcases mem_union.1 hC with hC₁ | hC₁ <;> rcases mem_union.1 hC' with hC₂ | hC₂
    · exact h𝔐.pairwise_separated hC₁ hC₂ hCC'
    · exact (h𝒵.separated C' hC₂ C hC₁).symm
    · exact h𝒵.separated C hC₁ C' hC₂
    · exact h𝒵.isComponentFamily.2 hC₁ hC₂ hCC'
  · obtain ⟨M, ⟨hM, hxM⟩, -⟩ := h𝔐.existsUnique_mem_marksIn x
    have hDM := mem_marksIn.1 hxM
    exact hCC' ((h𝔐.eq_of_not_disjoint h𝒵 hC hM (not_disjoint_iff.2 ⟨a, ha, hDM hax⟩)).trans
      (h𝔐.eq_of_not_disjoint h𝒵 hC' hM (not_disjoint_iff.2 ⟨b, hb, hDM hbx⟩)).symm)

/-- **The linked classes of the union of a pair `(𝔐, 𝒵)` are its members.** -/
theorem IsMarkedFamily.parts_linkedClasses_sup :
    (linkedClasses D ((𝔐 ∪ 𝒵).sup id)).parts = 𝔐 ∪ 𝒵 :=
  parts_componentsIn_sup (h𝔐.isComponentFamily_union h𝒵)

variable (hne : ∀ x, (D x).Nonempty)
include hne

/-- A member of `𝒵` contains no set `D_G`. -/
theorem IsMarkedFamily.marksIn_eq_empty (hC : C ∈ 𝒵) : marksIn D C = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  obtain ⟨M, ⟨hM, hxM⟩, -⟩ := h𝔐.existsUnique_mem_marksIn x
  obtain ⟨a, ha⟩ := hne x
  exact disjoint_left.1 (disjoint_coe.1 (h𝒵.separated C hC M hM).disjoint) (mem_marksIn.1 hx ha)
    (mem_marksIn.1 hxM ha)

/-- **The marked classes of the union of a pair `(𝔐, 𝒵)` are the members of `𝔐`.** -/
theorem IsMarkedFamily.markedClasses_sup : markedClasses D ((𝔐 ∪ 𝒵).sup id) = 𝔐 := by
  ext C
  rw [mem_markedClasses, h𝔐.parts_linkedClasses_sup h𝒵, mem_union]
  refine ⟨fun ⟨hC, hCm⟩ ↦ hC.resolve_right fun hC ↦
      hCm.ne_empty (h𝔐.marksIn_eq_empty h𝒵 hne hC),
    fun hC ↦ ⟨.inl hC, marksIn_nonempty_iff.2 (h𝔐.isMarkedPolymer C hC).2⟩⟩

/-- **The unmarked classes of the union of a pair `(𝔐, 𝒵)` are the members of `𝒵`.** -/
theorem IsMarkedFamily.unmarkedClasses_sup : unmarkedClasses D ((𝔐 ∪ 𝒵).sup id) = 𝒵 := by
  ext C
  rw [mem_unmarkedClasses, h𝔐.parts_linkedClasses_sup h𝒵, mem_union]
  refine ⟨fun ⟨hC, hCm⟩ ↦ hC.resolve_left fun hC ↦
      (marksIn_nonempty_iff.2 (h𝔐.isMarkedPolymer C hC).2).ne_empty hCm,
    fun hC ↦ ⟨.inr hC, h𝔐.marksIn_eq_empty h𝒵 hne hC⟩⟩

end Pair

/-! ### The bijection -/

open scoped Classical in
/-- **The bijection behind `eq:marked-polymer-sum`** (Core, the proof of
`lem:fluctuation-identity`(iv): "this bijection between the unions `Z` and the pairs `(𝔐, 𝒵)`"):
for a family `D` of nonempty unions of cubes and a set `P` of unions of cubes, a sum over the
unions `Z ⊇ D^#` whose unmarked classes belong to `P` of a function `F` of the marked and the
unmarked classes of `Z` is the sum of `F` over the pairs `(𝔐, 𝒵)` of a family `𝔐` of marked
polymers (`IsMarkedFamily`) and a family `𝒵 ⊆ P` of pairwise compatible polymers compatible with
every member of `𝔐` (`IsCompatibleFamily`).  A union goes to its marked and its unmarked
classes, a pair to the union of its members. -/
theorem sum_markedClasses_eq_sum_isMarkedFamily [NeZero m] (hne : ∀ x, (D x).Nonempty)
    (P : Finset (Finset (Fin 4 → ZMod m))) {V : Type*} [AddCommMonoid V]
    (F : Finset (Finset (Fin 4 → ZMod m)) → Finset (Finset (Fin 4 → ZMod m)) → V) :
    ∑ Z with (∀ x, D x ⊆ Z) ∧ unmarkedClasses D Z ⊆ P,
        F (markedClasses D Z) (unmarkedClasses D Z) =
      ∑ 𝔐 with IsMarkedFamily D 𝔐, ∑ 𝒵 ∈ P.powerset with IsCompatibleFamily 𝔐 𝒵, F 𝔐 𝒵 := by
  rw [sum_sigma']
  refine sum_nbij' (fun Z ↦ ⟨markedClasses D Z, unmarkedClasses D Z⟩)
    (fun p ↦ (p.1 ∪ p.2).sup id) (fun Z hZ ↦ ?_) (fun p hp ↦ ?_) (fun Z _ ↦ ?_) (fun p hp ↦ ?_)
    fun _ _ ↦ rfl
  · obtain ⟨hD, hP⟩ := (mem_filter.1 hZ).2
    refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, isMarkedFamily_markedClasses hD hne⟩,
      mem_filter.2 ⟨mem_powerset.2 hP, isComponentFamily_unmarkedClasses hD,
        fun _ hC _ hM ↦ separated_of_mem_unmarkedClasses_of_mem_markedClasses hC hM⟩⟩
  · obtain ⟨h𝔐, h𝒵⟩ := mem_sigma.1 hp
    obtain ⟨hP, h𝒵⟩ := mem_filter.1 h𝒵
    have h𝔐 := (mem_filter.1 h𝔐).2
    refine mem_filter.2 ⟨mem_univ _, fun x ↦ ?_, ?_⟩
    · obtain ⟨M, ⟨hM, hx⟩, -⟩ := h𝔐.existsUnique_mem_marksIn x
      exact (mem_marksIn.1 hx).trans (le_sup (f := id) (mem_union_left _ hM))
    · rw [h𝔐.unmarkedClasses_sup h𝒵 hne]
      exact mem_powerset.1 hP
  · exact (sup_union).trans (sup_markedClasses_union_sup_unmarkedClasses D Z)
  · obtain ⟨h𝔐, h𝒵⟩ := mem_sigma.1 hp
    have h𝒵 := (mem_filter.1 h𝒵).2
    have h𝔐 := (mem_filter.1 h𝔐).2
    exact Sigma.ext (h𝔐.markedClasses_sup h𝒵 hne) (heq_of_eq (h𝔐.unmarkedClasses_sup h𝒵 hne))

/-! ### The polymer sum `Ξ(𝔐)` -/

omit [Fintype 𝔊] in
open scoped Classical in
/-- **The sum over the families `𝒵` of a pair `(𝔐, 𝒵)` is a polymer sum** (Core, the proof of
`lem:marked-expansion`: "`Ξ(𝔐)` is the sum of `Π_{Z ∈ 𝒵} 𝖧_∅(Z)` over the finite sets `𝒵` of
pairwise compatible polymers […] compatible with every member of `𝔐`"): for a set `P` of
polymers, the sum over the families `𝒵 ⊆ P` of pairwise compatible polymers compatible with every
member of `𝔐` is the polymer sum `Ξ` on the members of `P` compatible with every member of `𝔐`. -/
theorem sum_isCompatibleFamily_eq_polymerSum (P : Finset (Finset (Fin 4 → ZMod m)))
    (hP : ∀ Z ∈ P, IsConn Z) (H : Finset (Fin 4 → ZMod m) → ℂ)
    (𝔐 : Finset (Finset (Fin 4 → ZMod m))) :
    ∑ 𝒵 ∈ P.powerset with IsCompatibleFamily 𝔐 𝒵, ∏ Z ∈ 𝒵, H Z =
      polymerSum (compatibleWith P 𝔐) fun Z ↦ H Z := by
  rw [polymerSum_eq_sum_isComponentFamily _ fun Z hZ ↦ hP Z (compatibleWith_subset hZ)]
  refine sum_congr (ext fun 𝒵 ↦ ?_) fun _ _ ↦ rfl
  rw [mem_filter, mem_filter, mem_powerset, mem_powerset]
  simp only [subset_iff, mem_compatibleWith]
  exact ⟨fun ⟨h𝒵P, h𝒵⟩ ↦ ⟨fun Z hZ ↦ ⟨h𝒵P hZ, h𝒵.separated Z hZ⟩, h𝒵.isComponentFamily⟩,
    fun ⟨h𝒵P, h𝒵⟩ ↦ ⟨fun Z hZ ↦ (h𝒵P hZ).1, h𝒵, fun Z hZ ↦ (h𝒵P hZ).2⟩⟩

end Cubes

end CoreLean.WilsonLoop
