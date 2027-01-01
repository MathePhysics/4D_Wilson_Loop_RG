module

public import CoreLean.WilsonLoop.Proof.DressedLoopClass
public import CoreLean.WilsonLoop.Proof.ProductionBound
public import CoreLean.WilsonLoop.Proof.StepGroup
import CoreLean.WilsonLoop.Core.CubeUnionTwoGrids
import CoreLean.WilsonLoop.ForMathlib.Data.Set.Countable

/-!
# Tags of the groups of a step — [WL] `def:groups-of-step`, `cor:production-bound`

[WL] distinguishes the groups of the step `k + 1` by their constituents. A group of a term
(`TermGroup`) records only a geometry, a size and a tag in `ℕ`. When the old form has countably many
groups, the groups of the step are countable, so that they can be given distinct tags.

## Main statements

* `StepGroup.countable_of_groups`: the groups of the step are countable if those of the old form
  are.
* `StepGroup.exists_injective_toTaggedGroup`: there are distinct tags for the groups of the step,
  and the tagged groups are then distinct.
* `StepGroup.isMadeAt_iff_toTaggedGroup`: a group of the step is made at a place iff it is not a
  single old member and its tagged group is made at that place.

## Implementation notes

The type `TermGroup` is not countable, since the size of a tagged group is any real number at
least `1`. The groups of the old form which occur in a group of the step, as members, in the
clusters of the old occurrences, or as the members touched by a marked polymer, belong to the old
form; this confines the constituents to a countable set.

## References

[WL] `sec:dressed-loops`, `def:groups-of-step`, `prop:regrouping`, `lem:group-covering`,
`cor:production-bound`, `eq:size-bound`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

namespace MarkedConstituent

variable {n : ℕ} {g G : CubeGrid n} {Q : Type*}

/-- The marked polymers whose touched members lie in a countable set are countable: their other
data are finite families of cubes ([WL] `def:groups-of-step`). -/
theorem countable_setOf_touched_subset {S : Set Q} (hS : S.Countable) :
    {M : MarkedConstituent g G Q | (M.touched : Set Q) ⊆ S}.Countable := by
  let data (M : MarkedConstituent g G Q) := (M.touched, M.polymer, M.components, M.links, M.vacuum)
  have hdata : Function.Injective data := fun M M' h ↦ by
    simp only [data, Prod.mk.injEq] at h
    exact MarkedConstituent.ext h.2.1 h.2.2.1 h.1 h.2.2.2.1 h.2.2.2.2
  refine (((hS.setOf_finset_subset).prod Set.countable_univ).preimage hdata).mono ?_
  exact fun M hM ↦ ⟨hM, Set.mem_univ _⟩

end MarkedConstituent

namespace StepGroup

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}

section Countable

variable (F : DressedLoopForm t γ (d := d)) (hk : k + 1 ≤ C.k)
  (P : Finset (Finset (C.pi (k + 1) hk).Idx))

/-- The constituents which occur in the groups of the step are countable if the groups of the old
form are ([WL] `def:groups-of-step`): the old groups recorded by a constituent belong to the old
form. -/
theorem countable_setOf_mem_constituents (h : F.groups.Countable) :
    {u | ∃ A : StepGroup hk F P, u ∈ A.constituents}.Countable := by
  have hΓ : {Γ : Multiset (TermGroup C γ t.label.ord_le) | ∀ W ∈ Γ, W ∈ F.groups}.Countable := by
    have := h.to_subtype
    refine (Set.countable_range (Multiset.map ((↑) : F.groups → _))).mono fun Γ hΓ ↦ ?_
    lift Γ to Multiset F.groups using hΓ
    exact ⟨Γ, rfl⟩
  refine (((h.image Sum.inl).union ((hΓ.prod (Set.countable_univ (α := ℕ))).image
    Sum.inr)).image Sum.inl |>.union
      ((MarkedConstituent.countable_setOf_touched_subset h).image Sum.inr)).mono ?_
  rintro ((W | v) | M) ⟨A, hu⟩
  · exact .inl ⟨_, .inl ⟨W, A.mem_groups W hu, rfl⟩, rfl⟩
  · exact .inl ⟨_, .inr ⟨v, ⟨fun W hW ↦ F.madeGroups_subset
      ((A.isTerm.isValidConstituent_inl_inr hu).2.2 W hW), Set.mem_univ _⟩, rfl⟩, rfl⟩
  · exact .inr ⟨M, fun W hW ↦ A.mem_groups W
      (A.isTerm.touchingValid.mem_of_mem_touched M hu W hW), rfl⟩

/-- **The groups of the step are countable** if the groups of the old form are ([WL]
`def:groups-of-step`): a group is determined by the finite set of its constituents. -/
theorem countable_of_groups (h : F.groups.Countable) : Countable (StepGroup hk F P) := by
  have hinj : Function.Injective (constituents : StepGroup hk F P → _) := fun _ _ ↦ StepGroup.ext
  refine Set.countable_univ_iff.1 (((countable_setOf_mem_constituents F hk
    P h).setOf_finset_subset.preimage hinj).mono ?_)
  exact fun A _ u hu ↦ ⟨A, hu⟩

/-- **Distinct tags for the groups of the step** ([WL] `sec:dressed-loops`(a),
`def:groups-of-step`): if the old form has countably many groups, the groups of the step have
distinct tags in `ℕ`, and their tagged groups, made at the step `k + 1` with the geometric size,
are then distinct, also for groups of equal geometry. -/
theorem exists_injective_toTaggedGroup [Finite κ] (h : F.groups.Countable) :
    ∃ tag : StepGroup hk F P → ℕ, Function.Injective tag ∧
      Function.Injective fun A : StepGroup hk F P ↦
        (⟨Fin.last k, A.toInsertionGroup.toTaggedGroup (tag A) C.M⟩ : TermGroup C γ hk) := by
  have := countable_of_groups F hk P h
  obtain ⟨tag, htag⟩ := Countable.exists_injective_nat (StepGroup hk F P)
  exact ⟨tag, htag, fun A A' hA ↦ htag (congrArg (fun W : TermGroup C γ hk ↦ W.2.tag) hA)⟩

end Countable

variable {F : DressedLoopForm t γ (d := d)} {hk : k + 1 ≤ C.k}
  {P : Finset (Finset (C.pi (k + 1) hk).Idx)}

/-- **The groups made at the step, after tagging** ([WL] `cor:production-bound`, the sum over the
groups "at `p`"): a group of the step is made at the traversal or cube `p` iff it does not consist
of a single old member and its tagged group, with any tag, is at `p`. The condition on the members
is not seen by the tagged group. -/
theorem isMadeAt_iff_toTaggedGroup [Finite κ] (A : StepGroup hk F P) (i : ℕ)
    (p : (κ × ℕ) ⊕ (C.pi (k + 1) hk).Idx) :
    A.IsMadeAt p ↔ ¬ A.IsSingleMember ∧
      TermGroup.IsMadeAt
        (⟨Fin.last k, A.toInsertionGroup.toTaggedGroup i C.M⟩ : TermGroup C γ hk) p := by
  refine and_congr_right fun _ ↦ ?_
  rcases p with 𝔫 | Δ
  · exact (and_iff_right rfl).symm
  · refine Iff.trans ?_ (and_iff_right rfl).symm
    refine Iff.trans ?_ (CubeGrid.sites_subset_unionSites_iff (dvd_refl _)).symm
    rw [← CubeGrid.cubeOf_centre_eq_parent (dvd_refl _), CubeGrid.cubeOf_centre]
    rfl

end StepGroup

end CoreLean.WilsonLoop
