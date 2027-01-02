module

public import CoreLean.WilsonLoop.Cluster.HardCoreGas
public import CoreLean.WilsonLoop.Proof.GroupFamilyWord
import CoreLean.WilsonLoop.Proof.MarkedComponentContact

/-!
# The gas of the groups of the step — [WL] `def:groups-of-step`, `lem:group-covering`(v)

The groups of the step `k + 1` interact only through the hard core of their compatibility. They
are therefore the polymers of a hard-core gas, for any activities. Incompatible groups are in
contact: their domains have a common cube of `π_{k+1}`.

## Main definitions

* `TermConstituent.SourceSeparated`: the source's compatibility clauses for a pair of constituents.
* `StepGroup.Incompatible`: the incompatibility of two groups of the step.
* `StepGroup.gas`: the hard-core gas of the groups of the step with given activities.

## Main statements

* `StepGroup.incompatible_iff_source`: the hard core agrees with [WL] `def:groups-of-step`.
* `StepGroup.isCompatibleFamily_iff_compat`: the sets of pairwise compatible groups of
  `prop:regrouping` are the compatible families of the gas.
* `StepGroup.bodyCubes_meet_of_not_separated`: two constituents for which a clause of the
  compatibility fails have a common body cube.
* `StepGroup.not_disjoint_domain_of_incompatible`: the domains of incompatible groups have a
  common cube.

## Implementation notes

The source asks for a common point of the closed domains. We prove that they share a cube,
which is stronger.

`StepGroup.bodyCubes_meet` concerns tied constituents of one group. Here the constituents belong
to two groups, and a marked polymer of the one does not list a member of the other among its
touched members (`MarkedConstituent.touched`), even when one of its components touches that member.
The common cube then comes from the enlargements of the components, which the marked polymer covers
(`CubeGrid.TouchesSites.not_disjoint_cover_enlarge_meeting`).

## References

[WL] `def:groups-of-step`, `prop:regrouping`, `eq:bodies`, `lem:group-covering`(v),
`lem:root-bound`.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open TermConstituent

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

/-- Marked polymers for which a clause of the compatibility fails have supports which share a cube
or a wall ([WL] `lem:group-covering`(v)). -/
theorem TermConstituent.notSim_support_of_not_separated
    {M M' : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}
    {Inc R : TermGroup C γ hk → TermGroup C γ hk → Prop}
    (h : ¬Separated Inc R (.inr M) (.inr M')) : PolymerGrid.NotSim M.support M'.support := by
  simp only [Separated, not_and_or, not_not, not_forall] at h
  rcases h with h | ⟨o, ho, Z, hZ, h⟩
  · exact h.mono M.domain_subset_support M'.domain_subset_support
  · exact h.mono ((Multiset.le_sup hZ).trans (M.sup_subset_support_of_mem_vacuum ho))
      M'.polymer_subset_support

/-- The constituent clauses of [WL] `def:groups-of-step` in one order. For a marked polymer
and a member the source tests their domains alone. All other pairs have the same test as
`Separated`, with members compared by compatibility at the preceding step. -/
def TermConstituent.SourceSeparated (Inc : TermGroup C γ hk → TermGroup C γ hk → Prop) :
    TermConstituent γ hk hk' → TermConstituent γ hk hk' → Prop
  | .inr M, .inl (.inl W) => ¬M.DomainMeetsSites W.body
  | u, v => Separated Inc (fun W W' ↦ ¬Inc W W') u v

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}

namespace StepGroup

/-! ### The gas -/

/-- Incompatibility of groups of the step in [WL] `def:groups-of-step`. Disjoint arc sets
force disjoint constituent sets, and compatibility of the domains excludes touching by a
component. Thus the two explicit tests in the definition and in `GroupsCompatible` add no
restriction (`incompatible_iff_source`). -/
def Incompatible (A B : StepGroup hk' F P) : Prop :=
  ¬(Disjoint A.constituents B.constituents ∧
    GroupsCompatible F.Incompatible (fun W W' ↦ ¬F.Incompatible W W')
      (A.constituents : Set (TermConstituent γ t.label.ord_le hk')) B.constituents)

/-- A group of the step is incompatible with itself, as its arc set is nonempty
([WL] `def:groups-of-step`). -/
theorem Incompatible.refl (A : StepGroup hk' F P) : A.Incompatible A :=
  fun h ↦ A.arcSet_nonempty.ne_empty (disjoint_self.1 h.2.1)

/-- The incompatibility of groups of the step is symmetric ([WL] `def:groups-of-step`). -/
theorem Incompatible.symm {A B : StepGroup hk' F P} (h : A.Incompatible B) : B.Incompatible A :=
  fun hc ↦ h ⟨hc.1.symm, hc.2.symm⟩

/-- **The gas of the groups of the step** ([WL] `prop:regrouping`), with the activities `c`. -/
def gas (c : StepGroup hk' F P → ℂ) : HardCoreGas (StepGroup hk' F P) where
  Incompatible := Incompatible
  incompatible_refl := Incompatible.refl
  incompatible_symm _ _ := Incompatible.symm
  activity := c

@[simp] theorem gas_incompatible (c : StepGroup hk' F P → ℂ) {A B : StepGroup hk' F P} :
    (gas c).Incompatible A B ↔ A.Incompatible B := Iff.rfl

@[simp] theorem gas_activity (c : StepGroup hk' F P → ℂ) (A : StepGroup hk' F P) :
    (gas c).activity A = c A := rfl

/-- The finite sets of pairwise compatible groups in [WL] `prop:regrouping` are exactly
the compatible families of the hard-core gas. -/
theorem isCompatibleFamily_iff_compat
    [DecidableEq (TermConstituent γ t.label.ord_le hk')] (𝔅 : Finset (StepGroup hk' F P)) :
    IsCompatibleFamily 𝔅 ↔ Cluster.Compat Incompatible 𝔅 := by
  refine (isCompatibleFamily_iff 𝔅).trans ?_
  simp only [Cluster.compat_iff_pairwise, Incompatible, not_not]

/-- Compatibility in [WL] `prop:regrouping` expressed on the sets of constituents. -/
theorem isGroupFamily_image_constituents_iff
    [DecidableEq (TermConstituent γ t.label.ord_le hk')] (𝔅 : Finset (StepGroup hk' F P)) :
    IsGroupFamily F.Incompatible (fun W W' ↦ ¬F.Incompatible W W')
        (IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P))
        (𝔅.image StepGroup.constituents) ↔
      Cluster.Compat Incompatible 𝔅 :=
  isCompatibleFamily_iff_compat 𝔅

/-! ### The source clauses -/

/-- In the proof of [WL] `prop:regrouping` a component touching a member forces domain
contact (tie (i)). The same argument works for any set of sites. -/
theorem domainMeetsSites_of_touchesSites {A : StepGroup hk' F P} {M}
    (hM : .inr M ∈ A.constituents) {S : Finset (Site C.size)} (h : M.TouchesSites S) :
    M.DomainMeetsSites S := by
  obtain ⟨Y, hY, hYS⟩ := h
  obtain ⟨Δ, hΔ, hΔS⟩ := not_disjoint_iff.1
    (hYS.not_disjoint_cover_enlarge_meeting (C.pi_side_dvd_pi_of_le (Nat.le_succ k) hk'))
  obtain ⟨x, hx, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hΔS
  have hxM := M.polymer_subset_domain ((A.isTerm.isMarked hM).cover_enlarge_subset hY hΔ)
  exact ⟨x, CubeGrid.mem_unionSites.2 hxM, x, hx, Or.inl rfl⟩

/-- For constituents of a step group, the extra touching test in `Separated` follows from
the domain test of [WL] `def:groups-of-step` by the argument of `prop:regrouping`. -/
theorem separated_iff_source {A : StepGroup hk' F P} {u v} (hu : u ∈ A.constituents) :
    Separated F.Incompatible (fun W W' ↦ ¬F.Incompatible W W') u v ↔
      SourceSeparated F.Incompatible u v := by
  rcases u with _ | M
  · rfl
  rcases v with (W | _) | _ <;> try rfl
  exact and_iff_left_of_imp (mt (domainMeetsSites_of_touchesSites hu))

/-! ### Contact of incompatible groups -/

variable [Fintype κ] {Λ : ℝ} {π : ∀ c, UnitaryRep G (d c)}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}
  {A B : StepGroup hk' F P}

open CubeGrid Cubes in
/-- Two constituents of groups of the step for which a clause of the compatibility fails have a
common body cube ([WL] `lem:group-covering`(v)). -/
theorem bodyCubes_meet_of_not_separated (hF : F.IsDressed π c b a hG)
    {u v} (hu : u ∈ A.constituents) (hv : v ∈ B.constituents)
    (h : ¬Separated F.Incompatible (fun W W' ↦ ¬F.Incompatible W W') u v) :
    ¬Disjoint (bodyCubes u) (bodyCubes v) := by
  classical
  have old {W V} (hW : W ∈ F.groups) (hV : V ∈ F.groups) (hi : F.Incompatible W V) :
      ∃ Δ ∈ (C.pi (k + 1) hk').meeting W.body, Δ ∈ (C.pi (k + 1) hk').meeting V.body := by
    obtain ⟨x, hx, hxV⟩ := hF.exists_mem_body_of_incompatible hW hV hi
    exact ⟨_, mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hx, rfl⟩,
      mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hxV, rfl⟩⟩
  rcases u with ((W | o) | M) <;> rcases v with ((V | o') | M')
  case inr.inr =>
    obtain ⟨x, hx, y, hy, hxy⟩ := notSim_support_of_not_separated h
    exact not_disjoint_iff.2 ⟨y,
      mem_union_left _ (mem_enlarge.2 ⟨x, hx, touch_of_eq_or_adj hxy⟩),
      mem_union_left _ (subset_enlarge _ hy)⟩
  all_goals simp only [Separated, not_true_eq_false, not_not, not_and_or, not_forall] at h
  · exact not_disjoint_iff.2 (old (A.mem_groups W hu) (B.mem_groups V hv) h)
  · obtain ⟨q, hq, hi⟩ := h
    obtain ⟨Δ, hΔ, hΔV⟩ := old ((A.isTerm.isValidConstituent_inl_inr hu).2.2 q hq).1
      (B.mem_groups V hv) hi
    exact not_disjoint_iff.2 ⟨Δ, mem_biUnion.2 ⟨q, Multiset.mem_toFinset.2 hq, hΔ⟩, hΔV⟩
  · have hm := h.elim id (domainMeetsSites_of_touchesSites hu)
    exact fun hd ↦ M.not_disjoint_enlarge_support_meeting hm (hd.mono_left subset_union_left)
  · obtain ⟨q, hq, h⟩ := h
    obtain ⟨Δ, hΔ, hΔq⟩ := not_disjoint_iff.1 (M.not_disjoint_enlarge_support_meeting h)
    exact not_disjoint_iff.2 ⟨Δ, mem_union_left _ hΔ,
      mem_biUnion.2 ⟨q, Multiset.mem_toFinset.2 hq, hΔq⟩⟩

omit [Fintype κ] in
/-- Groups of the step with disjoint domains have disjoint arc sets: the cubes which meet a common
bond lie in both domains ([WL] `lem:group-covering`(v)). -/
theorem disjoint_arcSet_of_disjoint_domain [Finite κ]
    (h : Disjoint A.toInsertionGroup.domain B.toInsertionGroup.domain) :
    Disjoint ((mergeData F.Incompatible).arcSet A.constituents)
      ((mergeData F.Incompatible).arcSet B.constituents) := by
  refine Set.disjoint_left.2 fun p hp hp' ↦ ?_
  have hc := CubeGrid.cubeOf_site_mem_bondCubes (g := C.pi (k + 1) hk') ((γ p.1).get p.2)
  exact disjoint_left.1 h
    (A.toInsertionGroup.bondCubes_subset_domain (A.mem_places_toInsertionGroup.2 hp) hc)
    (B.toInsertionGroup.bondCubes_subset_domain (B.mem_places_toInsertionGroup.2 hp') hc)

omit [Fintype κ] in
/-- Groups of the step with disjoint arc sets have no common constituent, as every constituent has
a piece ([WL] `def:groups-of-step`). -/
theorem disjoint_constituents_of_disjoint_arcSet
    (h : Disjoint ((mergeData F.Incompatible).arcSet A.constituents)
      ((mergeData F.Incompatible).arcSet B.constituents)) :
    Disjoint A.constituents B.constituents := by
  refine disjoint_left.2 fun u hu hv ↦ ?_
  obtain ⟨p, hp⟩ := A.pieces_nonempty u hu
  exact Set.disjoint_left.1 h
    (ArcMergeData.pieces_subset_arcSet (D := mergeData F.Incompatible) (mem_coe.2 hu) hp)
    (ArcMergeData.pieces_subset_arcSet (D := mergeData F.Incompatible) (mem_coe.2 hv) hp)

omit [Fintype κ] in
/-- The hard core of [WL] `def:groups-of-step` is exactly the negation of disjoint arc
sets and the source's constituent clauses in both orders. -/
theorem incompatible_iff_source :
    A.Incompatible B ↔
      ¬(Disjoint ((mergeData F.Incompatible).arcSet A.constituents)
          ((mergeData F.Incompatible).arcSet B.constituents) ∧
        ∀ u ∈ A.constituents, ∀ v ∈ B.constituents,
          SourceSeparated F.Incompatible u v ∧ SourceSeparated F.Incompatible v u) := by
  apply not_congr
  constructor
  · rintro ⟨-, harc, h⟩
    exact ⟨harc, fun u hu v hv ↦
      (and_congr (separated_iff_source hu) (separated_iff_source hv)).mp (h u hu v hv)⟩
  · rintro ⟨harc, h⟩
    exact ⟨disjoint_constituents_of_disjoint_arcSet harc, harc, fun u hu v hv ↦
      (and_congr (separated_iff_source hu) (separated_iff_source hv)).mpr (h u hu v hv)⟩

/-- **Incompatible groups of the step are in contact** ([WL] `lem:group-covering`(v)): their
domains have a common cube of `π_{k+1}`. The source states a common point. -/
theorem not_disjoint_domain_of_incompatible (hF : F.IsDressed π c b a hG)
    (h : A.Incompatible B) :
    ¬Disjoint A.toInsertionGroup.domain B.toInsertionGroup.domain := by
  intro hd
  have harc := disjoint_arcSet_of_disjoint_domain hd
  refine h ⟨disjoint_constituents_of_disjoint_arcSet harc, harc, fun u hu v hv ↦ ⟨?_, ?_⟩⟩
  · by_contra hs
    exact bodyCubes_meet_of_not_separated hF hu hv hs
      (hd.mono (A.bodyCubes_subset_domain hu) (B.bodyCubes_subset_domain hv))
  · by_contra hs
    exact bodyCubes_meet_of_not_separated hF hv hu hs
      (hd.symm.mono (B.bodyCubes_subset_domain hv) (A.bodyCubes_subset_domain hu))

end StepGroup

end CoreLean.WilsonLoop
