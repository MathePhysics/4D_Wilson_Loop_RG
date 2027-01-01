module

public import CoreLean.WilsonLoop.Proof.ArcWordSplit
public import CoreLean.WilsonLoop.Proof.GroupInsertion
public import CoreLean.WilsonLoop.Proof.PreGroupingSum
public import CoreLean.WilsonLoop.Proof.RegroupingMajorant
public import CoreLean.WilsonLoop.Proof.TermTensorWeight
import Mathlib.LinearAlgebra.Multilinear.TensorProduct

/-!
# The word of a compatible family of groups of the step

## Main definitions

* `StepGroup.IsCompatibleFamily` tests compatibility on the constituent sets.
* `StepGroup.insertionFactors` indexes the untouched members and marked polymers.
* `PreGroupingTerm.word` contracts these factors in loop order on a base.

## Main statements

* `StepGroup.existsUnique_isCompatibleFamily` lifts a family of constituent sets
  with old members in the form to a unique compatible family.
* `StepGroup.IsCompatibleFamily.word_base` identifies the word of the base of the
  union with the word on the insertion factors.
* `StepGroup.IsCompatibleFamily.word_insertion_of_cyclic` evaluates the word of the
  insertions as the numerical factor times that word, for any cyclic functionals.
* `StepGroup.hasSum_word_insertion` converts the regrouped sum for this base word
  to the sum of insertion words.

## Implementation notes

The tilings of individual groups combine because their arc sets are disjoint. On
elementary tensors we can therefore refine all intervals at once. For arbitrary
tensors we index the inputs of the composed multilinear map by a group and one
of its factors. Each factor occurs exactly once.

The passage to the base removes the links and vacuum occurrences of each marked
polymer. This keeps its tensor intervals, so `IsArcFamily.word_image` applies.
`PreGroupingTerm.word_smul_marked` puts each reference exponential into its tensor
before contraction. The resulting family word admits the split of
`IsArcFamily.word_smul_transportTensor_add`.

## References

[WL] `eq:pre-grouping`, `def:groups-of-step`, `prop:regrouping`, `eq:regrouped`,
`eq:multilinear-split`.
-/

@[expose] public section

open Finset PiTensorProduct
open scoped Matrix.Norms.L2Operator TensorProduct

noncomputable section

namespace CoreLean.WilsonLoop

section Reindex

variable {κ Q Q' : Type*} [DecidableEq κ] [DecidableEq Q'] {s : Finset Q} {f : Q → Q'}

variable {p : κ → ℕ} {I : Q → Finset (Σ c, CyclicArc (p c))}
  {J : Q' → Finset (Σ c, CyclicArc (p c))} in
/-- Relabelling the members while keeping their intervals preserves an arc family
([WL] `prop:regrouping`). The nonempty disjoint intervals distinguish the labels. -/
theorem IsArcFamily.image (h : IsArcFamily I s) (hi : ∀ i, J (f i) = I i) :
    IsArcFamily J (s.image f) := by
  obtain rfl : J ∘ f = I := funext hi
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hj
    exact h.nonempty i hi
  · rw [coe_image]
    rintro _ ⟨_, hx, rfl⟩ _ ⟨_, hy, rfl⟩ hne
    exact h.pairwiseDisjoint_ints hx hy (fun e ↦ hne (congrArg f e))
  · rw [image_biUnion]
    exact h.isDisjointArcs

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [Fintype κ] {β : Type*} {γ : κ → List β}
  {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)]
  {I : Q → Finset (Σ c, CyclicArc (γ c).length)}
  {J : Q' → Finset (Σ c, CyclicArc (γ c).length)}

/-- Relabelling the members preserves the word when it preserves intervals and tensors
([WL] `prop:regrouping`). The functionals need not be cyclic. -/
theorem IsArcFamily.word_image (h : IsArcFamily I s) (hi : ∀ i, J (f i) = I i)
    (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (u : ∀ c, β → 𝒜 c)
    (Y : ∀ i, ⨂[𝕜] a : I i, 𝒜 a.1.1) (Z : ∀ j, ⨂[𝕜] a : J j, 𝒜 a.1.1)
    (hY : ∀ i ∈ s, HEq (Z (f i)) (Y i)) :
    (h.image hi).word τ u (fun j ↦ Z j.1) = h.word τ u (fun i ↦ Y i.1) := by
  obtain rfl : J ∘ f = I := funext hi
  have hf : Set.InjOn f s := by
    intro i hi j hj he
    obtain ⟨a, ha⟩ := h.nonempty i hi
    exact h.pairwiseDisjoint_ints.elim_finset hi hj a ha
      (by simpa only [Function.comp_apply, he] using ha)
  have hb : Set.BijOn f s (s.image f) := by
    rw [coe_image]
    exact hf.bijOn_image
  let w := (MultilinearMap.domDomCongrLinearEquiv' ℕ (RingHom.id 𝕜)
    (fun j : s.image f ↦ ⨂[𝕜] a : J j.1, 𝒜 a.1.1) 𝕜 (hb.equiv f).symm).symm
      (h.word τ u).toMultilinearMap
  have h' := h.image hi
  have hw : (h'.word τ u).toMultilinearMap = w := by
    refine multilinearMap_ext fun m ↦ ?_
    obtain ⟨B, hm, -⟩ := h'.exists_intervalOperators (M := 𝒜) m (fun _ ↦ 1)
    have he (j : s.image f) : m j = fun a : J j.1 ↦ B a.1 := funext fun a ↦ (hm j a).symm
    simp only [he]
    refine (h'.word_tprod τ u B).trans (Eq.trans ?_ (h.word_tprod τ u B).symm)
    rw [← h'.isDisjointArcs.loopsWord_one_collapsedFactor,
      ← h.isDisjointArcs.loopsWord_one_collapsedFactor, image_biUnion]
    rfl
  refine (MultilinearMap.congr_fun hw (fun j ↦ Z j.1)).trans ?_
  exact congrArg (h.word τ u) (funext fun i ↦ eq_of_heq (hY i.1 i.2))

end Reindex

namespace StepGroup

open TermConstituent CyclicArc

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  [DecidableEq (TermGroup C γ t.label.ord_le)]
  [DecidableEq (TermConstituent γ t.label.ord_le hk)]
  (𝔄 : Finset (StepGroup hk F P))

/-- Compatibility in [WL] `prop:regrouping` for groups given with their constituents.
`IsGroupFamily` requires disjoint constituent sets in addition to the source clauses.
`GroupsCompatible` also excludes a component touching a member of another group
(`MarkedConstituent.TouchesSites`), which the source derives from domain compatibility. -/
def IsCompatibleFamily : Prop :=
  IsGroupFamily F.Incompatible (fun W W' ↦ ¬F.Incompatible W W')
    (IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P))
    (𝔄.image StepGroup.constituents)

section Compatibility

omit [DecidableEq (TermGroup C γ t.label.ord_le)]

/-- Each group already satisfies the individual clauses of `IsGroupFamily`, leaving
exactly the pairwise conditions of [WL] `prop:regrouping` with the additions above. -/
theorem isCompatibleFamily_iff :
    IsCompatibleFamily 𝔄 ↔ (𝔄 : Set (StepGroup hk F P)).Pairwise fun A B ↦
      Disjoint A.constituents B.constituents ∧
        GroupsCompatible F.Incompatible (fun W W' ↦ ¬F.Incompatible W W')
          A.constituents B.constituents := by
  constructor
  · intro h A ha B hb hne
    exact h.pairwise (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)
      (fun e ↦ hne (StepGroup.ext e))
  · intro h
    refine ⟨forall_mem_image.2 (fun A _ ↦ A.isMergeConnected),
      forall_mem_image.2 (fun A _ ↦ A.pairwise_admissible),
      forall_mem_image.2 (fun A _ ↦ A.isTerm), ?_⟩
    rw [coe_image, constituents_injective.injOn.pairwise_image]
    exact h

@[simp] theorem isCompatibleFamily_empty :
    IsCompatibleFamily (∅ : Finset (StepGroup hk F P)) := by
  simp [isCompatibleFamily_iff]

@[simp] theorem isCompatibleFamily_singleton (A : StepGroup hk F P) :
    IsCompatibleFamily {A} := by
  simp [isCompatibleFamily_iff]

/-- A family in the sum of [WL] `prop:regrouping` comes from a unique compatible family
of step groups when its old members belong to the form, as required by `StepGroup`. -/
theorem existsUnique_isCompatibleFamily
    {𝔉 : Finset (Finset (TermConstituent γ t.label.ord_le hk))}
    (h𝔉 : IsGroupFamily F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
      (IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P)) 𝔉)
    (hm : ↑(PreGroupingTerm.ofConstituents γ _ hk (𝔉.sup id)).members ⊆ F.groups) :
    ∃! 𝔄 : Finset (StepGroup hk F P), IsCompatibleFamily 𝔄 ∧ 𝔄.image constituents = 𝔉 := by
  classical
  let g (s : 𝔉) := ofFamily h𝔉 s.2 fun W hW ↦
    hm (PreGroupingTerm.mem_ofConstituents_members.2 (mem_sup.2 ⟨s, s.2, hW⟩))
  have he : (𝔉.attach.image g).image constituents = 𝔉 := by
    rw [image_image]
    exact attach_image_val
  exact ⟨_, ⟨by rwa [IsCompatibleFamily, he], he⟩,
    fun _ h ↦ image_injective constituents_injective (h.2.trans he.symm)⟩

end Compatibility

section Geometry

variable [Finite κ]

/-- The intervals carrying one tensor in [WL] `def:groups-of-step`. -/
def factorIntervals : TermGroup C γ t.label.ord_le ⊕
      MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk) (TermGroup C γ t.label.ord_le) →
    Finset (Σ c, CyclicArc (γ c).length)
  | .inl W => W.2.intervals
  | .inr M => M.tensorPieces

/-- The untouched members and marked polymers in [WL] `eq:regrouped`. -/
def insertionFactors : Finset (TermGroup C γ t.label.ord_le ⊕
      MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk) (TermGroup C γ t.label.ord_le)) :=
  (𝔄.biUnion fun A ↦ A.untouchedMembers).disjSum
    (open scoped Classical in 𝔄.biUnion fun A ↦ A.constituents.toRight)

omit [Finite κ] [DecidableEq (TermConstituent γ t.label.ord_le hk)] in
/-- An old member contributes exactly when untouched in some group ([WL] `eq:regrouped`). -/
@[simp] theorem inl_mem_insertionFactors {W} :
    .inl W ∈ insertionFactors 𝔄 ↔ ∃ A ∈ 𝔄, W ∈ A.untouchedMembers := by
  simp [insertionFactors]

omit [Finite κ] [DecidableEq (TermConstituent γ t.label.ord_le hk)] in
/-- A marked polymer contributes exactly when it belongs to a group ([WL] `eq:regrouped`). -/
@[simp] theorem inr_mem_insertionFactors {M} :
    .inr M ∈ insertionFactors 𝔄 ↔ ∃ A ∈ 𝔄, M ∈ A.constituents.toRight := by
  simp [insertionFactors]

variable {𝔄}

omit [DecidableEq (TermGroup C γ t.label.ord_le)] in
/-- The intervals of compatible groups form an arc family ([WL] `prop:regrouping`). -/
theorem IsCompatibleFamily.isArcFamily (h : IsCompatibleFamily 𝔄) :
    IsArcFamily (fun A : StepGroup hk F P ↦ A.toInsertionGroup.intervals) 𝔄 := by
  refine isArcFamily_iff.2 ⟨fun A _ ↦ A.toInsertionGroup.intervals_nonempty,
    fun A _ ↦ A.toInsertionGroup.len_pos, ?_⟩
  rintro ⟨A, I⟩ ha ⟨B, J⟩ hb hne
  simp only [coe_sigma, Set.mem_sigma_iff, mem_coe] at ha hb
  by_cases hab : A = B
  · subst B
    exact A.toInsertionGroup.pairwiseDisjoint_places ha.2 hb.2 fun e ↦ hne (by rw [e])
  have hm := ((isCompatibleMergeFamily_and_iff_isGroupFamily
    (fun _ hv ↦ hv.carriersValid)).2 h).1.isMergeFamily
  have hd := hm.disjoint_arcSet (mem_image_of_mem _ ha.1) (mem_image_of_mem _ hb.1)
    (fun e ↦ hab (StepGroup.ext e))
  rw [← A.places_toInsertionGroup, ← B.places_toInsertionGroup] at hd
  exact (disjoint_coe.1 hd).mono (A.toInsertionGroup.places_subset_of_mem ha.2)
    (B.toInsertionGroup.places_subset_of_mem hb.2)

/-- Tiling of the entire family by transports and tensor factors ([WL] `prop:regrouping`). -/
private theorem IsCompatibleFamily.isTiling (h : IsCompatibleFamily 𝔄) :
    IsTiling (𝔄.biUnion fun A ↦ A.factorArcs)
      (𝔄.biUnion fun A ↦ A.toInsertionGroup.intervals) :=
  h.isArcFamily.isTiling_biUnion fun A _ ↦ A.isTiling_factorArcs

private abbrev LocalFactor (A : StepGroup hk F P) :=
  A.untouchedMembers ⊕ A.constituents.toRight

/-- Forget the group of a factor ([WL] `def:groups-of-step`). -/
private def factorAt (A : 𝔄) : A.1.LocalFactor → insertionFactors 𝔄
  | .inl W => ⟨.inl W, (inl_mem_insertionFactors 𝔄).2 ⟨A, A.2, W.2⟩⟩
  | .inr M => ⟨.inr M, (inr_mem_insertionFactors 𝔄).2 ⟨A, A.2, M.2⟩⟩

omit [DecidableEq (TermConstituent γ t.label.ord_le hk)] [Finite κ] in
private theorem factorAt_surjective :
    Function.Surjective (fun i : Σ A : 𝔄, A.1.LocalFactor ↦ factorAt i.1 i.2) := by
  rintro ⟨W | M, hi⟩
  · obtain ⟨A, hA, hW⟩ := (inl_mem_insertionFactors 𝔄).1 hi
    exact ⟨⟨⟨A, hA⟩, .inl ⟨W, hW⟩⟩, rfl⟩
  · obtain ⟨A, hA, hM⟩ := (inr_mem_insertionFactors 𝔄).1 hi
    exact ⟨⟨⟨A, hA⟩, .inr ⟨M, hM⟩⟩, rfl⟩

omit [DecidableEq (TermConstituent γ t.label.ord_le hk)] in
private theorem factorIntervals_nonempty (i : insertionFactors 𝔄) :
    (factorIntervals (t := t) (hk := hk) i.1).Nonempty := by
  obtain ⟨⟨A, W | M⟩, rfl⟩ := factorAt_surjective i
  · exact W.1.2.intervals_nonempty
  · have hm := mem_toRight.1 M.2
    have hoc : M.1.occupied.Nonempty := by
      cases he : loopHull M.1.occupied with
      | some J => exact ⟨_, start_mem_of_loopHull_eq_some he⟩
      | none =>
        rw [← hullPlaces_of_loopHull_eq_none he]
        exact A.1.pieces_nonempty _ hm
    obtain ⟨p, hp⟩ := hoc
    obtain ⟨R, hr, I, hi, -⟩ := A.1.isTerm.touchingValid.exists_groupPiece hm hp
    exact ⟨I, MarkedConstituent.mem_tensorPieces.2 ⟨R, hr, hi⟩⟩

/-- The tensor factor owning a tile, or `none` for a transport ([WL] `def:groups-of-step`). -/
private def tileOwner (A : 𝔄) : A.1.transportArcs ⊕
    (Σ W : A.1.untouchedMembers, W.1.2.intervals) ⊕
    (Σ M : A.1.constituents.toRight, M.1.tensorPieces) → Option (insertionFactors 𝔄)
  | .inl _ => none
  | .inr (.inl w) => some (factorAt A (.inl w.1))
  | .inr (.inr m) => some (factorAt A (.inr m.1))

private theorem IsCompatibleFamily.eq_of_factorArc_eq (h : IsCompatibleFamily 𝔄)
    {A B : 𝔄} {i j} (he : A.1.factorArc i = B.1.factorArc j) : A = B := by
  have hp := head_mem_places (A.1.len_factorArc_pos i)
  have ha := A.1.exists_mem_places_factorArc.1 ⟨i, hp⟩
  have hb := B.1.exists_mem_places_factorArc.1 ⟨j, he ▸ hp⟩
  obtain ⟨I, hi, hpI⟩ := A.1.toInsertionGroup.mem_places.1 ha
  obtain ⟨J, hj, hpJ⟩ := B.1.toInsertionGroup.mem_places.1 hb
  rw [← he] at hpJ
  exact Subtype.ext (h.isArcFamily.eq_of_not_disjoint A.2 B.2 hi hj
    (not_disjoint_iff.2 ⟨_, hpI, hpJ⟩)).1

omit [Finite κ] in
private theorem IsCompatibleFamily.factorAt_bijective (h : IsCompatibleFamily 𝔄) :
    Function.Bijective (fun i : Σ A : 𝔄, A.1.LocalFactor ↦ factorAt i.1 i.2) := by
  refine ⟨?_, factorAt_surjective⟩
  rintro ⟨A, i⟩ ⟨B, j⟩ he
  have uniq {c} (ha : c ∈ A.1.constituents) (hb : c ∈ B.1.constituents) : A = B := by
    by_contra hne
    exact disjoint_left.1 (h.pairwise (mem_image_of_mem _ A.2) (mem_image_of_mem _ B.2)
      (fun e ↦ hne (Subtype.ext (StepGroup.ext e)))).1 ha hb
  have he' := congrArg Subtype.val he
  rcases i with ⟨W, hw⟩ | ⟨M, hm⟩ <;> rcases j with ⟨V, hv⟩ | ⟨L, hl⟩ <;>
    simp only [factorAt, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at he'
  · subst V
    obtain rfl := uniq (mem_constituents_of_mem_untouchedMembers hw)
      (mem_constituents_of_mem_untouchedMembers hv)
    rfl
  · subst L
    obtain rfl := uniq (mem_toRight.1 hm) (mem_toRight.1 hl)
    rfl

omit [DecidableEq (TermConstituent γ t.label.ord_le hk)] in
private theorem exists_tile_of_mem (i : insertionFactors 𝔄) {I}
    (hi : I ∈ factorIntervals (t := t) (hk := hk) i.1) :
    ∃ A : 𝔄, ∃ j, A.1.factorArc j = I ∧ tileOwner A j = some i := by
  obtain ⟨⟨A, W | M⟩, rfl⟩ := factorAt_surjective i
  · exact ⟨A, .inr (.inl ⟨W, I, hi⟩), rfl, rfl⟩
  · exact ⟨A, .inr (.inr ⟨M, I, hi⟩), rfl, rfl⟩

private theorem IsCompatibleFamily.tileOwner_eq (h : IsCompatibleFamily 𝔄)
    {A B : 𝔄} {i j} (he : A.1.factorArc i = B.1.factorArc j) :
    tileOwner A i = tileOwner B j := by
  obtain rfl := h.eq_of_factorArc_eq (A := A) (B := B) he
  exact congrArg (tileOwner A) (A.1.factorArc_injective he)

private theorem IsCompatibleFamily.notMem_intervals_of_transport (h : IsCompatibleFamily 𝔄)
    (A : 𝔄) {I} (hi : I ∈ A.1.transportArcs) :
    I ∉ (insertionFactors 𝔄).biUnion (factorIntervals (t := t) (hk := hk)) := by
  intro hI
  obtain ⟨i, hi', hI⟩ := mem_biUnion.1 hI
  obtain ⟨B, j, hj, hown⟩ := exists_tile_of_mem (𝔄 := 𝔄) ⟨i, hi'⟩ hI
  have he := h.tileOwner_eq (A := B) (B := A) (i := j) (j := .inl ⟨I, hi⟩) hj
  exact Option.some_ne_none _ (hown.symm.trans he)

omit [DecidableEq (TermConstituent γ t.label.ord_le hk)] in
private theorem intervals_subset_tiles :
    (insertionFactors 𝔄).biUnion (factorIntervals (t := t) (hk := hk)) ⊆
      𝔄.biUnion fun A ↦ A.factorArcs := by
  intro I hI
  obtain ⟨i, hi, hI⟩ := mem_biUnion.1 hI
  obtain ⟨A, k, hk, -⟩ := exists_tile_of_mem (𝔄 := 𝔄) ⟨i, hi⟩ hI
  exact mem_biUnion.2 ⟨A, A.2, mem_image.2 ⟨k, mem_univ _, hk⟩⟩

/-- The untouched members and marked polymers of compatible groups form an arc family
on their actual tensor intervals ([WL] `prop:regrouping`). -/
theorem IsCompatibleFamily.isArcFamily_insertionFactors (h : IsCompatibleFamily 𝔄) :
    IsArcFamily (factorIntervals (t := t) (hk := hk)) (insertionFactors 𝔄) := by
  refine ⟨fun i hi ↦ factorIntervals_nonempty ⟨i, hi⟩, ?_,
    h.isTiling.isDisjointArcs.mono intervals_subset_tiles⟩
  intro i hi j hj hne
  refine disjoint_left.2 fun I hiI hjI ↦ hne ?_
  obtain ⟨A, x, hx, hxa⟩ := exists_tile_of_mem (𝔄 := 𝔄) ⟨i, hi⟩ hiI
  obtain ⟨B, y, hy, hyb⟩ := exists_tile_of_mem (𝔄 := 𝔄) ⟨j, hj⟩ hjI
  have he := h.tileOwner_eq (A := A) (B := B) (hx.trans hy.symm)
  exact congrArg Subtype.val (Option.some.inj (hxa.symm.trans (he.trans hyb)))

@[deprecated (since := "2027-01-01")]
alias IsCompatibleFamily.isArcFamily_factors := IsCompatibleFamily.isArcFamily_insertionFactors

/-- The input tensor of an untouched member or marked polymer ([WL] `def:groups-of-step`). -/
def familyFactorTensor (y : ∀ W : TermGroup C γ t.label.ord_le,
      ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
    (h : ∀ M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
        (TermGroup C γ t.label.ord_le),
      ⨂[ℂ] I : M.tensorPieces, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    ∀ i : TermGroup C γ t.label.ord_le ⊕
      MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk) (TermGroup C γ t.label.ord_le),
      ⨂[ℂ] I : factorIntervals (t := t) (hk := hk) i,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ
  | .inl W => y W
  | .inr M => h M

end Geometry

variable {𝔄}

omit [DecidableEq (TermGroup C γ t.label.ord_le)] in
/-- The scalar of the union is the product of the group scalars ([WL] `prop:regrouping`). -/
private theorem IsCompatibleFamily.termFactor_biUnion (h : IsCompatibleFamily 𝔄)
    (φ φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ) :
    termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
        (𝔄.biUnion StepGroup.constituents) =
      ∏ A : 𝔄, termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
        A.1.constituents := by
  have he := termFactor_sup_of_isGroupFamily (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀)
    F.clusterNumber (fun _ hv ↦ hv.carriersValid) h
  rw [sup_image, sup_eq_biUnion, prod_image (fun _ _ _ _ e ↦ StepGroup.ext e)] at he
  exact he.trans (prod_coe_sort 𝔄 (fun A ↦ termFactor (linkFactor φ φ₀)
    (vacuumOccurrenceFactor φ₀) F.clusterNumber A.constituents)).symm

/-! ### The composed multilinear map -/

variable [Fintype κ] (u : ∀ c, Bond C.size → Matrix (Fin (d c)) (Fin (d c)) ℂ)

/-- Contract the member and polymer slots of one group ([WL] `def:groups-of-step`). -/
private def contractionMap (A : 𝔄) :
    (Π i : A.1.LocalFactor, ⨂[ℂ] I : factorIntervals (t := t) (hk := hk) (factorAt A i).1,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) →ₘₗ[ℂ]
    ⨂[ℂ] I : A.1.toInsertionGroup.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ :=
  (TensorProduct.lift (A.1.contraction (transportTensor ℂ u A.1.transportArcs))).compMultilinearMap
    (MultilinearMap.domCoprodDep (σ := RingHom.id ℂ) (N := fun i : A.1.LocalFactor ↦
      ⨂[ℂ] I : factorIntervals (t := t) (hk := hk) (factorAt A i).1,
        Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
      (PiTensorProduct.tprod ℂ (s := fun W : A.1.untouchedMembers ↦
        ⨂[ℂ] I : W.1.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ))
      (PiTensorProduct.tprod ℂ (s := fun M : A.1.constituents.toRight ↦
        ⨂[ℂ] I : M.1.tensorPieces, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)))

/-- The contraction word, indexed by the factors of the whole family
([WL] `prop:regrouping`). -/
private def IsCompatibleFamily.contractionWord (h : IsCompatibleFamily 𝔄)
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ) :
    (Π i : insertionFactors 𝔄, ⨂[ℂ] I : factorIntervals (t := t) (hk := hk) i.1,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) →ₘₗ[ℂ] ℂ :=
  (MultilinearMap.domDomCongrLinearEquiv' ℕ (RingHom.id ℂ)
    (fun i : insertionFactors 𝔄 ↦ ⨂[ℂ] I : factorIntervals (t := t) (hk := hk) i.1,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) ℂ
    (Equiv.ofBijective _ h.factorAt_bijective).symm).symm
    ((h.isArcFamily.word τ u).toMultilinearMap.compMultilinearMap
      fun A ↦ contractionMap u A)

/-- Evaluate a group contraction on elementary factors using the tiling of the whole
family ([WL] `prop:regrouping`). -/
private theorem IsCompatibleFamily.contractionMap_tprod (h : IsCompatibleFamily 𝔄) (A : 𝔄)
    (B : ∀ J : Σ c, CyclicArc (γ c).length, Matrix (Fin (d J.1)) (Fin (d J.1)) ℂ)
    (hB : ∀ J ∉ (insertionFactors 𝔄).biUnion (factorIntervals (t := t) (hk := hk)),
      B J = ((elems (γ J.1) J.2).map (u J.1)).prod) :
    contractionMap u A (fun i ↦
      ⨂ₜ[ℂ] I : factorIntervals (t := t) (hk := hk) (factorAt A i).1, B I) =
      ⨂ₜ[ℂ] I : A.1.toInsertionGroup.intervals,
        orderedProd (𝒳 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ)
          (𝔄.biUnion fun A ↦ A.factorArcs) B I := by
  have htr := transportTensor_eq_tprod_of_eq ℂ u A.1.transportArcs B fun I ↦
    hB I (h.notMem_intervals_of_transport A I.2)
  simp only [contractionMap, LinearMap.compMultilinearMap_apply, htr]
  refine (A.1.contraction_tprod B).trans ?_
  refine congrArg (PiTensorProduct.tprod ℂ) <| funext fun I ↦ Eq.symm ?_
  exact A.1.isTiling_factorArcs.orderedProd_of_subset
    (M := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ)
    (𝓢 := 𝔄.biUnion fun A ↦ A.factorArcs)
    (fun _ hj ↦ mem_biUnion.2 ⟨A.1, A.2, hj⟩) h.isTiling.isDisjointArcs B I.2

/-- Contracting and then reading the word agrees with reading the factors directly
([WL] `prop:regrouping`). -/
private theorem IsCompatibleFamily.contractionWord_eq (h : IsCompatibleFamily 𝔄)
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
    (hτ : ∀ c (x y : Matrix (Fin (d c)) (Fin (d c)) ℂ), τ c (x * y) = τ c (y * x)) :
    h.contractionWord u τ = (h.isArcFamily_insertionFactors.word τ u).toMultilinearMap := by
  refine PiTensorProduct.multilinearMap_ext fun m ↦ ?_
  obtain ⟨B, hm, hB⟩ := h.isArcFamily_insertionFactors.exists_intervalOperators
    (M := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ) m
    fun J ↦ ((elems (γ J.1) J.2).map (u J.1)).prod
  have he := h.isArcFamily.word_orderedProd h.isArcFamily_insertionFactors h.isTiling
    intervals_subset_tiles τ hτ u B (fun J _ ↦ hB J)
  have hinput (i : insertionFactors 𝔄) :
      m i = (fun I : factorIntervals (t := t) (hk := hk) i.1 ↦ B I.1) :=
    funext fun I ↦ (hm i I).symm
  simp only [hinput]
  refine Eq.trans ?_ he
  exact congrArg (h.isArcFamily.word τ u) (funext fun A ↦
    h.contractionMap_tprod u A B hB)

/-- For cyclic functionals the word of the insertions of compatible groups is the
numerical factor of their union times the word of their untouched members and marked polymers
([WL] `prop:regrouping`, `eq:regrouped`). -/
theorem IsCompatibleFamily.word_insertion_of_cyclic (h𝔄 : IsCompatibleFamily 𝔄)
    (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
    (hτ : ∀ c (x y : Matrix (Fin (d c)) (Fin (d c)) ℂ), τ c (x * y) = τ c (y * x))
    (φ φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (u : ∀ c, Bond C.size → Matrix (Fin (d c)) (Fin (d c)) ℂ)
    (y : ∀ W : TermGroup C γ t.label.ord_le,
      ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
    (h : ∀ M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
        (TermGroup C γ t.label.ord_le),
      ⨂[ℂ] I : M.tensorPieces, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    h𝔄.isArcFamily.word τ u (fun A ↦ A.1.insertion φ φ₀ u y h) =
      termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
          (𝔄.biUnion StepGroup.constituents) *
        h𝔄.isArcFamily_insertionFactors.word τ u
          (fun i ↦ familyFactorTensor y h i.1) := by
  rw [h𝔄.termFactor_biUnion φ φ₀]
  have he := MultilinearMap.congr_fun (h𝔄.contractionWord_eq u τ hτ)
    (fun i ↦ familyFactorTensor y h i.1)
  refine Eq.trans ?_ (congrArg (_ * ·) he)
  exact (h𝔄.isArcFamily.word τ u).map_smul_univ
    (fun A ↦ termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
      A.1.constituents)
    (fun A ↦ A.1.contraction (transportTensor ℂ u A.1.transportArcs)
      (⨂ₜ[ℂ] W : A.1.untouchedMembers, y W)
      (⨂ₜ[ℂ] M : A.1.constituents.toRight, h M))

/-- The normalised trace case of `word_insertion_of_cyclic` ([WL] `eq:regrouped`). -/
theorem IsCompatibleFamily.word_insertion (h𝔄 : IsCompatibleFamily 𝔄)
    (φ φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (u : ∀ c, Bond C.size → Matrix (Fin (d c)) (Fin (d c)) ℂ)
    (y : ∀ W : TermGroup C γ t.label.ord_le,
      ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
    (h : ∀ M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
        (TermGroup C γ t.label.ord_le),
      ⨂[ℂ] I : M.tensorPieces, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    h𝔄.isArcFamily.word (fun _ ↦ ntrL) u (fun A ↦ A.1.insertion φ φ₀ u y h) =
      termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
          (𝔄.biUnion StepGroup.constituents) *
        h𝔄.isArcFamily_insertionFactors.word (fun _ ↦ ntrL) u
          (fun i ↦ familyFactorTensor y h i.1) :=
  h𝔄.word_insertion_of_cyclic (fun _ ↦ ntrL) (fun _ ↦ ntr_mul_comm) φ φ₀ u y h

end StepGroup

/-! ### Reading the base of the union term -/

open StepGroup TermConstituent PreGroupingTerm

/-- The marked polymer in [WL] `eq:pre-grouping`, before assigning links and vacuum
occurrences. This removes all carried clusters, including those retained by `forgetLinks`. -/
@[simps] def MarkedConstituent.withoutCarriers {n : ℕ} {g G : CubeGrid n} {Q : Type*}
    (M : MarkedConstituent g G Q) : MarkedConstituent g G Q :=
  { M with links := ∅, vacuum := ∅ }

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk₀ : k ≤ C.k} {hk : k + 1 ≤ C.k}

namespace PreGroupingTerm

variable (z : PreGroupingTerm γ hk₀ hk)

/-- On passing to the base only the carrier data of a marked polymer disappear
([WL] `eq:pre-grouping`). -/
@[simp] theorem marked_base (M) : z.base.marked M = (z.marked M).withoutCarriers := by
  ext x <;> simp [mem_marked_links, mem_marked_vacuum] <;> rfl

variable [DecidableEq (TermGroup C γ hk₀)]

/-- The untouched members and marked polymers in the word of [WL] `eq:pre-grouping`. -/
def wordFactors := (untouched z.toConstituents).disjSum z.toConstituents.toRight

open scoped Classical in
/-- Passing to the base relabels precisely the marked factors ([WL] `prop:regrouping`). -/
theorem wordFactors_base :
    z.base.wordFactors = z.wordFactors.image (Sum.map id MarkedConstituent.withoutCarriers) := by
  have he : untouched z.base.toConstituents = untouched z.toConstituents := by
    ext W
    simp [untouched, toConstituents]
  rw [wordFactors, he, wordFactors]
  ext (W | M) <;> simp [mem_image, Sum.exists, inr_mem_toConstituents]

end PreGroupingTerm

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  [DecidableEq (TermGroup C γ t.label.ord_le)] {𝔄 : Finset (StepGroup hk F P)}

variable [DecidableEq (TermConstituent γ t.label.ord_le hk)] in
/-- The factors of the union term are the union of the factors of its groups
([WL] `prop:regrouping`). A touched member belongs to the touching polymer's group. -/
theorem StepGroup.IsCompatibleFamily.wordFactors_ofConstituents (ha : IsCompatibleFamily 𝔄) :
    (ofConstituents γ _ hk ((𝔄.image constituents).sup id)).wordFactors = insertionFactors 𝔄 := by
  have ht : (ofConstituents γ _ hk ((𝔄.image constituents).sup id)).toConstituents =
      (𝔄.image constituents).sup id :=
    toConstituents_groupsEquiv_symm_apply (Inc := F.Incompatible)
      (R := fun W V ↦ ¬F.Incompatible W V) (IsOld := F.IsReferenceCluster)
      (IsVac := Cubes.IsCluster P) ⟨_, ha⟩
  have hd : ((𝔄.image constituents : Finset _) : Set _).PairwiseDisjoint id :=
    fun _ hx _ hy hne ↦ (ha.pairwise hx hy hne).1
  rw [wordFactors, ht, untouched_sup hd (fun A hA ↦ (ha.valid A hA).touchingValid),
    image_biUnion, sup_image]
  ext (W | M)
  · rw [inl_mem_disjSum, inl_mem_insertionFactors, mem_biUnion]
    rfl
  · simp

variable [Fintype κ]
  (τ : ∀ c, Matrix (Fin (d c)) (Fin (d c)) ℂ →L[ℂ] ℂ)
  (u : ∀ c, Bond C.size → Matrix (Fin (d c)) (Fin (d c)) ℂ)
  (y : ∀ W : TermGroup C γ t.label.ord_le,
    ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
  (H : ∀ M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le),
    ⨂[ℂ] I : M.tensorPieces, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)

namespace PreGroupingTerm

variable (F) in
/-- The ordered tensor word for [WL] `eq:pre-grouping`, evaluated on a base. Extend by
zero outside the old form or when the factors do not form an arc family. -/
def word (z : PreGroupingTerm γ t.label.ord_le hk) : ℂ :=
  open scoped Classical in
  if h : ↑z.members ⊆ F.groups ∧ IsArcFamily (factorIntervals (t := t) (hk := hk)) z.wordFactors
  then h.2.word τ u (fun i ↦ familyFactorTensor y H i.1)
  else 0

/-- Evaluate the word on the given family of factors ([WL] `eq:pre-grouping`). -/
theorem word_eq_of_wordFactors_eq {z : PreGroupingTerm γ t.label.ord_le hk}
    (hm : ↑z.members ⊆ F.groups) {s} (he : z.wordFactors = s)
    (hs : IsArcFamily (factorIntervals (t := t) (hk := hk)) s) :
    word F τ u y H z = hs.word τ u (fun i ↦ familyFactorTensor y H i.1) := by
  subst s
  exact dite_eq_left ⟨hm, hs⟩

@[simp] theorem word_eq_zero_of_not_subset {z : PreGroupingTerm γ t.label.ord_le hk}
    (hz : ¬↑z.members ⊆ F.groups) : word F τ u y H z = 0 :=
  dite_eq_right (fun h ↦ hz h.1)

/-- Move a scalar per marked polymer into its tensor by multilinearity. In [WL]
`prop:regrouping` these are the reference exponentials. -/
theorem word_smul_marked (z : PreGroupingTerm γ t.label.ord_le hk)
    (r : Finset (C.pi (k + 1) hk).Idx → ℂ) :
    word F τ u y (fun M ↦ r M.polymer • H M) z =
      (∏ M ∈ z.polymers, r M) * word F τ u y H z := by
  unfold word
  split_ifs with h
  · let c : TermGroup C γ t.label.ord_le ⊕
        MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
          (TermGroup C γ t.label.ord_le) → ℂ :=
      Sum.elim (fun _ ↦ 1) (fun M ↦ r M.polymer)
    have hp : ∏ i : z.wordFactors, c i = ∏ M ∈ z.polymers, r M := by
      rw [prod_coe_sort, wordFactors, prod_disjSum]
      simp [c, toConstituents]
    rw [← hp, ← smul_eq_mul, ← ContinuousMultilinearMap.map_smul_univ]
    refine congrArg (h.2.word τ u) (funext ?_)
    rintro ⟨W | M, _⟩
    · exact (one_smul ℂ (y W)).symm
    · rfl
  · exact (mul_zero _).symm

end PreGroupingTerm

namespace StepGroup

variable [DecidableEq (TermConstituent γ t.label.ord_le hk)]

/-- The word of the base in [WL] `prop:regrouping` is precisely the word over
`insertionFactors`. The marked tensors see neither links nor vacuum occurrences. -/
theorem IsCompatibleFamily.word_base (ha : IsCompatibleFamily 𝔄) :
    word F τ u y H (ofConstituents γ _ hk ((𝔄.image constituents).sup id)).base =
      ha.isArcFamily_insertionFactors.word τ u
        (fun i ↦ familyFactorTensor y (fun M ↦ H M.withoutCarriers) i.1) := by
  classical
  have hm : ↑(ofConstituents γ _ hk ((𝔄.image constituents).sup id)).base.members ⊆ F.groups := by
    rw [base_members]
    intro W hW
    obtain ⟨s, hs, hw⟩ := mem_sup.1 (mem_ofConstituents_members.1 hW)
    obtain ⟨A, -, rfl⟩ := mem_image.1 hs
    exact A.mem_groups W hw
  have hi : ∀ i, factorIntervals (γ := γ) (t := t) (hk := hk)
      (Sum.map id MarkedConstituent.withoutCarriers i) =
        factorIntervals (γ := γ) (t := t) (hk := hk) i :=
    by rintro (W | M) <;> rfl
  have h := ha.isArcFamily_insertionFactors
  have he := (wordFactors_base (ofConstituents γ _ hk ((𝔄.image constituents).sup id))).trans
    (congrArg (image (Sum.map id MarkedConstituent.withoutCarriers)) ha.wordFactors_ofConstituents)
  exact (word_eq_of_wordFactors_eq τ u y H hm he (h.image hi)).trans
    (h.word_image hi τ u (familyFactorTensor y (fun M ↦ H M.withoutCarriers))
      (familyFactorTensor y H) (by rintro (W | M) _ <;> rfl))

/-- Pass from the regrouped sum over constituent sets to the sum of insertion words
([WL] `eq:regrouped`). The hypothesis is the conclusion of
`DressedLoopForm.IsDressed.hasSum_regrouping_of_sizeBound` for `PreGroupingTerm.word`
when `φ, φ₀` are the cluster weights and `r` is the reference exponential. -/
theorem hasSum_word_insertion
    (hτ : ∀ c (x y : Matrix (Fin (d c)) (Fin (d c)) ℂ), τ c (x * y) = τ c (y * x))
    (φ φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (r : Finset (C.pi (k + 1) hk).Idx → ℂ) {a : ℂ}
    (hs : HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ t.label.ord_le hk)) //
          IsGroupFamily F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
            (IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P)) 𝔉} ↦
        (∏ s ∈ 𝔉.1, termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber s) *
          ((∏ M ∈ (ofConstituents γ _ hk (𝔉.1.sup id)).polymers, r M) *
            word F τ u y H (ofConstituents γ _ hk (𝔉.1.sup id)).base)) a) :
    HasSum (fun 𝔄 : {𝔄 : Finset (StepGroup hk F P) // IsCompatibleFamily 𝔄} ↦
      𝔄.2.isArcFamily.word τ u fun A ↦
        A.1.insertion φ φ₀ u y (fun M ↦ r M.polymer • H M.withoutCarriers)) a := by
  let f (𝔄 : {𝔄 : Finset (StepGroup hk F P) // IsCompatibleFamily 𝔄}) :
      {𝔉 : Finset (Finset (TermConstituent γ t.label.ord_le hk)) //
        IsGroupFamily F.Incompatible (fun W V ↦ ¬F.Incompatible W V)
          (IsTerm F.Incompatible F.IsReferenceCluster (Cubes.IsCluster P)) 𝔉} :=
    ⟨𝔄.1.image constituents, 𝔄.2⟩
  have hf : Function.Injective f := fun _ _ e ↦ Subtype.ext
    (image_injective constituents_injective (congrArg Subtype.val e))
  refine ((hf.hasSum_iff ?_).2 hs).congr_fun ?_
  · intro 𝔉 h𝔉
    have hm : ¬↑(ofConstituents γ _ hk (𝔉.1.sup id)).base.members ⊆ F.groups := by
      intro hm
      obtain ⟨𝔄, ⟨ha, he⟩, -⟩ := existsUnique_isCompatibleFamily 𝔉.2 hm
      exact h𝔉 ⟨⟨𝔄, ha⟩, Subtype.ext he⟩
    rw [word_eq_zero_of_not_subset _ _ _ _ hm, mul_zero, mul_zero]
  · rintro ⟨𝔄, ha⟩
    dsimp only [Function.comp_apply, f]
    refine (ha.word_insertion_of_cyclic τ hτ φ φ₀ u y
      (fun M ↦ r M.polymer • H M.withoutCarriers)).trans ?_
    rw [ha.termFactor_biUnion, prod_image constituents_injective.injOn, ← prod_coe_sort 𝔄]
    refine congrArg (_ * ·) ?_
    exact (ha.word_base τ u y (fun M ↦ r M.polymer • H M)).symm.trans
      (word_smul_marked τ u y H _ r)

end StepGroup

end CoreLean.WilsonLoop
