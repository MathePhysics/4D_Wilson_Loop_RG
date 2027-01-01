module

public import CoreLean.WilsonLoop.Proof.ArcWordSplit
public import CoreLean.WilsonLoop.Proof.GroupContractionBound
public import CoreLean.WilsonLoop.Proof.GroupTransportPlaces

/-!
# The insertion of a group of the step — [WL] `def:groups-of-step`, `eq:group-sup`

The insertion `Y_𝒢` of a group of the step is its numerical factor times the contraction, along
its intervals and in the order of each loop, of the transports, the insertions of its untouched
members and the tensors of its marked polymers. The arcs of these factors tile the intervals of
the group, so that the contraction is a trilinear map which does not increase the product of the
projective norms, and `eq:group-sup` bounds `Y_𝒢` itself.

## Main definitions

* `StepGroup.untouchedMembers`: the members of the group which no marked polymer touches.
* `MarkedConstituent.tensorPieces`: the pieces of a marked polymer on which its tensor acts.
* `StepGroup.contraction`: the contraction, a trilinear map which depends only on the group.
* `StepGroup.insertion`: **the insertion `Y_𝒢`** of a group.

## Main statements

* `StepGroup.isTiling_factorArcs`: the transports, the intervals of the untouched members and the
  pieces of the marked polymers tile the intervals of the group.
* `StepGroup.contraction_tprod`: the contraction of elementary tensors is the tensor of the ordered
  products along the intervals.
* `StepGroup.contraction_transport`: with transports in place of all the factors, the contraction
  is the tensor of the transports along the intervals.
* `StepGroup.exists_contraction_insertion`: **the insertion of a group is a contraction**.
* `StepGroup.eNorm_insertion_le_groupProduct`, `StepGroup.iSup_eNorm_insertion_le_groupProduct`:
  **the bound `eq:group-sup` of the insertion**.

## Implementation notes

The tensor of a marked polymer `M` is given on the pieces of its groups, and contains the
exponential `e^{-Ψ_∘(M)}`. The transports are those of single bonds. An old occurrence contributes
only to the numerical factor.

The transports are a function `u` of the loops and the bonds. In the bounds they are the
transports of a presentation `e^{iB¹} ⋯ e^{iBᵐ} U`, as in
`StepGroup.eNorm_contraction_le_groupProduct`.

## The word of a compatible family

For [WL] `prop:regrouping`, `StepGroup.IsCompatibleFamily.word_insertion` in
`GroupFamilyWord` applies the elementary contraction formula to the intervals of a whole family.
It identifies the word of the insertions with the numerical factor of the union of the
constituents times the word of the untouched members and marked polymers.
`StepGroup.IsCompatibleFamily.word_base` identifies the latter word on the base of the
union term. `StepGroup.hasSum_word_insertion` then passes from the sum over constituent
sets to the sum of insertion words in `eq:regrouped`.

## Open items

For the application to `eq:pre-grouping`, one still needs to identify the concrete tensors
and transports from `lem:word-expansion` and `prop:marked-polymers`, verify the word bound
used in `hasSum_regrouping_of_sizeBound`, and establish the background locality of these
insertions in `prop:regrouping`.

## References

[WL] `def:groups-of-step`, `prop:regrouping`, `eq:projective-norm`, `eq:group-product`,
`eq:group-sup`, `lem:new-insertions`.
-/

@[expose] public section

open Finset PiTensorProduct
open scoped Matrix.Norms.L2Operator TensorProduct ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

/-- The elements of a list along the arc of one place. -/
@[simp]
theorem CyclicArc.elems_single {κ β : Type*} {γ : κ → List β} (p : Σ c, Fin (γ c).length) :
    elems (γ (single p).1) (single p).2 = [(γ p.1).get p.2] := by
  rw [elems_eq_map_get]
  simp [single, toList, pos, Nat.mod_eq_of_lt p.2.isLt]

/-! ### The pieces of a marked polymer -/

section Pieces

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Finite κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}
  (M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk))

/-- **The pieces of a marked polymer** on which its tensor acts ([WL] `def:groups-of-step`): the
pieces of its groups of components. -/
def MarkedConstituent.tensorPieces : Finset (Σ c, CyclicArc (γ c).length) :=
  (Set.toFinite {I | ∃ R ∈ (M.groups TermGroup.body).parts, I ∈ M.groupPieces R}).toFinset

variable {M} in
@[simp]
theorem MarkedConstituent.mem_tensorPieces {I : Σ c, CyclicArc (γ c).length} :
    I ∈ M.tensorPieces ↔ ∃ R ∈ (M.groups TermGroup.body).parts, I ∈ M.groupPieces R := by
  simp [tensorPieces]

end Pieces

namespace StepGroup

open TermConstituent CyclicArc

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  [DecidableEq (TermGroup C γ t.label.ord_le)] (A : StepGroup hk F P)

/-- **The untouched members of a group** ([WL] `def:groups-of-step`): the members which no
component of its marked polymers touches. -/
abbrev untouchedMembers : Finset (TermGroup C γ t.label.ord_le) :=
  A.constituents.toLeft.toLeft \ A.constituents.toRight.biUnion fun M ↦ M.touched

variable {A} in
theorem mem_constituents_of_mem_untouchedMembers {W : TermGroup C γ t.label.ord_le}
    (hW : W ∈ A.untouchedMembers) : .inl (.inl W) ∈ A.constituents :=
  mem_toLeft.1 (mem_toLeft.1 (mem_sdiff.1 hW).1)

variable [Finite κ]

omit [Finite κ] in
/-- The intervals of the untouched members are factors of the group. -/
theorem mem_factors_of_mem_intervals {W : TermGroup C γ t.label.ord_le}
    (hW : W ∈ A.untouchedMembers) {I : Σ c, CyclicArc (γ c).length} (hI : I ∈ W.2.intervals) :
    I ∈ A.factors :=
  .inl ⟨W, mem_constituents_of_mem_untouchedMembers hW, hI⟩

omit [DecidableEq (TermGroup C γ t.label.ord_le)] in
/-- The pieces of the marked polymers are factors of the group. -/
theorem mem_factors_of_mem_tensorPieces
    {M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le)} (hM : M ∈ A.constituents.toRight)
    {I : Σ c, CyclicArc (γ c).length} (hI : I ∈ M.tensorPieces) : I ∈ A.factors :=
  .inr ⟨M, mem_toRight.1 hM, MarkedConstituent.mem_tensorPieces.1 hI⟩

/-- **The arcs of the factors of a group** ([WL] `def:groups-of-step`): those of its transports,
the intervals of its untouched members and the pieces of its marked polymers. -/
abbrev factorArc :=
  CyclicArc.factorArc A.transportArcs A.untouchedMembers (fun W ↦ W.2.intervals)
    A.constituents.toRight fun M ↦ M.tensorPieces

omit [DecidableEq (TermGroup C γ t.label.ord_le)] in
/-- No transport shares a place with a factor. -/
private theorem notMem_places_of_mem_transportArcs {I J : Σ c, CyclicArc (γ c).length}
    {p : Σ c, Fin (γ c).length} (hI : I ∈ A.transportArcs) (hJ : J ∈ A.factors)
    (hp : p ∈ places I) : p ∉ places J := fun hpJ ↦
  (A.mem_biUnion_places_transportArcs.1 (mem_biUnion.2 ⟨I, hI, hp⟩)).2 ⟨J, hJ, hpJ⟩

/-- An untouched member shares no place with a marked polymer. -/
private theorem notMem_places_of_mem_untouchedMembers {W : TermGroup C γ t.label.ord_le}
    {M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
      (TermGroup C γ t.label.ord_le)} {I J : Σ c, CyclicArc (γ c).length}
    {p : Σ c, Fin (γ c).length} (hW : W ∈ A.untouchedMembers) (hI : I ∈ W.2.intervals)
    (hM : M ∈ A.constituents.toRight) (hJ : J ∈ M.tensorPieces) (hp : p ∈ places I) :
    p ∉ places J := fun hpJ ↦ by
  obtain ⟨R, hR, hJ⟩ := MarkedConstituent.mem_tensorPieces.1 hJ
  exact (mem_sdiff.1 hW).2 <| mem_biUnion.2 ⟨M, hM,
    (A.isTerm.touchingValid.member_of_mem_groupPlaces A.pairwise_admissible
      F.incompatible_of_not_disjoint (mem_toRight.1 hM) hR
      (mem_constituents_of_mem_untouchedMembers hW)
      (MarkedConstituent.places_subset_groupPlaces hJ hpJ) (W.2.places_subset_of_mem hI hp)).1⟩

/-- **A place lies in at most one factor of a group** ([WL] `def:groups-of-step`). -/
theorem factorArc_eq_of_mem_places {i j} {p : Σ c, Fin (γ c).length}
    (hi : p ∈ places (A.factorArc i)) (hj : p ∈ places (A.factorArc j)) : i = j := by
  rcases i with ⟨I, hI⟩ | ⟨⟨W, hW⟩, I, hI⟩ | ⟨⟨M, hM⟩, I, hI⟩ <;>
    rcases j with ⟨J, hJ⟩ | ⟨⟨V, hV⟩, J, hJ⟩ | ⟨⟨M', hM'⟩, J, hJ⟩ <;>
    change p ∈ places I at hi <;> change p ∈ places J at hj
  · obtain rfl : I = J := by_contra fun hne ↦
      disjoint_left.1 (A.pairwiseDisjoint_transportArcs hI hJ hne) hi hj
    rfl
  · exact (A.notMem_places_of_mem_transportArcs hI (A.mem_factors_of_mem_intervals hV hJ)
      hi hj).elim
  · exact (A.notMem_places_of_mem_transportArcs hI (A.mem_factors_of_mem_tensorPieces hM' hJ)
      hi hj).elim
  · exact (A.notMem_places_of_mem_transportArcs hJ (A.mem_factors_of_mem_intervals hW hI)
      hj hi).elim
  · obtain rfl : W = V := by_contra fun hne ↦
      A.pairwise_admissible (mem_constituents_of_mem_untouchedMembers hW)
        (mem_constituents_of_mem_untouchedMembers hV) (by simpa using hne)
        (F.incompatible_of_not_disjoint W V (not_disjoint_iff.2
          ⟨p, W.2.places_subset_of_mem hI hi, V.2.places_subset_of_mem hJ hj⟩))
    obtain rfl : I = J := by_contra fun hne ↦
      disjoint_left.1 (W.2.pairwiseDisjoint_places hI hJ hne) hi hj
    rfl
  · exact (A.notMem_places_of_mem_untouchedMembers hW hI hM' hJ hi hj).elim
  · exact (A.notMem_places_of_mem_transportArcs hJ (A.mem_factors_of_mem_tensorPieces hM hI)
      hj hi).elim
  · exact (A.notMem_places_of_mem_untouchedMembers hV hJ hM hI hj hi).elim
  · obtain ⟨R, hR, hIR⟩ := MarkedConstituent.mem_tensorPieces.1 hI
    obtain ⟨R', hR', hJR⟩ := MarkedConstituent.mem_tensorPieces.1 hJ
    obtain ⟨rfl, rfl⟩ := A.isTerm.eq_of_mem_groupPlaces A.pairwise_admissible
      F.incompatible_of_not_disjoint (mem_toRight.1 hM) (mem_toRight.1 hM') hR hR'
      (MarkedConstituent.places_subset_groupPlaces hIR hi)
      (MarkedConstituent.places_subset_groupPlaces hJR hj)
    obtain rfl : I = J := by_contra fun hne ↦
      disjoint_left.1 (pairwiseDisjoint_maximalArcSet hIR hJR hne) hi hj
    rfl

/-- The arcs of the factors are nonempty. -/
theorem len_factorArc_pos (i) : 0 < (A.factorArc i).2.len := by
  rcases i with ⟨I, hI⟩ | ⟨⟨W, hW⟩, I, hI⟩ | ⟨⟨M, hM⟩, I, hI⟩
  · exact (A.len_eq_one_of_mem_transportArcs hI).symm ▸ Nat.one_pos
  · exact W.2.len_pos I hI
  · obtain ⟨R, -, hI⟩ := MarkedConstituent.mem_tensorPieces.1 hI
    exact hI.1

theorem factorArc_injective : Function.Injective A.factorArc := fun i _ he ↦
  A.factorArc_eq_of_mem_places (head_mem_places (A.len_factorArc_pos i))
    (he ▸ head_mem_places (A.len_factorArc_pos i))

/-- The factors of a group cover its intervals and nothing else ([WL] `def:groups-of-step`). -/
theorem exists_mem_places_factorArc {p : Σ c, Fin (γ c).length} :
    (∃ i, p ∈ places (A.factorArc i)) ↔ p ∈ A.toInsertionGroup.places := by
  constructor
  · rintro ⟨⟨I, hI⟩ | ⟨⟨W, hW⟩, I, hI⟩ | ⟨⟨M, hM⟩, I, hI⟩, hp⟩
    · exact A.biUnion_places_transportArcs_subset (mem_biUnion.2 ⟨I, hI, hp⟩)
    · exact A.mem_places_toInsertionGroup.2 <|
        ArcMergeData.pieces_subset_arcSet (D := mergeData F.Incompatible)
          (mem_coe.2 (mem_constituents_of_mem_untouchedMembers hW))
          (W.2.places_subset_of_mem hI hp)
    · obtain ⟨R, hR, hI⟩ := MarkedConstituent.mem_tensorPieces.1 hI
      exact A.mem_places_toInsertionGroup.2 <|
        ArcMergeData.pieces_subset_arcSet (D := mergeData F.Incompatible)
          (mem_coe.2 (mem_toRight.1 hM)) (M.occupied_subset_pieces
            (MarkedConstituent.groupPlaces_subset hR
              (MarkedConstituent.places_subset_groupPlaces hI hp)))
  · intro hp
    by_cases hf : ∃ I ∈ A.factors, p ∈ places I
    · obtain ⟨W, hW, hpW⟩ | ⟨M, hM, hpM⟩ := A.exists_mem_factors_iff.1 hf
      · obtain ⟨I, hI, hpI⟩ := W.2.mem_places.1 hpW
        exact ⟨.inr (.inl ⟨⟨W, hW⟩, I, hI⟩), hpI⟩
      · obtain ⟨R, hR, I, hI, hpI⟩ :=
          A.isTerm.touchingValid.exists_groupPiece (mem_toRight.1 hM) hpM
        exact ⟨.inr (.inr ⟨⟨M, hM⟩, I, MarkedConstituent.mem_tensorPieces.2 ⟨R, hR, hI⟩⟩), hpI⟩
    · obtain ⟨I, hI, hpI⟩ := mem_biUnion.1 (A.mem_biUnion_places_transportArcs.2 ⟨hp, hf⟩)
      exact ⟨.inl ⟨I, hI⟩, hpI⟩

/-- **The factors of a group tile its intervals** ([WL] `def:groups-of-step`): the transports, the
intervals of the untouched members and the pieces of the marked polymers are disjoint, cover the
intervals of the group, and no interval begins inside one of them, also if it is a whole loop. -/
theorem isTiling_factorArcs :
    IsTiling (univ.image A.factorArc) A.toInsertionGroup.intervals where
  isDisjointArcs := by
    refine ⟨fun J hJ ↦ ?_, fun J hJ J' hJ' hne ↦ disjoint_left.2 fun p hp hp' ↦ hne ?_⟩
    · obtain ⟨i, -, rfl⟩ := mem_image.1 hJ
      exact A.len_factorArc_pos i
    · obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hJ)
      obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hJ')
      rw [A.factorArc_eq_of_mem_places hp hp']
  isDisjointArcs_intervals :=
    ⟨A.toInsertionGroup.len_pos, A.toInsertionGroup.pairwiseDisjoint_places⟩
  biUnion_places := by
    ext p
    rw [image_biUnion, mem_biUnion, ← InsertionGroup.places, ← A.exists_mem_places_factorArc]
    simp only [mem_univ, true_and]
  head_eq := by
    intro I hI J hi hp
    obtain ⟨i, -, rfl⟩ := mem_image.1 hi
    rcases i with ⟨J, hJ⟩ | ⟨⟨W, hW⟩, J, hJ⟩ | ⟨⟨M, hM⟩, J, hJ⟩
    · obtain ⟨p, -, -, rfl⟩ := A.mem_transportArcs.1 hJ
      exact (mem_singleton.1 (places_single p ▸ hp)).symm
    · exact A.head_eq_of_mem_factor hI (A.mem_factors_of_mem_intervals hW hJ) hp
    · exact A.head_eq_of_mem_factor hI (A.mem_factors_of_mem_tensorPieces hM hJ) hp

/-- The family of the arcs of the factors of a group ([WL] `def:groups-of-step`). -/
abbrev factorArcs : Finset (Σ c, CyclicArc (γ c).length) := univ.image A.factorArc

/-! ### The contraction of a group -/

/-- **The contraction of a group of the step** ([WL] `def:groups-of-step`): the trilinear map which
contracts a tensor over the transports, the tensors of the untouched members and those of the
marked polymers along the intervals of the group, in the order of each loop. It depends only on
the group. -/
def contraction :
    (⨂[ℂ] I : A.transportArcs, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) →ₗ[ℂ]
      (⨂[ℂ] W : A.untouchedMembers, ⨂[ℂ] I : W.1.2.intervals,
        Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) →ₗ[ℂ]
      (⨂[ℂ] M : A.constituents.toRight, ⨂[ℂ] I : M.1.tensorPieces,
        Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) →ₗ[ℂ]
      ⨂[ℂ] I : A.toInsertionGroup.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ :=
  A.isTiling_factorArcs.contractFactors ℂ (fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ)
    A.factorArc_injective

/-- **The contraction of elementary tensors** ([WL] `def:groups-of-step`): for operators `B J` at
the factors, the tensor over the intervals of their ordered products. Since elementary tensors
span, this determines the contraction. -/
theorem contraction_tprod
    (B : ∀ J : Σ c, CyclicArc (γ c).length, Matrix (Fin (d J.1)) (Fin (d J.1)) ℂ) :
    A.contraction (⨂ₜ[ℂ] I : A.transportArcs, B I)
      (⨂ₜ[ℂ] W : A.untouchedMembers, ⨂ₜ[ℂ] I : W.1.2.intervals, B I)
      (⨂ₜ[ℂ] M : A.constituents.toRight, ⨂ₜ[ℂ] I : M.1.tensorPieces, B I) =
      ⨂ₜ[ℂ] I : A.toInsertionGroup.intervals,
        orderedProd (𝒳 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ) A.factorArcs B I :=
  A.isTiling_factorArcs.contractFactors_tprod (𝒜 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ)
    A.factorArc_injective B

/-- **The contraction does not increase the product of the projective norms** ([WL]
`eq:projective-norm`, `eq:group-sup`). -/
theorem norm_contraction_le
    (y : ⨂[ℂ] I : A.transportArcs, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
    (u : ⨂[ℂ] W : A.untouchedMembers, ⨂[ℂ] I : W.1.2.intervals,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
    (m : ⨂[ℂ] M : A.constituents.toRight, ⨂[ℂ] I : M.1.tensorPieces,
      Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    ‖A.contraction y u m‖ ≤ ‖y‖ * ‖u‖ * ‖m‖ :=
  A.isTiling_factorArcs.norm_contractFactors_le
    (𝒜 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ) A.factorArc_injective y u m

/-- With transports in place of all the factors, the contraction is the tensor of the transports
along the intervals of the group: every bond of an interval is read once, in its order ([WL]
`def:groups-of-step`). -/
theorem contraction_transport
    (u : ∀ c, Bond C.size → Matrix (Fin (d c)) (Fin (d c)) ℂ) :
    A.contraction (transportTensor ℂ u A.transportArcs)
      (⨂ₜ[ℂ] W : A.untouchedMembers, transportTensor ℂ u W.1.2.intervals)
      (⨂ₜ[ℂ] M : A.constituents.toRight, transportTensor ℂ u M.1.tensorPieces) =
      transportTensor ℂ u A.toInsertionGroup.intervals :=
  (A.contraction_tprod fun J ↦ ((elems (γ J.1) J.2).map (u J.1)).prod).trans <|
    congrArg (PiTensorProduct.tprod ℂ) <| funext fun I ↦
      A.isTiling_factorArcs.orderedProd_transport u I.2

/-! ### The insertion of a group -/

/-- **The insertion `Y_𝒢` of a group of the step** ([WL] `def:groups-of-step`): a numerical factor
times the contraction, along its intervals and in the order of each loop, of the transports between
its factors, the insertions `y W` of its untouched members and the tensors `h M` of its marked
polymers.

The numerical factor is `TermConstituent.termFactor`, the product of
* `u_λ / #T` for each link `λ = (T, 𝒞)` which a marked polymer of the group carries, with `u_λ` the
  `linkFactor` of `φ` and `φ₀`;
* `v_𝒞 / s(𝒞)` for each vacuum occurrence `𝒞` which a marked polymer of the group carries, with
  `v_𝒞` the `vacuumOccurrenceFactor` of `φ₀` and `s(𝒞)` the number of the marked polymers of the
  group with which `𝒞` is incompatible;
* `(-φ_k(Γ))ⁿ / n!` for each old cluster `Γ` of multiplicity `n`, with `φ_k` the numbers
  `F.clusterNumber`.

The source has no weights `1 / #T` and `1 / s(𝒞)` in `Y_𝒢`: they are the weights of the choices of
the carriers, which it keeps in the index. For a sequence of `m` old occurrences it has
`((-1)^m / m!) ∏_j φ_k(Γ_j)`; here the sequences with the same multiplicities are summed (see
`TermConstituent.constituentFactor`). The sum over the groups is the same.

The functions `φ` and `φ₀` of the multisets of polymers are arbitrary. The application takes the
weights of the clusters at the configuration and at the reference data, `Cubes.clusterWeight P H`
and `Cubes.clusterWeight P R` for the vacuum activities `H` and `R`, as in
`TermConstituent.numericalFactor`. The operators `u c b`, `y W` and `h M` are arbitrary too: in the
application `u c b` is the transport of the loop `c` along the bond `b`, `y W` the insertion of the
member `W`, and `h M` the tensor `e^{-Ψ_∘(M)} H̃(M)` over the pieces of `M`. -/
def insertion (φ φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (u : ∀ c, Bond C.size → Matrix (Fin (d c)) (Fin (d c)) ℂ)
    (y : ∀ W : TermGroup C γ t.label.ord_le,
      ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
    (h : ∀ M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
        (TermGroup C γ t.label.ord_le),
      ⨂[ℂ] I : M.tensorPieces, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) :
    ⨂[ℂ] I : A.toInsertionGroup.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ :=
  termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber A.constituents •
    A.contraction (transportTensor ℂ u A.transportArcs)
      (⨂ₜ[ℂ] W : A.untouchedMembers, y W) (⨂ₜ[ℂ] M : A.constituents.toRight, h M)

/-- **The insertion of a group for elementary tensors** ([WL] `def:groups-of-step`): if the
insertions of the members and the tensors of the marked polymers are the tensors of operators
`B J` at their arcs, and `B` is the transport of the bond at the other places of the group, then
the insertion is the numerical factor times the tensor of the ordered products of the `B J` along
the intervals. -/
theorem insertion_tprod (φ φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
    (u : ∀ c, Bond C.size → Matrix (Fin (d c)) (Fin (d c)) ℂ)
    (B : ∀ J : Σ c, CyclicArc (γ c).length, Matrix (Fin (d J.1)) (Fin (d J.1)) ℂ)
    (hB : ∀ p : Σ c, Fin (γ c).length, CyclicArc.single p ∈ A.transportArcs →
      B (CyclicArc.single p) = u p.1 ((γ p.1).get p.2)) :
    A.insertion φ φ₀ u (fun W ↦ ⨂ₜ[ℂ] I : W.2.intervals, B I)
      (fun M ↦ ⨂ₜ[ℂ] I : M.tensorPieces, B I) =
      termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber A.constituents •
        ⨂ₜ[ℂ] I : A.toInsertionGroup.intervals,
        orderedProd (𝒳 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ) A.factorArcs B I := by
  have hu (I : A.transportArcs) :
      B I = ((elems (γ I.1.1) I.1.2).map (u I.1.1)).prod := by
    obtain ⟨I, hI⟩ := I
    obtain ⟨p, -, -, rfl⟩ := A.mem_transportArcs.1 hI
    rw [hB p hI, elems_single, List.map_singleton, List.prod_singleton]
    rfl
  rw [insertion, transportTensor_eq_tprod_of_eq ℂ u A.transportArcs B hu, A.contraction_tprod]

/-- **The insertion of a group is a contraction of its transports, its untouched members and its
marked tensors** ([WL] `def:groups-of-step`, `eq:projective-norm`, first part of `eq:group-sup`).
There are disjoint arcs `S` inside the intervals of the group and a trilinear map `K`, which depend
only on the group, such that `K` does not increase the product of the projective norms, `K`
multiplies the operators at the factors in the order of the loops, and the insertion at any data
is the numerical factor of the group times the value of `K`. -/
theorem exists_contraction_insertion :
    ∃ S : Finset (Σ c, CyclicArc (γ c).length),
      (S : Set (Σ c, CyclicArc (γ c).length)).PairwiseDisjoint places ∧
      S.biUnion places ⊆ A.toInsertionGroup.places ∧
      ∃ K : (⨂[ℂ] I : S, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) →ₗ[ℂ]
          (⨂[ℂ] W : A.untouchedMembers, ⨂[ℂ] I : W.1.2.intervals,
            Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) →ₗ[ℂ]
          (⨂[ℂ] M : A.constituents.toRight, ⨂[ℂ] I : M.1.tensorPieces,
            Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ) →ₗ[ℂ]
          ⨂[ℂ] I : A.toInsertionGroup.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ,
        (∀ y u m, ‖K y u m‖ ≤ ‖y‖ * ‖u‖ * ‖m‖) ∧
        (∀ B : ∀ J : Σ c, CyclicArc (γ c).length, Matrix (Fin (d J.1)) (Fin (d J.1)) ℂ,
          K (⨂ₜ[ℂ] I : S, B I)
            (⨂ₜ[ℂ] W : A.untouchedMembers, ⨂ₜ[ℂ] I : W.1.2.intervals, B I)
            (⨂ₜ[ℂ] M : A.constituents.toRight, ⨂ₜ[ℂ] I : M.1.tensorPieces, B I) =
            ⨂ₜ[ℂ] I : A.toInsertionGroup.intervals,
        orderedProd (𝒳 := fun c ↦ Matrix (Fin (d c)) (Fin (d c)) ℂ) A.factorArcs B I) ∧
        ∀ φ φ₀ u y h, A.insertion φ φ₀ u y h =
          termFactor (linkFactor φ φ₀) (vacuumOccurrenceFactor φ₀) F.clusterNumber
            A.constituents •
          K (transportTensor ℂ u S)
            (⨂ₜ[ℂ] W : A.untouchedMembers, y W) (⨂ₜ[ℂ] M : A.constituents.toRight, h M) :=
  ⟨A.transportArcs, A.pairwiseDisjoint_transportArcs, A.biUnion_places_transportArcs_subset,
    A.contraction, A.norm_contraction_le, A.contraction_tprod, fun _ _ _ _ _ ↦ rfl⟩

end StepGroup

/-! ### The bound of the insertion -/

namespace StepGroup

open TermConstituent CyclicArc

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] [Fintype κ] {γ : κ → List (Bond C.size)}
  {k : ℕ} {hk : k + 1 ≤ C.k} {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
  {F : DressedLoopForm t γ (d := d)} {P : Finset (Finset (C.pi (k + 1) hk).Idx)}
  [DecidableEq (TermGroup C γ t.label.ord_le)] {X : Type*} {D : Set X}
  (φ : X → Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
  (φ₀ : Multiset (Finset (C.pi (k + 1) hk).Idx) → ℂ)
  (H : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
    (TermGroup C γ t.label.ord_le) → X → ℝ≥0∞)

/-- **The insertion of a group is at most its product** at a configuration `x` of the space `D` of
the step ([WL] `eq:group-sup`). The transports are those of the configuration
`e^{iB¹} ⋯ e^{iBᵐ} U`, the members are bounded by their norms over the space of their step, and
the tensors of the marked polymers, with their reference exponentials, by `H M x`. -/
theorem eNorm_insertion_le_groupProduct (A : StepGroup hk F P) {x : X}
    (π : ∀ i, UnitaryRep G (d i)) (hG : G.LieInput) (U : GField G C.size)
    (Bs : List (Form1 N C.size)) {a r : ℝ}
    {y : ∀ W : TermGroup C γ t.label.ord_le,
      ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}
    {h : ∀ M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
        (TermGroup C γ t.label.ord_le),
      ⨂[ℂ] I : M.tensorPieces, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}
    (hx : x ∈ D) (hy : ∀ W ∈ A.untouchedMembers, ‖y W‖ₑ ≤ F.stepNorm W)
    (hh : ∀ M ∈ A.constituents.toRight, ‖h M‖ₑ ≤ H M.forgetLinks x)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    (hBs : ∀ I ∈ A.transportArcs, ∀ b ∈ elems (γ I.1) I.2, ∀ B ∈ Bs,
      B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hb : ∀ I ∈ A.transportArcs, ∀ b ∈ elems (γ I.1) I.2,
      (Bs.map fun B ↦ ‖B b.posCoord.1 b.posCoord.2‖).sum ≤ r / C.L ^ (k + 1)) :
    ‖A.insertion (φ x) φ₀ (fun c ↦ (π c).bondTransportC hG U Bs) y h‖ₑ ≤
      A.groupProduct (a * r) (A.factorProduct D φ φ₀ H) :=
  A.eNorm_contraction_tprod_le_groupProduct φ φ₀ H
    (E := fun W ↦ ⨂[ℂ] I : W.2.intervals, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
    (J := fun M ↦ ⨂[ℂ] I : M.tensorPieces, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ)
    (K := fun y u m ↦ A.contraction y u m) π hG A.transportArcs U Bs hx A.norm_contraction_le
    hy hh ha hr hπ A.pairwiseDisjoint_transportArcs A.biUnion_places_transportArcs_subset hBs hb

/-- **The supremum of the insertion of a group over the space of the step is at most its product**
([WL] `eq:group-sup`). The insertions of the untouched members are those of the dressed loop at a
point `q x` of the space of their step. -/
theorem iSup_eNorm_insertion_le_groupProduct (A : StepGroup hk F P)
    (π : ∀ i, UnitaryRep G (d i)) (hG : G.LieInput) (U : X → GField G C.size)
    (Bs : X → List (Form1 N C.size)) {a r : ℝ}
    {q : X → PairOn N (univ : Finset (Site C.size)) × ((j : ℕ) → Form1 N (C.cellNum j))}
    {h : X → ∀ M : MarkedConstituent (C.pi k t.label.ord_le) (C.pi (k + 1) hk)
        (TermGroup C γ t.label.ord_le),
      ⨂[ℂ] I : M.tensorPieces, Matrix (Fin (d I.1.1)) (Fin (d I.1.1)) ℂ}
    (hq : ∀ x ∈ D, q x ∈ F.stepSpace)
    (hh : ∀ x ∈ D, ∀ M ∈ A.constituents.toRight, ‖h x M‖ₑ ≤ H M.forgetLinks x)
    (ha : 0 ≤ a) (hr : 0 ≤ r) (hπ : ∀ i, 2 * (π i).repConst ≤ a)
    (hBs : ∀ x ∈ D, ∀ I ∈ A.transportArcs, ∀ b ∈ elems (γ I.1) I.2, ∀ B ∈ Bs x,
      B b.posCoord.1 b.posCoord.2 ∈ G.lieC)
    (hb : ∀ x ∈ D, ∀ I ∈ A.transportArcs, ∀ b ∈ elems (γ I.1) I.2,
      ((Bs x).map fun B ↦ ‖B b.posCoord.1 b.posCoord.2‖).sum ≤ r / C.L ^ (k + 1)) :
    ⨆ x ∈ D, ‖A.insertion (φ x) φ₀ (fun c ↦ (π c).bondTransportC hG (U x) (Bs x))
        (fun W ↦ F.insertion W ((q x).1.restrict (subset_univ _)) (q x).2) (h x)‖ₑ ≤
      A.groupProduct (a * r) (A.factorProduct D φ φ₀ H) :=
  iSup₂_le fun x hx ↦ A.eNorm_insertion_le_groupProduct φ φ₀ H π hG (U x) (Bs x) hx
    (fun W _ ↦ le_iSup₂ (f := fun p (_ : p ∈ F.stepSpace) ↦
      ‖F.insertion W (p.1.restrict (subset_univ _)) p.2‖ₑ) (q x) (hq x hx))
    (hh x hx) ha hr hπ (hBs x hx) (hb x hx)

end StepGroup

end CoreLean.WilsonLoop
