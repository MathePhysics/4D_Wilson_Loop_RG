module

public import CoreLean.WilsonLoop.Cluster.MergeClasses
public import CoreLean.WilsonLoop.ForMathlib.Order.Partition.MergeTies
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.MergeClasses
public import CoreLean.WilsonLoop.Proof.OldOccurrences
public import Mathlib.Data.Finset.Sum

/-!
# The old occurrences in the terms of the step — [WL] `eq:pre-grouping`, `prop:regrouping`

In the inductive step ([WL] `sec:groups-of-step`) the dressed loop of the step `k` is expanded into
*terms* `t = (𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))`: a family `𝔅` of groups of the step `k`, the data
`(𝔜, 𝔐, 𝓛, 𝒪)` of the step `k + 1`, and the old occurrences `(Γ_j)` of `eq:old-occurrences`, which
expand the interaction `Q_k(𝔅)`.  The terms are then regrouped into families of compatible groups
of the step `k + 1` (`def:groups-of-step`, `prop:regrouping`).  This file inserts the old
occurrences, in their vertex form (`DressedLoopForm.hasSum_interaction_occurrenceVertices`), into
such an expansion, and carries out the regrouping for the part of a term which consists of its
members and its occurrence vertices.

## Main definitions

* `DressedLoopForm.OldVertexSet F 𝔅`: the finite sets of occurrence vertices `(Γ, n)`, `n ≥ 1`, of
  pairwise distinct old clusters of the family `𝔅`.
* `DressedLoopForm.occurrenceFactor F V`: `Π_{(Γ, n) ∈ V} (-φ_k(Γ))ⁿ / n!`, the numerical factor of
  the occurrence vertices `V`.
* `DressedLoopForm.familyWord`: the word `w_k(𝔅)` of a family, `0` on the other sets of groups.
* `OccurrenceConstituent`, `OccurrenceAdmissible R`: the constituents of the old-occurrence part
  of a term, the members and the occurrence vertices, and the admissibility of two of them in one
  term (members related by `R`, occurrence vertices with distinct clusters).
* `DressedLoopForm.IsOccurrenceValid F A`, `DressedLoopForm.groupOccurrenceFactor F A`: a set `A`
  of constituents whose vertices are old occurrence vertices of its own members, and the factor of
  its vertices on such a set (`0` on the others).

## Main statements

* `DressedLoopForm.hasSum_sigma_occurrenceFactor_mul`: **[WL] `eq:old-occurrences` inserted into an
  expansion** `Σ_𝔅 Q_k(𝔅) g(𝔅)`, `g(𝔅) = Σ_τ h(𝔅, τ)`: the sum over the terms `(𝔅, V, τ)` of
  `Π_{(Γ, n) ∈ V} (-φ_k(Γ))ⁿ / n! · h(𝔅, τ)`, when it converges absolutely, as [WL]
  `prop:regrouping` assumes; `IsDressed.hasSum_sigma_occurrenceFactor_mul` in the class.
* `DressedLoopForm.value_eq_tsum_occurrenceFactor_mul`: the dressed loop expanded into its old
  occurrences.
* `DressedLoopForm.tsum_sigma_occurrenceFactor_mul_eq_tsum_isCompatibleMergeFamily`: **the
  regrouping of the members and the occurrence vertices**: for every merging condition `P` which
  ties an occurrence vertex to a member incompatible with one of its groups
  (`def:groups-of-step`(v)), the sum over the terms `(𝔅, V)` is the sum over the families `𝔉` of
  compatible groups, with the factor `Π_{𝒢 ∈ 𝔉}` of the vertices of each group, valid for its own
  members.
* `DressedLoopForm.tsum_interaction_mul_eq_tsum_isCompatibleMergeFamily`: the two combined,
  `Σ_𝔅 Q_k(𝔅) g(𝔅)` as a sum over the families of compatible groups.

## Implementation notes

* **The occurrence vertices are constituents.**  [WL] takes the groups of the step `k` of the old
  occurrences as constituents, with the factor `(-1)^m / m!` of the sequences.  The groups of one
  occurrence lie in one group of the step `k + 1`, and so do the copies of one cluster
  (`HardCoreGas.IsCluster.mergeSetoid_of_copies`), so that each cluster of the occurrences, with
  its multiplicity, goes whole to one group: the vertex `(Γ, n)` of `sec:count`.  The factor
  `m! / Π_𝒢 m_𝒢!` of the sequences which induce given sequences in the groups is absorbed in the
  passage to the vertices (`DressedLoopForm.hasSum_interaction_occurrenceVertices`), and the
  factor of a term is the product of the factors of its groups
  (`tsum_sigma_occurrenceFactor_mul_eq_tsum_isCompatibleMergeFamily`).
* **The constituents** of the old-occurrence part of a term are `Q ⊕ (Multiset Q × ℕ)`, `Q` the
  groups of the step `k`: the members of `𝔅` on the left and the occurrence vertices on the right
  (`Finset.disjSum`, `Finset.toLeft`, `Finset.toRight`).  The admissibility
  `OccurrenceAdmissible R` is pairwise: `R` between members (for the families: compatibility and
  disjoint intervals), distinct clusters between vertices; the conditions which are not pairwise
  (`n ≥ 1`, and that a cluster is incompatible with *some* member) are the validity
  `IsOccurrenceValid`, which is local to the groups because `P` ties a vertex to the members with
  which it is incompatible
  (`Finset.IsMergeFamily.mem_of_apply_singleton`).
* **The rest of the term.**  The data `τ` of the step `k + 1` (`𝔜`, `𝔐`, the links and the vacuum
  occurrences of `eq:link-expansion` and `eq:vacuum-occurrences`) are not yet formalised; here
  they are an arbitrary family `τ 𝔅` with the values `h 𝔅`, and the factor `g` of the regrouping
  is a function of the members.  Its factorisation over the groups (the word of the insertions
  `Y_𝒢`) is not treated here.

## References

* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `eq:pre-grouping`,
  `eq:old-occurrences`, `def:groups-of-step` and the remark after it, `prop:regrouping`,
  `sec:count`.
-/

@[expose] public section

open scoped Nat

noncomputable section

namespace Finset

/-- **The right parts of a union**: the right part of the union of a family of finite sets of a sum
type is the union of their right parts. -/
theorem toRight_sup {ι α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset ι)
    (f : ι → Finset (α ⊕ β)) : (s.sup f).toRight = s.biUnion fun i ↦ (f i).toRight := by
  ext b
  simp

end Finset

namespace CoreLean.WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)}

/-! ### The constituents of the old-occurrence part of a term -/

section Constituents

variable {Q : Type*}

/-- **The admissibility of two constituents in the old-occurrence part of a term** ([WL]
`prop:regrouping`), on the constituents `Q ⊕ (Multiset Q × ℕ)`: two members of the family (on the
left) are related by `R` (for the families of a dressed loop, compatible with disjoint
intervals), two occurrence vertices (on the right) have distinct clusters, and a member and a
vertex are always admissible together. -/
def OccurrenceAdmissible (R : Q → Q → Prop) :
    Q ⊕ (Multiset Q × ℕ) → Q ⊕ (Multiset Q × ℕ) → Prop
  | .inl W, .inl W' => R W W'
  | .inr v, .inr v' => v.1 ≠ v'.1
  | _, _ => True

/-- A set of constituents is pairwise admissible iff its members are pairwise `R` and its
occurrence vertices have pairwise distinct clusters. -/
theorem pairwise_occurrenceAdmissible_iff {R : Q → Q → Prop}
    {s : Finset (Q ⊕ (Multiset Q × ℕ))} :
    (s : Set (Q ⊕ (Multiset Q × ℕ))).Pairwise (OccurrenceAdmissible R) ↔
      (s.toLeft : Set Q).Pairwise R ∧
        (s.toRight : Set (Multiset Q × ℕ)).Pairwise fun v v' ↦ v.1 ≠ v'.1 := by
  constructor
  · intro h
    refine ⟨fun W hW W' hW' hne ↦ ?_, fun v hv v' hv' hne ↦ ?_⟩
    · exact h (Finset.mem_toLeft.1 hW) (Finset.mem_toLeft.1 hW') (Sum.inl_injective.ne hne)
    · exact h (Finset.mem_toRight.1 hv) (Finset.mem_toRight.1 hv') (Sum.inr_injective.ne hne)
  · rintro ⟨hl, hr⟩ (W | v) hx (W' | v') hy hne
    · exact hl (Finset.mem_toLeft.2 hx) (Finset.mem_toLeft.2 hy) fun h ↦ hne (h ▸ rfl)
    · trivial
    · trivial
    · exact hr (Finset.mem_toRight.2 hx) (Finset.mem_toRight.2 hy) fun h ↦ hne (h ▸ rfl)

end Constituents

variable (C γ) in
/-- **The constituents of the old-occurrence part of a term** ([WL] `def:groups-of-step`): the
groups of the step `k` (the members of the family, on the left) and the occurrence vertices
`(Γ, n)` (on the right). -/
abbrev OccurrenceConstituent {k : ℕ} (hk : k ≤ C.k) : Type _ :=
  TermGroup C γ hk ⊕ (Multiset (TermGroup C γ hk) × ℕ)

namespace DressedLoopForm

variable (F : DressedLoopForm t γ (d := d))

/-! ### The occurrence vertices of a family -/

/-- **The sets of occurrence vertices of a family** ([WL] `eq:old-occurrences`, `sec:count`): the
finite sets `V` of pairs `(Γ, n)`, `n ≥ 1`, of pairwise distinct clusters `Γ` of the reference gas
of the step `k` incompatible with a member of `𝔅` (`Finsupp.IsGraph`, `oldClusters`). -/
abbrev OldVertexSet (𝔅 : Finset (TermGroup C γ t.label.ord_le)) : Type _ :=
  {V : Finset (Multiset (TermGroup C γ t.label.ord_le) × ℕ) //
    Finsupp.IsGraph V ∧ ∀ v ∈ V, v.1 ∈ F.oldClusters 𝔅}

/-- **The factor of a set of occurrence vertices** ([WL] `eq:old-occurrences` with the sequences of
given multiplicities grouped, `sec:count`): `Π_{(Γ, n) ∈ V} (-φ_k(Γ))ⁿ / n!`. -/
def occurrenceFactor (V : Finset (Multiset (TermGroup C γ t.label.ord_le) × ℕ)) : ℂ :=
  ∏ v ∈ V, (-F.clusterNumber v.1) ^ v.2 / v.2 !

@[simp]
theorem occurrenceFactor_empty : F.occurrenceFactor ∅ = 1 :=
  Finset.prod_empty

theorem norm_occurrenceFactor (V : Finset (Multiset (TermGroup C γ t.label.ord_le) × ℕ)) :
    ‖F.occurrenceFactor V‖ = ∏ v ∈ V, ‖F.clusterNumber v.1‖ ^ v.2 / v.2 ! := by
  simp only [occurrenceFactor, norm_prod, norm_div, norm_pow, norm_neg, RCLike.norm_natCast]

/-- **The old occurrences are monotone in the family**: a cluster incompatible with a member of
`𝔅` is incompatible with a member of any larger family. -/
theorem oldClusters_mono {𝔅 𝔅' : Finset (TermGroup C γ t.label.ord_le)} (h : 𝔅 ⊆ 𝔅') :
    F.oldClusters 𝔅 ⊆ F.oldClusters 𝔅' := fun _ ⟨hΓ, q, hq, W, hW, hqW⟩ ↦
  ⟨hΓ, q, hq, W, h hW, hqW⟩

/-! ### Inserting the old occurrences into an expansion -/

/-- **[WL] `eq:old-occurrences` inserted into an expansion** (`eq:pre-grouping`, the terms
`t = (𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))`): if `Σ_{Γ old} |φ_k(Γ)| < ∞` for every family, `g(𝔅) = Σ_τ h(𝔅, τ)`
for every `𝔅`, and the sum over the terms `(𝔅, V, τ)`, `V` a set of occurrence vertices of `𝔅`,
of the absolute values `|Π_{(Γ, n) ∈ V} (-φ_k(Γ))ⁿ / n! · h(𝔅, τ)|` converges (the hypothesis of
`prop:regrouping`), then `Σ_𝔅 Q_k(𝔅) g(𝔅)` converges to the sum of the terms.  The data `τ` of
the step `k + 1` are arbitrary here. -/
theorem hasSum_interaction_mul {τ : Finset (TermGroup C γ t.label.ord_le) → Type*}
    {h : ∀ 𝔅, τ 𝔅 → ℂ} {g : Finset (TermGroup C γ t.label.ord_le) → ℂ}
    (hφ : ∀ 𝔅, Summable fun Γ : F.oldClusters 𝔅 ↦ ‖F.clusterNumber Γ‖)
    (hh : ∀ 𝔅, HasSum (h 𝔅) (g 𝔅))
    (hs : Summable fun p : Σ 𝔅, F.OldVertexSet 𝔅 × τ 𝔅 ↦
      ‖F.occurrenceFactor p.2.1.1 * h p.1 p.2.2‖) :
    HasSum (fun 𝔅 ↦ F.interaction 𝔅 * g 𝔅)
      (∑' p : Σ 𝔅, F.OldVertexSet 𝔅 × τ 𝔅, F.occurrenceFactor p.2.1.1 * h p.1 p.2.2) :=
  hs.of_norm.hasSum.sigma fun 𝔅 ↦
    (F.hasSum_interaction_occurrenceVertices (hφ 𝔅)).mul (hh 𝔅) (hs.sigma_factor 𝔅).of_norm

/-- **The terms `(𝔅, V, τ)` sum to `Σ_𝔅 Q_k(𝔅) g(𝔅)`** under the hypotheses of
`hasSum_interaction_mul`. -/
theorem hasSum_sigma_occurrenceFactor_mul {τ : Finset (TermGroup C γ t.label.ord_le) → Type*}
    {h : ∀ 𝔅, τ 𝔅 → ℂ} {g : Finset (TermGroup C γ t.label.ord_le) → ℂ}
    (hφ : ∀ 𝔅, Summable fun Γ : F.oldClusters 𝔅 ↦ ‖F.clusterNumber Γ‖)
    (hh : ∀ 𝔅, HasSum (h 𝔅) (g 𝔅))
    (hs : Summable fun p : Σ 𝔅, F.OldVertexSet 𝔅 × τ 𝔅 ↦
      ‖F.occurrenceFactor p.2.1.1 * h p.1 p.2.2‖) :
    HasSum (fun p : Σ 𝔅, F.OldVertexSet 𝔅 × τ 𝔅 ↦ F.occurrenceFactor p.2.1.1 * h p.1 p.2.2)
      (∑' 𝔅, F.interaction 𝔅 * g 𝔅) := by
  rw [(F.hasSum_interaction_mul hφ hh hs).tsum_eq]
  exact hs.of_norm.hasSum

/-- **[WL] `eq:old-occurrences` inserted into an expansion, without further data**: if the sum over
the pairs `(𝔅, V)` of `|Π_{(Γ, n) ∈ V} (-φ_k(Γ))ⁿ / n! · g(𝔅)|` converges, `Σ_𝔅 Q_k(𝔅) g(𝔅)`
converges to the sum of the terms. -/
theorem hasSum_interaction_mul' {g : Finset (TermGroup C γ t.label.ord_le) → ℂ}
    (hφ : ∀ 𝔅, Summable fun Γ : F.oldClusters 𝔅 ↦ ‖F.clusterNumber Γ‖)
    (hs : Summable fun p : Σ 𝔅, F.OldVertexSet 𝔅 ↦ ‖F.occurrenceFactor p.2.1 * g p.1‖) :
    HasSum (fun 𝔅 ↦ F.interaction 𝔅 * g 𝔅)
      (∑' p : Σ 𝔅, F.OldVertexSet 𝔅, F.occurrenceFactor p.2.1 * g p.1) := by
  -- the terms without further data are those with the data `τ 𝔅 = Unit`
  let e : (Σ 𝔅, F.OldVertexSet 𝔅 × Unit) ≃ Σ 𝔅, F.OldVertexSet 𝔅 :=
    { toFun p := ⟨p.1, p.2.1⟩
      invFun p := ⟨p.1, p.2, ()⟩
      left_inv := by rintro ⟨_, _, ⟨⟩⟩; rfl
      right_inv _ := rfl }
  set f : (Σ 𝔅, F.OldVertexSet 𝔅) → ℂ := fun p ↦ F.occurrenceFactor p.2.1 * g p.1
  have hs' : Summable ((‖·‖) ∘ f ∘ e) := hs.comp_injective e.injective
  have h := F.hasSum_interaction_mul (τ := fun _ ↦ Unit) (h := fun 𝔅 _ ↦ g 𝔅) hφ
    (fun 𝔅 ↦ hasSum_unique fun _ : Unit ↦ g 𝔅) hs'
  exact (e.tsum_eq f) ▸ h

/-- **The pairs `(𝔅, V)` sum to `Σ_𝔅 Q_k(𝔅) g(𝔅)`** under the hypotheses of
`hasSum_interaction_mul'`. -/
theorem hasSum_sigma_occurrenceFactor_mul' {g : Finset (TermGroup C γ t.label.ord_le) → ℂ}
    (hφ : ∀ 𝔅, Summable fun Γ : F.oldClusters 𝔅 ↦ ‖F.clusterNumber Γ‖)
    (hs : Summable fun p : Σ 𝔅, F.OldVertexSet 𝔅 ↦ ‖F.occurrenceFactor p.2.1 * g p.1‖) :
    HasSum (fun p : Σ 𝔅, F.OldVertexSet 𝔅 ↦ F.occurrenceFactor p.2.1 * g p.1)
      (∑' 𝔅, F.interaction 𝔅 * g 𝔅) := by
  rw [(F.hasSum_interaction_mul' hφ hs).tsum_eq]
  exact hs.of_norm.hasSum

/-! ### The regrouping of the members and the occurrence vertices -/

/-- **A set of constituents with valid occurrence vertices** ([WL] `eq:old-occurrences`,
`def:groups-of-step`): every occurrence vertex `(Γ, n)` of `A` (on the right) has `n ≥ 1` and a
cluster `Γ` of the reference gas incompatible with a member of `A` (on the left).  For a group of
the step `k + 1` this asks that its old occurrences be those of its own members. -/
def IsOccurrenceValid (A : Finset (OccurrenceConstituent C γ t.label.ord_le)) : Prop :=
  ∀ v ∈ A.toRight, v.2 ≠ 0 ∧ v.1 ∈ F.oldClusters A.toLeft

open scoped Classical in
/-- **The occurrence factor of a group** ([WL] `def:groups-of-step`, the insertion `Y_𝒢`: "and
`((-1)^m / m!) Π_j φ_k(Γ_j)` for the sequence of its `m` old occurrences", with the sequences of
given multiplicities grouped): `Π_{(Γ, n)} (-φ_k(Γ))ⁿ / n!` over the occurrence vertices of a set
`A` of constituents with valid vertices (`IsOccurrenceValid`), and `0` on the other sets. -/
def groupOccurrenceFactor (A : Finset (OccurrenceConstituent C γ t.label.ord_le)) : ℂ :=
  if F.IsOccurrenceValid A then F.occurrenceFactor A.toRight else 0

/-- **The occurrence factor is multiplicative over disjoint sets of constituents**: the factor of
the vertices of the union of a family of pairwise disjoint sets is the product of the factors of
the vertices of each set. -/
theorem occurrenceFactor_toRight_sup [DecidableEq (TermGroup C γ t.label.ord_le)]
    {𝔉 : Finset (Finset (OccurrenceConstituent C γ t.label.ord_le))}
    (h : (𝔉 : Set (Finset (OccurrenceConstituent C γ t.label.ord_le))).PairwiseDisjoint id) :
    F.occurrenceFactor (𝔉.sup id).toRight = ∏ A ∈ 𝔉, F.occurrenceFactor A.toRight := by
  have hd : (𝔉 : Set (Finset (OccurrenceConstituent C γ t.label.ord_le))).PairwiseDisjoint
      Finset.toRight := fun A hA B hB hAB ↦
    Finset.disjoint_left.2 fun v hvA hvB ↦ Finset.disjoint_left.1 (h hA hB hAB)
      (Finset.mem_toRight.1 hvA) (Finset.mem_toRight.1 hvB)
  rw [Finset.toRight_sup]
  exact Finset.prod_biUnion hd

variable {F} in
/-- **The validity of the occurrence vertices is local to the groups** ([WL] `prop:regrouping`):
if the merging condition `P` ties an occurrence vertex to every member incompatible with one of
the groups of its cluster (`def:groups-of-step`(v)), the vertices of the union of a merge family
are valid for its members iff those of each member of the family are valid for its own members:
a member with which a cluster is incompatible lies in the group of its vertex
(`Finset.IsMergeFamily.mem_of_apply_singleton`). -/
theorem isOccurrenceValid_sup_iff [DecidableEq (TermGroup C γ t.label.ord_le)]
    {P : Set (OccurrenceConstituent C γ t.label.ord_le) →o
      Set (OccurrenceConstituent C γ t.label.ord_le) →o Prop}
    (hP : ∀ (v : Multiset (TermGroup C γ t.label.ord_le) × ℕ) (W : TermGroup C γ t.label.ord_le),
      (∃ q ∈ v.1, F.Incompatible q W) → P {.inr v} {.inl W})
    {𝔉 : Finset (Finset (OccurrenceConstituent C γ t.label.ord_le))}
    (h𝔉 : Finset.IsMergeFamily P 𝔉) :
    F.IsOccurrenceValid (𝔉.sup id) ↔ ∀ A ∈ 𝔉, F.IsOccurrenceValid A := by
  have hsub {A : Finset (OccurrenceConstituent C γ t.label.ord_le)} (hA : A ∈ 𝔉) :
      A ⊆ 𝔉.sup id :=
    Finset.le_sup (f := id) hA
  constructor
  · intro h A hA v hv
    obtain ⟨hn, hΓ, q, hq, W, hW, hqW⟩ :=
      h v (Finset.toRight_subset_toRight (hsub hA) hv)
    refine ⟨hn, hΓ, q, hq, W, Finset.mem_toLeft.2 ?_, hqW⟩
    exact h𝔉.mem_of_apply_singleton hA (Finset.mem_toRight.1 hv) (Finset.mem_toLeft.1 hW)
      (hP v W ⟨q, hq, hqW⟩)
  · intro h v hv
    obtain ⟨A, hA, hvA⟩ := Finset.mem_sup.1 (Finset.mem_toRight.1 hv)
    obtain ⟨hn, hΓ⟩ := h A hA v (Finset.mem_toRight.2 hvA)
    exact ⟨hn, F.oldClusters_mono (Finset.toLeft_subset_toLeft (hsub hA)) hΓ⟩

variable {F} in
/-- **The occurrence factor of a union of groups is the product of the factors of the groups**:
under the hypothesis of `isOccurrenceValid_sup_iff`, for a merge family. -/
theorem groupOccurrenceFactor_sup [DecidableEq (TermGroup C γ t.label.ord_le)]
    {P : Set (OccurrenceConstituent C γ t.label.ord_le) →o
      Set (OccurrenceConstituent C γ t.label.ord_le) →o Prop}
    (hP : ∀ (v : Multiset (TermGroup C γ t.label.ord_le) × ℕ) (W : TermGroup C γ t.label.ord_le),
      (∃ q ∈ v.1, F.Incompatible q W) → P {.inr v} {.inl W})
    {𝔉 : Finset (Finset (OccurrenceConstituent C γ t.label.ord_le))}
    (h𝔉 : Finset.IsMergeFamily P 𝔉) :
    F.groupOccurrenceFactor (𝔉.sup id) = ∏ A ∈ 𝔉, F.groupOccurrenceFactor A := by
  classical
  simp only [groupOccurrenceFactor]
  rw [Finset.prod_ite_zero, F.occurrenceFactor_toRight_sup fun A hA B hB hAB ↦
    (h𝔉.pairwise hA hB hAB).1]
  exact if_congr (isOccurrenceValid_sup_iff hP h𝔉) rfl rfl

/-- **The regrouping of the members and the occurrence vertices** ([WL] `prop:regrouping`, the
bijection `t ↦ 𝔉` on the old-occurrence part of the terms): let `P` be a monotone merging
condition on the constituents `Q ⊕ (Multiset Q × ℕ)` (members, occurrence vertices) which ties an
occurrence vertex to every member incompatible with one of the groups of its cluster
(`def:groups-of-step`(v)), and let `g` vanish on the sets of groups which are not pairwise `R`.
Then the sum over the pairs `(𝔅, V)` of a set of groups and a set of its occurrence vertices of
`Π_{(Γ, n) ∈ V} (-φ_k(Γ))ⁿ / n! · g(𝔅)` is the sum over the families `𝔉` of compatible groups
(`Finset.IsCompatibleMergeFamily`, with the admissibility `OccurrenceAdmissible R`) of
`Π_{𝒢 ∈ 𝔉} f(𝒢) · g(𝔅(𝔉))`, where `f(𝒢)` is the occurrence factor of the group, valid for its own
members (`groupOccurrenceFactor`), and `𝔅(𝔉)` the members of all the groups.  No convergence is
needed: the two sums are rearrangements of each other. -/
theorem tsum_sigma_occurrenceFactor_mul_eq_tsum_isCompatibleMergeFamily
    [DecidableEq (TermGroup C γ t.label.ord_le)]
    (P : Set (OccurrenceConstituent C γ t.label.ord_le) →o
      Set (OccurrenceConstituent C γ t.label.ord_le) →o Prop)
    (hP : ∀ (v : Multiset (TermGroup C γ t.label.ord_le) × ℕ) (W : TermGroup C γ t.label.ord_le),
      (∃ q ∈ v.1, F.Incompatible q W) → P {.inr v} {.inl W})
    {R : TermGroup C γ t.label.ord_le → TermGroup C γ t.label.ord_le → Prop}
    {g : Finset (TermGroup C γ t.label.ord_le) → ℂ}
    (hg : ∀ 𝔅 : Finset _, ¬(𝔅 : Set _).Pairwise R → g 𝔅 = 0) :
    ∑' p : Σ 𝔅, F.OldVertexSet 𝔅, F.occurrenceFactor p.2.1 * g p.1 =
      ∑' 𝔉 : {𝔉 // Finset.IsCompatibleMergeFamily P (OccurrenceAdmissible R) 𝔉},
        (∏ A ∈ 𝔉.1, F.groupOccurrenceFactor A) * g (𝔉.1.sup id).toLeft := by
  -- the pairs `(𝔅, V)` are the sets of constituents whose vertices are valid and have distinct
  -- clusters
  let Valid (s : Finset (OccurrenceConstituent C γ t.label.ord_le)) : Prop :=
    Finsupp.IsGraph s.toRight ∧ ∀ v ∈ s.toRight, v.1 ∈ F.oldClusters s.toLeft
  let E : (Σ 𝔅, F.OldVertexSet 𝔅) ≃ {s // Valid s} :=
    { toFun p := ⟨p.1.disjSum p.2.1, by simpa [Valid] using p.2.2⟩
      invFun s := ⟨s.1.toLeft, s.1.toRight, s.2⟩
      left_inv p := Sigma.subtype_ext (Finset.toLeft_disjSum ..) (Finset.toRight_disjSum ..)
      right_inv s := Subtype.ext s.1.toLeft_disjSum_toRight }
  let f (s : Finset (OccurrenceConstituent C γ t.label.ord_le)) : ℂ :=
    F.occurrenceFactor s.toRight * g s.toLeft
  have h1 : ∑' p : Σ 𝔅, F.OldVertexSet 𝔅, F.occurrenceFactor p.2.1 * g p.1 =
      ∑' s, {s | Valid s}.indicator f s := by
    rw [← tsum_subtype]
    exact (tsum_congr fun p ↦ by simp [E, f]).trans (E.tsum_eq fun s ↦ f s.1)
  -- the summand vanishes off the pairwise admissible sets
  have hsupp : Function.support ({s | Valid s}.indicator f) ⊆
      {s | (s : Set (OccurrenceConstituent C γ t.label.ord_le)).Pairwise
        (OccurrenceAdmissible R)} := by
    intro s hs
    have hv : Valid s := by
      by_contra hv
      exact hs (Set.indicator_of_notMem hv f)
    refine pairwise_occurrenceAdmissible_iff.2 ⟨?_, hv.1.2⟩
    by_contra hR
    exact hs (by simp [Set.indicator, f, hg _ hR])
  rw [h1, ← tsum_subtype_eq_of_support_subset hsupp]
  -- the rearrangement by the merge classes, and the factor of the union of the groups
  refine (Finset.tsum_pairwise_eq_tsum_isCompatibleMergeFamily P _
    fun s ↦ {s | Valid s}.indicator f s.1).trans (tsum_congr fun 𝔉 ↦ ?_)
  rw [Finset.coe_compatibleMergeClassesEquiv_symm_apply,
    ← groupOccurrenceFactor_sup hP 𝔉.2.isMergeFamily]
  obtain ⟨-, hdist⟩ :=
    pairwise_occurrenceAdmissible_iff.1 (Finset.isCompatibleMergeFamily_iff.1 𝔉.2).2
  simp only [Set.indicator, groupOccurrenceFactor, Set.mem_ofPred_eq, Valid, f]
  by_cases hv : F.IsOccurrenceValid (𝔉.1.sup id)
  · rw [ite_eq_left ⟨⟨fun v hv' ↦ (hv v hv').1, hdist⟩, fun v hv' ↦ (hv v hv').2⟩,
      ite_eq_left hv]
  · rw [ite_eq_right fun h ↦ hv fun v hv' ↦ ⟨h.1.1 v hv', h.2 v hv'⟩, ite_eq_right hv, zero_mul]

/-- **[WL] `eq:old-occurrences` inserted and regrouped** (`eq:pre-grouping`, `prop:regrouping`, on
the members and the occurrence vertices): if `Σ_{Γ old} |φ_k(Γ)| < ∞` for every family and the sum
over the pairs `(𝔅, V)` of `|Π_{(Γ, n) ∈ V} (-φ_k(Γ))ⁿ / n! · g(𝔅)|` converges, then
`Σ_𝔅 Q_k(𝔅) g(𝔅)` is the sum over the families `𝔉` of compatible groups of
`Π_{𝒢 ∈ 𝔉} f(𝒢) · g(𝔅(𝔉))` (`tsum_sigma_occurrenceFactor_mul_eq_tsum_isCompatibleMergeFamily`). -/
theorem tsum_interaction_mul_eq_tsum_isCompatibleMergeFamily
    [DecidableEq (TermGroup C γ t.label.ord_le)]
    (P : Set (OccurrenceConstituent C γ t.label.ord_le) →o
      Set (OccurrenceConstituent C γ t.label.ord_le) →o Prop)
    (hP : ∀ (v : Multiset (TermGroup C γ t.label.ord_le) × ℕ) (W : TermGroup C γ t.label.ord_le),
      (∃ q ∈ v.1, F.Incompatible q W) → P {.inr v} {.inl W})
    {R : TermGroup C γ t.label.ord_le → TermGroup C γ t.label.ord_le → Prop}
    {g : Finset (TermGroup C γ t.label.ord_le) → ℂ}
    (hg : ∀ 𝔅 : Finset _, ¬(𝔅 : Set _).Pairwise R → g 𝔅 = 0)
    (hφ : ∀ 𝔅, Summable fun Γ : F.oldClusters 𝔅 ↦ ‖F.clusterNumber Γ‖)
    (hs : Summable fun p : Σ 𝔅, F.OldVertexSet 𝔅 ↦ ‖F.occurrenceFactor p.2.1 * g p.1‖) :
    ∑' 𝔅, F.interaction 𝔅 * g 𝔅 =
      ∑' 𝔉 : {𝔉 // Finset.IsCompatibleMergeFamily P (OccurrenceAdmissible R) 𝔉},
        (∏ A ∈ 𝔉.1, F.groupOccurrenceFactor A) * g (𝔉.1.sup id).toLeft :=
  (F.hasSum_interaction_mul' hφ hs).tsum_eq.trans
    (F.tsum_sigma_occurrenceFactor_mul_eq_tsum_isCompatibleMergeFamily P hP hg)

/-! ### The class -/

namespace IsDressed

variable [Fintype κ] {π : ∀ c, UnitaryRep G (d c)} {Λ : ℝ} {F} {c : DressedLoopConstants Λ}
  {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- **[WL] `eq:old-occurrences` inserted into an expansion, in the class**: on every term of the
class, `Σ_𝔅 Q_k(𝔅) g(𝔅)` with `g(𝔅) = Σ_τ h(𝔅, τ)` is the sum over the terms `(𝔅, V, τ)` when it
converges absolutely (`DressedLoopForm.hasSum_sigma_occurrenceFactor_mul`). -/
theorem hasSum_sigma_occurrenceFactor_mul (hF : F.IsDressed π c b a hG)
    {τ : Finset (TermGroup C γ t.label.ord_le) → Type*} {h : ∀ 𝔅, τ 𝔅 → ℂ}
    {g : Finset (TermGroup C γ t.label.ord_le) → ℂ} (hh : ∀ 𝔅, HasSum (h 𝔅) (g 𝔅))
    (hs : Summable fun p : Σ 𝔅, F.OldVertexSet 𝔅 × τ 𝔅 ↦
      ‖F.occurrenceFactor p.2.1.1 * h p.1 p.2.2‖) :
    HasSum (fun p : Σ 𝔅, F.OldVertexSet 𝔅 × τ 𝔅 ↦ F.occurrenceFactor p.2.1.1 * h p.1 p.2.2)
      (∑' 𝔅, F.interaction 𝔅 * g 𝔅) :=
  F.hasSum_sigma_occurrenceFactor_mul hF.summable_norm_clusterNumber_oldClusters hh hs

/-- **[WL] `eq:old-occurrences` inserted and regrouped, in the class**: on every term of the
class, `Σ_𝔅 Q_k(𝔅) g(𝔅)` is the sum over the families of compatible groups of the members and the
occurrence vertices when the sum over the pairs `(𝔅, V)` converges absolutely
(`DressedLoopForm.tsum_interaction_mul_eq_tsum_isCompatibleMergeFamily`). -/
theorem tsum_interaction_mul_eq_tsum_isCompatibleMergeFamily (hF : F.IsDressed π c b a hG)
    [DecidableEq (TermGroup C γ t.label.ord_le)]
    (P : Set (OccurrenceConstituent C γ t.label.ord_le) →o
      Set (OccurrenceConstituent C γ t.label.ord_le) →o Prop)
    (hP : ∀ (v : Multiset (TermGroup C γ t.label.ord_le) × ℕ) (W : TermGroup C γ t.label.ord_le),
      (∃ q ∈ v.1, F.Incompatible q W) → P {.inr v} {.inl W})
    {R : TermGroup C γ t.label.ord_le → TermGroup C γ t.label.ord_le → Prop}
    {g : Finset (TermGroup C γ t.label.ord_le) → ℂ}
    (hg : ∀ 𝔅 : Finset _, ¬(𝔅 : Set _).Pairwise R → g 𝔅 = 0)
    (hs : Summable fun p : Σ 𝔅, F.OldVertexSet 𝔅 ↦ ‖F.occurrenceFactor p.2.1 * g p.1‖) :
    ∑' 𝔅, F.interaction 𝔅 * g 𝔅 =
      ∑' 𝔉 : {𝔉 // Finset.IsCompatibleMergeFamily P (OccurrenceAdmissible R) 𝔉},
        (∏ A ∈ 𝔉.1, F.groupOccurrenceFactor A) * g (𝔉.1.sup id).toLeft :=
  F.tsum_interaction_mul_eq_tsum_isCompatibleMergeFamily P hP hg
    hF.summable_norm_clusterNumber_oldClusters hs

end IsDressed

/-! ### The dressed loop expanded into its old occurrences -/

variable [Fintype κ]

variable (π : ∀ c, UnitaryRep G (d c)) in
/-- **The word of a set of groups** ([WL] (c)): the word `w_k(𝔅)` of a family
(`DressedLoopForm.word`), and `0` on the sets of groups which are not families, so that
`Q_k(𝔅) w_k(𝔅)` is the term of `𝔅` in `eq:dressed-loop` (`familyTerm_eq_interaction_mul`). -/
def familyWord (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (𝔅 : Finset (TermGroup C γ t.label.ord_le)) : ℂ :=
  open scoped Classical in
  if h : F.IsFamily 𝔅 then F.word π a hG x h else 0

variable (π : ∀ c, UnitaryRep G (d c))

theorem familyTerm_eq_interaction_mul (a : ℂ) (hG : G.LieInput) (x : t.Field)
    (𝔅 : Finset (TermGroup C γ t.label.ord_le)) :
    F.familyTerm π a hG x 𝔅 = F.interaction 𝔅 * F.familyWord π a hG x 𝔅 := by
  unfold familyTerm familyWord
  split_ifs <;> simp

/-- **The dressed loop expanded into its old occurrences** ([WL] `eq:dressed-loop`,
`eq:old-occurrences`): if `Σ_{Γ old} |φ_k(Γ)| < ∞` for every family and the sum over the pairs
`(𝔅, V)` of `|Π_{(Γ, n) ∈ V} (-φ_k(Γ))ⁿ / n! · w_k(𝔅)|` converges, the value of the form is
`κ₀ e^{𝓔_k} Σ_{(𝔅, V)} Π_{(Γ, n) ∈ V} (-φ_k(Γ))ⁿ / n! · w_k(𝔅)`, the empty family carrying the
leading words. -/
theorem value_eq_tsum_occurrenceFactor_mul (a : ℂ) (hG : G.LieInput) (κ₀ : ℂ) (x : t.Field)
    (hφ : ∀ 𝔅, Summable fun Γ : F.oldClusters 𝔅 ↦ ‖F.clusterNumber Γ‖)
    (hs : Summable fun p : Σ 𝔅, F.OldVertexSet 𝔅 ↦
      ‖F.occurrenceFactor p.2.1 * F.familyWord π a hG x p.1‖) :
    F.value π a hG κ₀ x = κ₀ * Complex.exp F.exponent *
      ∑' p : Σ 𝔅, F.OldVertexSet 𝔅, F.occurrenceFactor p.2.1 * F.familyWord π a hG x p.1 := by
  have h := F.hasSum_interaction_mul' hφ hs
  have hterm : F.familyTerm π a hG x = fun 𝔅 ↦ F.interaction 𝔅 * F.familyWord π a hG x 𝔅 :=
    funext (F.familyTerm_eq_interaction_mul π a hG x)
  rw [F.value_eq_tsum a hG κ₀ x (hterm ▸ h.summable), hterm, h.tsum_eq]

end DressedLoopForm

end CoreLean.WilsonLoop
