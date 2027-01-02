module

public import CoreLean.WilsonLoop.Proof.LinkExpansion
public import CoreLean.WilsonLoop.Proof.PreGroupingRegrouping

/-!
# The numerical factors of a term of the step — [WL] `def:groups-of-step`, `prop:regrouping`

Inserting the link, vacuum and old-occurrence expansions into `eq:pre-grouping`, [WL]
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:groups-of-step`) writes
`⟨F⟩` as a sum over the terms `t`, each a product of numerical factors and of a word of tensors.
The numerical factors are: the factor `u_λ` of every link `λ = (T, 𝒞)` (`eq:link-factor`) with the
weight `1 / #T` of the choice of its carrier, the factor `v_𝒞` of every vacuum occurrence
(`eq:vacuum-occurrences`), which depends on the number `s(𝒞)` of the marked polymers with which it
is incompatible, with the weight `1 / s(𝒞)` of the choice of its carrier, and the factor
`((-1)^m / m!) Π_j φ_k(Γ_j)` of the old occurrences (`eq:old-occurrences`), which with the sequences
of given multiplicities grouped is `Π_{(Γ, n)} (-φ_k(Γ))ⁿ / n!` over the occurrence vertices.  The
definition of the insertions `Y_𝒢` in `def:groups-of-step` distributes them over the groups of the
step `k + 1`, and the proof of `prop:regrouping` uses that the factor of a term is the product of
those of its groups.

This file defines the numerical factor of a set of constituents (`TermConstituent.termFactor`) and
proves that it is multiplicative over the groups (`TermConstituent.termFactor_sup`): the only
factor of a constituent which depends on the other constituents is the number `s(𝒞)` of a vacuum
occurrence, and the tie (ii) keeps the marked polymers incompatible with a vacuum occurrence in the
group of its carrier (`TermConstituent.vacuumCount_sup`).  With it the rearrangement of the proof
of `prop:regrouping` is the sum over the sets of pairwise compatible groups of the products of the
factors of the groups (`PreGroupingTerm.hasSum_regrouping_termFactor_mul`).

## Main definitions

* `TermConstituent.vacuumCount s 𝒞`: the number `s(𝒞)` of the marked polymers of `s` with which a
  vacuum occurrence is incompatible.
* `TermConstituent.constituentFactor u v φ s a`, `TermConstituent.termFactor u v φ s`: the
  numerical factor of a constituent in a set of constituents, and the factor of the set.
* `TermConstituent.numericalFactor` specializes `termFactor` to the vacuum activities and old form.

## Main statements

* `TermConstituent.vacuumCount_le` bounds the count by nine times the cluster size.
* `TermConstituent.vacuumCount_sup`: in a merge family, `s(𝒞)` is the same in the union as in the
  group of the carrier.
* `TermConstituent.termFactor_sup`, `TermConstituent.termFactor_sup_of_isGroupFamily`: **the
  factor is multiplicative over the groups**.
* `TermConstituent.termFactor_eq_mul`, `DressedLoopForm.termFactor_clusterNumber`: the factor of
  the old occurrences, which is `DressedLoopForm.occurrenceFactor` for `φ = φ_k`, times the factors
  of the marked polymers.
* `PreGroupingTerm.IsValid.termFactor_toConstituents`: the factor of a valid term is [WL]'s, the
  product over its occurrence vertices, links and vacuum occurrences.
* `PreGroupingTerm.hasSum_regrouping_termFactor_mul`,
  `PreGroupingTerm.hasSum_regrouping_termFactor_mul_of_summable_norm`: the rearrangement of the
  proof of `prop:regrouping` with the numerical factors of the terms distributed over the groups.

## Implementation notes

* **The factors are parameters.**  `u_λ` and `v_𝒞` are formed from the weights of the clusters of
  vacuum polymers at the configuration and at the reference data, which come from the vacuum
  activities of the step (`prop:marked-polymers`), and `φ_k` from the reference gas of the step
  `k` (`DressedLoopForm.clusterNumber`); here they are functions `u`, `v`, `φ`, so that the
  multiplicativity holds for any of them.  [WL]'s are `linkFactor` and `vacuumOccurrenceFactor`
  (`Proof/LinkExpansion.lean`) of the weights `Cubes.clusterWeight` of the clusters of vacuum
  polymers, which vanish off the clusters.
* **The tensors** `e^{-Ψ_∘(M)} H̃(M)` of the marked polymers and the insertions of the members are
  not numerical factors: they make the word of the term, the factor `h` of the rearrangement.

## References

* [WL] `eq:link-factor`, `eq:link-expansion`, `eq:vacuum-occurrences`, `eq:old-occurrences`,
  `def:groups-of-step` (the insertion `Y_𝒢`), `prop:regrouping` and its proof.
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

/-! ### The factor of a term -/

section Step

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace TermConstituent

open scoped Classical in
/-- **The number `s(𝒞)` of a vacuum occurrence** ([WL] `eq:vacuum-occurrences`) in a set of
constituents: the number of its marked polymers with which the cluster `𝒞` is incompatible. -/
def vacuumCount (s : Finset (TermConstituent γ hk hk'))
    (𝒞 : Multiset (Finset (C.pi (k + 1) hk').Idx)) : ℕ :=
  #{M ∈ s.toRight | Cubes.ClusterNotSim 𝒞 M.polymer}

omit [DecidableEq κ] in
open scoped Classical in
/-- The vacuum count is the cardinality of the incompatible marked constituents. -/
theorem vacuumCount_eq_card_filter (s : Finset (TermConstituent γ hk hk'))
    (𝒞 : Multiset (Finset (C.pi (k + 1) hk').Idx)) :
    vacuumCount s 𝒞 = #{M ∈ s.toRight | Cubes.ClusterNotSim 𝒞 M.polymer} :=
  rfl

omit [DecidableEq κ] in
open _root_.CoreLean.PolymerGrid in
/-- Distinct admissible marked polymers have distinct witnesses in the closed wall
neighbourhood of the cluster support ([WL] `lem:group-weight`). -/
theorem vacuumCount_le
    {R : TermGroup C γ hk → TermGroup C γ hk → Prop}
    {s : Finset (TermConstituent γ hk hk')}
    (hs : (s : Set (TermConstituent γ hk hk')).Pairwise (Admissible R))
    (Γ : Multiset (Finset (C.pi (k + 1) hk').Idx)) :
    vacuumCount s Γ ≤ 9 * (Γ.map card).sum := by
  classical
  rw [vacuumCount_eq_card_filter]
  have hcard : #Γ.sup ≤ (Γ.map card).sum := by
    induction Γ using Multiset.induction_on with
    | empty => simp
    | cons Z Γ ih =>
      rw [Multiset.sup_cons, Multiset.map_cons, Multiset.sum_cons]
      exact (card_union_le _ _).trans (Nat.add_le_add_left ih _)
  refine le_trans ?_ ((card_nbhd Γ.sup).trans (Nat.mul_le_mul_left 9 hcard))
  let U := s.toRight.filter fun M ↦ Cubes.ClusterNotSim Γ M.polymer
  have witness (M : U) : ∃ c ∈ M.1.polymer, c ∈ nbhd Γ.sup := by
    obtain ⟨Z, hZ, hi⟩ := (mem_filter.1 M.2).2
    exact exists_mem_nbhd (notSim_comm.1 (hi.mono (Multiset.le_sup hZ) Subset.rfl))
  choose c hc hc' using witness
  refine card_le_card_of_injective (f := fun M : U ↦ ⟨c M, hc' M⟩) ?_
  intro M M' e
  have he : c M = c M' := congrArg Subtype.val e
  exact Subtype.ext (eq_of_not_disjoint_polymer hs
    (mem_toRight.1 (mem_filter.1 M.2).1) (mem_toRight.1 (mem_filter.1 M'.2).1)
    (not_disjoint_iff.2 ⟨_, hc M, he.symm ▸ hc M'⟩))

variable {K : Type*} [Field K]
  (u : Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx) → K)
  (v : ℕ → Multiset (Finset (C.pi (k + 1) hk').Idx) → K) (φ : Multiset (TermGroup C γ hk) → K)

/-- **The numerical factor of a constituent in a term** ([WL] `def:groups-of-step`, the insertion
`Y_𝒢`), for the factors `u` of the links, `v` of the vacuum occurrences (as functions of the number
`s(𝒞)`) and the numbers `φ` of the old clusters: a member has none; an occurrence vertex `(Γ, n)`
has `(-φ(Γ))ⁿ / n!` (`eq:old-occurrences` with the sequences of given multiplicities grouped); a
marked polymer has the factors `u_λ / #T` of the links `λ = (T, 𝒞)` which it carries, and
`v_𝒞(s(𝒞)) / s(𝒞)` of the vacuum occurrences which it carries, `1 / #T` and `1 / s(𝒞)` being the
weights of the choices of the carriers. -/
def constituentFactor (s : Finset (TermConstituent γ hk hk')) : TermConstituent γ hk hk' → K
  | .inl (.inl _) => 1
  | .inl (.inr o) => (-φ o.1) ^ o.2 / o.2.factorial
  | .inr M => (∏ l ∈ M.links, u l / #l.1) *
      ∏ 𝒞 ∈ M.vacuum, v (vacuumCount s 𝒞) 𝒞 / vacuumCount s 𝒞

/-- **The numerical factor of a set of constituents** ([WL] `sec:groups-of-step`): the product of
the factors of its constituents (`constituentFactor`). -/
def termFactor (s : Finset (TermConstituent γ hk hk')) : K :=
  ∏ a ∈ s, constituentFactor u v φ s a

/-- Numerical factor of a set of constituents for the vacuum activities `H` at the
configuration and `R` at the reference data ([WL] `eq:pre-grouping`, `def:groups-of-step`).
This is for terms without exterior tensors (`sec:new-region`). There are no separate factors of the
collar occurrences: for reference data of the term without large-field regions they are among the
links (`Cubes.extendActivity`). -/
def numericalFactor {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ}
    (F : DressedLoopForm t γ (d := d)) {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
    (H R : P → ℂ) (s : Finset (TermConstituent γ t.label.ord_le hk')) : ℂ :=
  termFactor (linkFactor (Cubes.clusterWeight P H) (Cubes.clusterWeight P R))
    (vacuumOccurrenceFactor (Cubes.clusterWeight P R)) F.clusterNumber s

omit [DecidableEq κ] in
/-- The term without constituents has the factor `1`. -/
@[simp]
theorem termFactor_empty : termFactor u v φ (∅ : Finset (TermConstituent γ hk hk')) = 1 :=
  prod_empty

omit [DecidableEq κ] in
/-- **The factor of a term splits into the old occurrences and the marked polymers**: for
`φ = φ_k` the first factor is `DressedLoopForm.occurrenceFactor` of the occurrence vertices
(`DressedLoopForm.termFactor_clusterNumber`). -/
theorem termFactor_eq_mul (s : Finset (TermConstituent γ hk hk')) :
    termFactor u v φ s = (∏ o ∈ s.toLeft.toRight, (-φ o.1) ^ o.2 / o.2.factorial) *
      ∏ M ∈ s.toRight, constituentFactor u v φ s (.inr M) := by
  rw [termFactor, prod_sum_eq_prod_toLeft_mul_prod_toRight,
    prod_sum_eq_prod_toLeft_mul_prod_toRight]
  simp [constituentFactor]

variable {Inc : TermGroup C γ hk → TermGroup C γ hk → Prop} [DecidableEq (TermConstituent γ hk hk')]
  {𝔉 : Finset (Finset (TermConstituent γ hk hk'))}

/-- **`s(𝒞)` is local to the groups** ([WL] the proof of `prop:regrouping`: "the number `s(𝒞)` of
a vacuum occurrence, and with it the marked polymer which carries it, is the same in `t` as in its
group"): in a merge family of the constituents, a vacuum occurrence carried by a marked polymer of
a group is incompatible with as many marked polymers of the union as of the group, the tie (ii)
keeping these in the group. -/
theorem vacuumCount_sup (h𝔉 : Finset.IsMergeFamily (mergeData (hk' := hk') Inc).merging 𝔉)
    {A : Finset (TermConstituent γ hk hk')} (hA : A ∈ 𝔉)
    {M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)} (hM : .inr M ∈ A)
    {𝒞 : Multiset (Finset (C.pi (k + 1) hk').Idx)} (h𝒞 : 𝒞 ∈ M.vacuum) :
    vacuumCount (𝔉.sup id) 𝒞 = vacuumCount A 𝒞 := by
  have hsub : A ⊆ 𝔉.sup id := le_sup (f := id) hA
  unfold vacuumCount
  congr 1
  ext M'
  simp only [mem_filter, mem_toRight]
  refine ⟨fun ⟨hM', hZ⟩ ↦ ⟨?_, hZ⟩, fun ⟨hM', hZ⟩ ↦ ⟨hsub hM', hZ⟩⟩
  obtain ⟨Z, hZ, hZM'⟩ := hZ
  exact mem_of_tie h𝔉 hA hM hM' (.inr (.inl (.inl (.inr ⟨𝒞, h𝒞, Z, hZ, hZM'⟩))))

/-- **The factor of a constituent is local to the groups**: in a merge family, the factor of a
constituent of a group in the union is its factor in the group (`vacuumCount_sup`). -/
theorem constituentFactor_sup (h𝔉 : Finset.IsMergeFamily (mergeData (hk' := hk') Inc).merging 𝔉)
    {A : Finset (TermConstituent γ hk hk')} (hA : A ∈ 𝔉) {a : TermConstituent γ hk hk'}
    (ha : a ∈ A) : constituentFactor u v φ (𝔉.sup id) a = constituentFactor u v φ A a := by
  rcases a with ((W | o) | M)
  · rfl
  · rfl
  · simp only [constituentFactor]
    congr 1
    exact prod_congr rfl fun 𝒞 h𝒞 ↦ by rw [vacuumCount_sup h𝔉 hA ha h𝒞]

/-- **The factor of a term is multiplicative over its groups** ([WL] `def:groups-of-step`, the
numerical factors of the insertions `Y_𝒢`, and the proof of `prop:regrouping`): the factor of the
union of a merge family of constituents is the product of the factors of its members. -/
theorem termFactor_sup (h𝔉 : Finset.IsMergeFamily (mergeData (hk' := hk') Inc).merging 𝔉) :
    termFactor u v φ (𝔉.sup id) = ∏ A ∈ 𝔉, termFactor u v φ A := by
  have hd : (𝔉 : Set (Finset (TermConstituent γ hk hk'))).PairwiseDisjoint id :=
    fun A hA B hB hAB ↦ (h𝔉.pairwise hA hB hAB).1
  rw [termFactor]
  conv_lhs => rw [sup_eq_biUnion]
  rw [prod_biUnion hd, ← sup_eq_biUnion]
  exact prod_congr rfl fun A hA ↦ prod_congr rfl fun a ha ↦ constituentFactor_sup u v φ h𝔉 hA ha

/-- **The factor of a term is multiplicative over a set of pairwise compatible groups**
(`termFactor_sup`), for a validity which gives valid carriers, as `IsTerm` does: the hypothesis
`hf` of `PreGroupingTerm.hasSum_regrouping_mul`. -/
theorem termFactor_sup_of_isGroupFamily {R : TermGroup C γ hk → TermGroup C γ hk → Prop}
    {V : Finset (TermConstituent γ hk hk') → Prop}
    (hV : ∀ A, V A → CarriersValid Inc (A : Set (TermConstituent γ hk hk')))
    (h𝔉 : IsGroupFamily Inc R V 𝔉) :
    termFactor u v φ (𝔉.sup id) = ∏ A ∈ 𝔉, termFactor u v φ A :=
  termFactor_sup u v φ ((isCompatibleMergeFamily_and_iff_isGroupFamily hV).2 h𝔉).1.isMergeFamily

end TermConstituent

namespace DressedLoopForm

variable {N : ℕ} {G : GaugeGroup N} {t : CoreTerm C G k} {d : κ → ℕ} {γ : κ → List (Bond C.size)}
  (F : DressedLoopForm t γ (d := d)) {hk' : k + 1 ≤ C.k}
  (u : Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx) → ℂ)
  (v : ℕ → Multiset (Finset (C.pi (k + 1) hk').Idx) → ℂ)

/-- **The factor of the old occurrences of a term is the occurrence factor of the form**: with the
numbers `φ_k` of the reference gas (`DressedLoopForm.clusterNumber`), the factor of a term is the
occurrence factor `Π_{(Γ, n)} (-φ_k(Γ))ⁿ / n!` of its occurrence vertices
(`DressedLoopForm.occurrenceFactor`, [WL] `eq:old-occurrences`) times the factors of its marked
polymers. -/
theorem termFactor_clusterNumber (s : Finset (TermConstituent γ t.label.ord_le hk')) :
    TermConstituent.termFactor u v F.clusterNumber s = F.occurrenceFactor s.toLeft.toRight *
      ∏ M ∈ s.toRight, TermConstituent.constituentFactor u v F.clusterNumber s (.inr M) :=
  TermConstituent.termFactor_eq_mul u v F.clusterNumber s

end DressedLoopForm

/-! ### The rearrangement with the factors distributed over the groups -/

namespace PreGroupingTerm

variable {Inc R : TermGroup C γ hk → TermGroup C γ hk → Prop}
  {IsOld : Multiset (TermGroup C γ hk) → Prop}
  {IsVac : Multiset (Finset (C.pi (k + 1) hk').Idx) → Prop}
  [DecidableEq (TermConstituent γ hk hk')] {K : Type*}
  (u : Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx) → K)
  (v : ℕ → Multiset (Finset (C.pi (k + 1) hk').Idx) → K) (φ : Multiset (TermGroup C γ hk) → K)

variable {t : PreGroupingTerm γ hk hk'}

omit [DecidableEq (TermConstituent γ hk hk')] in
/-- **The links of the marked polymers of a valid term are its links**: a product over the links
carried by its marked polymers is the product over its links. -/
theorem IsValid.prod_prod_marked_links {M' : Type*} [CommMonoid M']
    (ht : t.IsValid Inc R IsOld IsVac)
    (f : Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx) → M') :
    ∏ M ∈ t.polymers, ∏ l ∈ (t.marked M).links, f l = ∏ l ∈ t.links, f l.2 := by
  rw [← prod_fiberwise_of_maps_to (g := Prod.fst) fun l hl ↦
    ht.subset_polymers_of_mem_links l hl (ht.carrier_mem_links l hl)]
  refine prod_congr rfl fun M _ ↦ prod_image ?_
  intro l hl l' hl' e
  exact ht.injOn_links (mem_filter.1 hl).1 (mem_filter.1 hl').1 e

omit [DecidableEq (TermConstituent γ hk hk')] in
/-- **The vacuum occurrences of the marked polymers of a valid term are its vacuum occurrences.** -/
theorem IsValid.prod_prod_marked_vacuum {M' : Type*} [CommMonoid M']
    (ht : t.IsValid Inc R IsOld IsVac) (f : Multiset (Finset (C.pi (k + 1) hk').Idx) → M') :
    ∏ M ∈ t.polymers, ∏ 𝒞 ∈ (t.marked M).vacuum, f 𝒞 = ∏ o ∈ t.vacuum, f o.2 := by
  rw [← prod_fiberwise_of_maps_to (g := Prod.fst) fun o ho ↦ (ht.carrier_mem_vacuum o ho).1]
  refine prod_congr rfl fun M _ ↦ prod_image ?_
  intro o ho o' ho' e
  exact ht.injOn_vacuum (mem_filter.1 ho).1 (mem_filter.1 ho').1 e

omit [DecidableEq (TermConstituent γ hk hk')] in
/-- **The factor of a valid term is [WL]'s** (`eq:link-expansion`, `eq:vacuum-occurrences`,
`eq:old-occurrences` inserted into `eq:pre-grouping`): the product over its occurrence vertices of
`(-φ(Γ))ⁿ / n!`, over its links `(M, T, 𝒞)` of `u_{(T, 𝒞)} / #T`, and over its vacuum occurrences
`(M, 𝒞)` of `v_𝒞(s(𝒞)) / s(𝒞)`, `s(𝒞)` the number of its marked polymers with which `𝒞` is
incompatible. -/
theorem IsValid.termFactor_toConstituents [Field K] (ht : t.IsValid Inc R IsOld IsVac) :
    TermConstituent.termFactor u v φ t.toConstituents =
      (∏ o ∈ t.occurrences, (-φ o.1) ^ o.2 / o.2.factorial) *
        ((∏ l ∈ t.links, u l.2 / #l.2.1) *
          ∏ o ∈ t.vacuum, v (TermConstituent.vacuumCount t.toConstituents o.2) o.2 /
            TermConstituent.vacuumCount t.toConstituents o.2) := by
  rw [TermConstituent.termFactor_eq_mul, ← ht.prod_prod_marked_links fun l ↦ u l / #l.1,
    ← ht.prod_prod_marked_vacuum fun 𝒞 ↦ v (TermConstituent.vacuumCount t.toConstituents 𝒞) 𝒞 /
      TermConstituent.vacuumCount t.toConstituents 𝒞, ← prod_mul_distrib]
  simp [toConstituents, TermConstituent.constituentFactor]

/-- **The rearrangement of the proof of [WL] `prop:regrouping` with the numerical factors of the
terms distributed over the groups**: if the products of the numerical factors of the valid terms
(`TermConstituent.termFactor`: `u_λ / #T`, `v_𝒞 / s(𝒞)`, `(-φ_k(Γ))ⁿ / n!`) and of a contribution
`h` (the word of the tensors) are summable, the sum over the finite sets `𝔉` of pairwise compatible
groups of the step `k + 1` of `∏_{𝒢 ∈ 𝔉} f(𝒢) · h(⋃ 𝔉)` converges to the sum over the terms. -/
theorem hasSum_regrouping_termFactor_mul [Field K] [TopologicalSpace K]
    (h : Finset (TermConstituent γ hk hk') → K)
    (hsum : Summable fun t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ↦
      TermConstituent.termFactor u v φ t.1.toConstituents * h t.1.toConstituents) :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} ↦
          (∏ A ∈ 𝔉.1, TermConstituent.termFactor u v φ A) * h (𝔉.1.sup id))
      (∑' t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac},
        TermConstituent.termFactor u v φ t.1.toConstituents * h t.1.toConstituents) :=
  hasSum_regrouping_mul _ h
    (fun _ h𝔉 ↦ TermConstituent.termFactor_sup_of_isGroupFamily u v φ
      (fun _ hA ↦ hA.carriersValid) h𝔉) hsum

/-- **The rearrangement of [WL] `prop:regrouping` with the numerical factors distributed over the
groups, under its hypothesis of absolute convergence** (`hasSum_regrouping_termFactor_mul`). -/
theorem hasSum_regrouping_termFactor_mul_of_summable_norm [NormedField K] [CompleteSpace K]
    (h : Finset (TermConstituent γ hk hk') → K)
    (hsum : Summable fun t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ↦
      ‖TermConstituent.termFactor u v φ t.1.toConstituents * h t.1.toConstituents‖) :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} ↦
          (∏ A ∈ 𝔉.1, TermConstituent.termFactor u v φ A) * h (𝔉.1.sup id))
      (∑' t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac},
        TermConstituent.termFactor u v φ t.1.toConstituents * h t.1.toConstituents) :=
  hasSum_regrouping_termFactor_mul u v φ h hsum.of_norm

end PreGroupingTerm

end Step

end CoreLean.WilsonLoop
