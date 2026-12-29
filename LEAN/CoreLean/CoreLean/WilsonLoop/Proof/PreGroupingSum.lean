module

public import CoreLean.WilsonLoop.Proof.CarrierChoices
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.FinsetProd

/-!
# The sum over the terms is the sum of `eq:pre-grouping` — [WL] `sec:groups-of-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:groups-of-step`) writes
`⟨F⟩` (`eq:pre-grouping`) as a sum over the *bases* `(𝔅, 𝔜, 𝔐)` (a family of the step `k`, a set
of components of `lem:word-expansion` and a set of marked polymers of `prop:marked-polymers`) of
`Q_k(𝔅) Q_{k+1}(𝔐) w(𝔅, 𝔜, 𝔐)`, and inserts into it the expansions of the old occurrences
(`eq:old-occurrences`), of the links (`eq:link-expansion`) and of the vacuum occurrences
(`eq:vacuum-occurrences`), with the choices of the carriers, to obtain the sum over the terms
`t = (𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))`.  This file proves the converse direction, in which the rearrangement
is justified: a valid term is a base, its data (the occurrence vertices, the links and the
vacuum occurrences, each valid for the base) and a choice of the carriers
(`PreGroupingTerm.isValid_iff`, `PreGroupingTerm.dataEquiv`); so, if the sum over the terms of the
numerical factors times a contribution of the base converges absolutely, it is the sum over the
bases of the contribution times the sums of the three expansions
(`PreGroupingTerm.hasSum_base_of_summable_norm`).  With the expansions of `eq:old-occurrences`,
`eq:link-expansion` and `eq:vacuum-occurrences` these sums are `Q_k(𝔅)`,
`Π_M e^{-Ψ(M)} Q_{k+1}(𝔐) / (Π_M e^{-Ψ_∘(M)} Q_∘(𝔐))` and `Q_∘(𝔐)`, so that with the contribution
`Π_M e^{-Ψ_∘(M)} w(b)` of a base the sum over the bases is that of `eq:pre-grouping`,
`Σ_b Q_k(𝔅) Π_M e^{-Ψ(M)} Q_{k+1}(𝔐) w(b)`
(`DressedLoopForm.IsDressed.hasSum_preGrouping_of_summable_norm`).  The word `w(𝔅, 𝔜, 𝔐)` itself
and the identification of this sum with `⟨F⟩` are not here.

## Main definitions

* `PreGroupingTerm.base t`: the base `(𝔅, 𝔜, 𝔐)` of a term, the term without its occurrence
  vertices, links and vacuum occurrences.
* `PreGroupingTerm.IsOldData`, `PreGroupingTerm.IsLinkData`, `PreGroupingTerm.IsVacuumData`: the
  occurrence vertices, the links and the vacuum occurrences which are valid for a base.
* `PreGroupingTerm.Base`, `PreGroupingTerm.Data`, `PreGroupingTerm.IsData`,
  `PreGroupingTerm.carrierChoices`: the valid bases, their data, and the choices of the carriers.
* `PreGroupingTerm.dataEquiv`: the valid terms are the valid bases with their data and carriers.

## Main statements

* `PreGroupingTerm.isValid_iff`: a term is valid iff its base is, its data are valid for its base,
  and its carriers are a choice.
* `PreGroupingTerm.hasSum_base_of_summable_norm`: **the sum over the terms as a sum over the
  bases**.
* `CubeGrid.IsVacuumBounded.hasSum_linkData`, `CubeGrid.IsVacuumBounded.hasSum_vacuumData`: the
  link and vacuum expansions of the vacuum gas (`eq:link-expansion`, `eq:vacuum-occurrences`) over
  the valid data, the hypotheses `hlink`, `hvac` of the former with `IsVac` the clusters of the
  vacuum polymers.
* `DressedLoopForm.IsDressed.hasSum_oldData`: the old occurrences of the reference gas
  (`eq:old-occurrences`) over the valid data, the hypothesis `hold` with `IsOld` its clusters.
* `DressedLoopForm.IsDressed.hasSum_preGrouping_of_summable_norm`: **`eq:pre-grouping` with the
  expansions inserted**: the sum over the terms is the sum over the bases of
  `Q_k(𝔅) Π_{M ∈ 𝔐} e^{-Ψ(M)} Q_{k+1}(𝔐) w(b)`, for any word `w` of the bases.

## References

* [WL] `eq:pre-grouping`, `eq:old-occurrences`, `eq:link-expansion`, `eq:vacuum-occurrences`,
  `prop:regrouping` (the convergence assumed there).
-/

@[expose] public section

open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open ClusterIncidence

section Step

variable {C : CubeSystem} {κ : Type*} {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace PreGroupingTerm

/-! ### The base of a term and the data valid for it -/

variable (t : PreGroupingTerm γ hk hk')

/-- **The base `(𝔅, 𝔜, 𝔐)` of a term** ([WL] `eq:pre-grouping`): the term without its
occurrence vertices, links and vacuum occurrences. -/
def base : PreGroupingTerm γ hk hk' :=
  { t with occurrences := ∅, links := ∅, vacuum := ∅ }

@[simp] theorem base_members : t.base.members = t.members := rfl

@[simp] theorem base_components : t.base.components = t.components := rfl

@[simp] theorem base_polymers : t.base.polymers = t.polymers := rfl

@[simp] theorem base_occurrences : t.base.occurrences = ∅ := rfl

@[simp] theorem base_links : t.base.links = ∅ := rfl

@[simp] theorem base_vacuum : t.base.vacuum = ∅ := rfl

@[simp] theorem base_base : t.base.base = t.base := rfl

@[simp] theorem vacuumCarriers_base : t.base.vacuumCarriers = t.vacuumCarriers := rfl

variable (Inc R : TermGroup C γ hk → TermGroup C γ hk → Prop)
  (IsOld : Multiset (TermGroup C γ hk) → Prop)
  (IsVac : Multiset (Finset (C.pi (k + 1) hk').Idx) → Prop)

/-- **The occurrence vertices valid for a family `𝔅`** ([WL] `eq:old-occurrences`): a graph of
multiplicities of clusters `IsOld` each incompatible with a member of `𝔅`.  For the reference gas
of the step `k` these are `DressedLoopForm.OldVertexSet`. -/
def IsOldData (𝔅 : Finset (TermGroup C γ hk)) (V : Finset (Multiset (TermGroup C γ hk) × ℕ)) :
    Prop :=
  Finsupp.IsGraph V ∧ ∀ v ∈ V, IsOld v.1 ∧ ∃ q ∈ v.1, ∃ W ∈ 𝔅, Inc q W

/-- **A link valid for a set `𝔐` of marked polymers** ([WL] before `eq:link-factor`): a link of
`𝔐` whose cluster is a cluster `IsVac`. -/
def IsLinkData (𝔐 : Finset (Finset (C.pi (k + 1) hk').Idx))
    (l : Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx)) :
    Prop :=
  ClusterIncidence.IsLink Cubes.ClusterNotSim 𝔐 l ∧ IsVac l.2

/-- **A vacuum occurrence valid for a set `𝔐` of marked polymers** ([WL] `eq:vacuum-occurrences`):
a cluster `IsVac` incompatible with `s(𝒞) ≥ 2` members of `𝔐`. -/
def IsVacuumData (𝔐 : Finset (Finset (C.pi (k + 1) hk').Idx))
    (𝒞 : Multiset (Finset (C.pi (k + 1) hk').Idx)) : Prop :=
  2 ≤ incCount Cubes.ClusterNotSim 𝔐 𝒞 ∧ IsVac 𝒞

/-- No occurrence vertices are valid data. -/
theorem isOldData_empty (𝔅 : Finset (TermGroup C γ hk)) : IsOldData Inc IsOld 𝔅 ∅ :=
  ⟨Finsupp.isGraph_empty, fun _ h ↦ absurd h (notMem_empty _)⟩

variable {Inc R IsOld IsVac}

/-- The links of `𝔐` have a nonempty set `T`. -/
theorem IsLinkData.nonempty {𝔐 : Finset (Finset (C.pi (k + 1) hk').Idx)}
    {l : Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx)}
    (h : IsLinkData IsVac 𝔐 l) : l.1.Nonempty :=
  h.1.2.1

/-- A vacuum occurrence valid for the marked polymers of a term has a carrier. -/
theorem IsVacuumData.vacuumCarriers_nonempty {t : PreGroupingTerm γ hk hk'}
    {𝒞 : Multiset (Finset (C.pi (k + 1) hk').Idx)}
    (h : IsVacuumData IsVac t.polymers 𝒞) : (t.vacuumCarriers 𝒞).Nonempty := by
  rw [← card_pos, card_vacuumCarriers]
  exact lt_of_lt_of_le two_pos h.1

variable [DecidableEq κ] {t}

/-- **A term is valid iff its base is, its data are valid for its base, and its carriers are a
choice** ([WL] `sec:groups-of-step`: the terms `t = (𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))` are the bases of
`eq:pre-grouping` with the old occurrences, links and vacuum occurrences of the expansions, each
link and vacuum occurrence carried by one of its marked polymers). -/
theorem isValid_iff :
    t.IsValid Inc R IsOld IsVac ↔
      t.base.IsValid Inc R IsOld IsVac ∧ IsOldData Inc IsOld t.members t.occurrences ∧
        (∀ l ∈ t.linkSet, IsLinkData IsVac t.polymers l) ∧
        t.links ∈ t.linkSet.choiceGraphs Prod.fst ∧
        (∀ 𝒞 ∈ t.vacuumSet, IsVacuumData IsVac t.polymers 𝒞) ∧
        t.vacuum ∈ t.vacuumSet.choiceGraphs t.vacuumCarriers := by
  constructor
  · intro ht
    refine ⟨?_, ⟨ht.isGraph_occurrences, fun v hv ↦ ⟨ht.isOld v hv, ht.exists_incompatible v hv⟩⟩,
      fun l hl ↦ ?_, ht.links_mem_choiceGraphs, fun 𝒞 h𝒞 ↦ ?_, ht.vacuum_mem_choiceGraphs⟩
    · exact
        { pairwise_members := ht.pairwise_members
          isGraph_occurrences := Finsupp.isGraph_empty
          isOld := fun _ h ↦ absurd h (notMem_empty _)
          exists_incompatible := fun _ h ↦ absurd h (notMem_empty _)
          isComponentFamily := ht.isComponentFamily
          active := ht.active
          pairwise_polymers := ht.pairwise_polymers
          isMarked := fun M hM ↦ (MarkedConstituent.isMarked_congr (M := t.marked M)
            (M' := t.base.marked M) rfl rfl rfl).1 (ht.isMarked M hM)
          exists_cover_subset := ht.exists_cover_subset
          eq_of_touchesSites := ht.eq_of_touchesSites
          carrier_mem_links := fun _ h ↦ absurd h (notMem_empty _)
          subset_polymers_of_mem_links := fun _ h ↦ absurd h (notMem_empty _)
          isVac_of_mem_links := fun _ h ↦ absurd h (notMem_empty _)
          notSim_of_mem_links := fun _ h ↦ absurd h (notMem_empty _)
          injOn_links := by simp
          isVac_of_mem_vacuum := fun _ h ↦ absurd h (notMem_empty _)
          carrier_mem_vacuum := fun _ h ↦ absurd h (notMem_empty _)
          exists_ne_of_mem_vacuum := fun _ h ↦ absurd h (notMem_empty _)
          injOn_vacuum := by simp }
    · obtain ⟨l', hl', rfl⟩ := mem_image.1 hl
      exact ⟨⟨ht.subset_polymers_of_mem_links l' hl', ⟨_, ht.carrier_mem_links l' hl'⟩,
        ht.notSim_of_mem_links l' hl'⟩, ht.isVac_of_mem_links l' hl'⟩
    · obtain ⟨o, ho, rfl⟩ := mem_image.1 h𝒞
      exact ⟨two_le_incCount_iff.2 (ht.exists_ne_of_mem_vacuum o ho), ht.isVac_of_mem_vacuum o ho⟩
  · rintro ⟨hb, hV, hld, hL, hvd, hO⟩
    exact
      { pairwise_members := hb.pairwise_members
        isGraph_occurrences := hV.1
        isOld := fun v hv ↦ (hV.2 v hv).1
        exists_incompatible := fun v hv ↦ (hV.2 v hv).2
        isComponentFamily := hb.isComponentFamily
        active := hb.active
        pairwise_polymers := hb.pairwise_polymers
        isMarked := fun M hM ↦ (MarkedConstituent.isMarked_congr (M := t.base.marked M)
          (M' := t.marked M) rfl rfl rfl).1 (hb.isMarked M hM)
        exists_cover_subset := hb.exists_cover_subset
        eq_of_touchesSites := hb.eq_of_touchesSites
        carrier_mem_links := fun _ hl ↦ fst_mem_of_mem_choiceGraphs hL hl
        subset_polymers_of_mem_links := fun l hl ↦ (hld l.2 (mem_image_of_mem _ hl)).1.1
        isVac_of_mem_links := fun l hl ↦ (hld l.2 (mem_image_of_mem _ hl)).2
        notSim_of_mem_links := fun l hl ↦ (hld l.2 (mem_image_of_mem _ hl)).1.2.2
        injOn_links := (mem_choiceGraphs.1 hL).2.2
        isVac_of_mem_vacuum := fun o ho ↦ (hvd o.2 (mem_image_of_mem _ ho)).2
        carrier_mem_vacuum := fun _ ho ↦ mem_vacuumCarriers.1 (fst_mem_of_mem_choiceGraphs hO ho)
        exists_ne_of_mem_vacuum := fun o ho ↦
          two_le_incCount_iff.1 (hvd o.2 (mem_image_of_mem _ ho)).1
        injOn_vacuum := (mem_choiceGraphs.1 hO).2.2 }

/-! ### The valid terms as bases with data and carriers -/

variable (Inc R IsOld IsVac) in
/-- **The valid bases** `(𝔅, 𝔜, 𝔐)` of `eq:pre-grouping`: the valid terms which are their own
bases. -/
abbrev Base : Type _ :=
  {b : PreGroupingTerm γ hk hk' // b.IsValid Inc R IsOld IsVac ∧ b.base = b}

variable (γ hk hk') in
/-- **The data of a term on a base**: its occurrence vertices, its links `(T, 𝒞)` and its vacuum
occurrences, without their carriers. -/
@[ext]
structure Data where
  /-- The occurrence vertices `(Γ, n)` of the old occurrences. -/
  occurrences : Finset (Multiset (TermGroup C γ hk) × ℕ)
  /-- The links `(T, 𝒞)`, without their carriers. -/
  links : Finset (Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx))
  /-- The vacuum occurrences `𝒞`, without their carriers. -/
  vacuum : Finset (Multiset (Finset (C.pi (k + 1) hk').Idx))

variable (Inc IsOld IsVac) in
/-- **The data valid for a base**: occurrence vertices, links and vacuum occurrences valid for
it. -/
def IsData (b : PreGroupingTerm γ hk hk') (x : Data γ hk hk') : Prop :=
  IsOldData Inc IsOld b.members x.occurrences ∧ (∀ l ∈ x.links, IsLinkData IsVac b.polymers l) ∧
    ∀ 𝒞 ∈ x.vacuum, IsVacuumData IsVac b.polymers 𝒞

/-- **The choices of the carriers** of the links and the vacuum occurrences of data on a base. -/
def carrierChoices (b : PreGroupingTerm γ hk hk') (x : Data γ hk hk') :
    Finset (Finset (Finset (C.pi (k + 1) hk').Idx ×
        (Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx))) ×
      Finset (Finset (C.pi (k + 1) hk').Idx × Multiset (Finset (C.pi (k + 1) hk').Idx))) :=
  x.links.choiceGraphs Prod.fst ×ˢ x.vacuum.choiceGraphs b.vacuumCarriers

/-- **The term of a base with occurrence vertices `V` and carried links and vacuum occurrences.** -/
def assemble (b : PreGroupingTerm γ hk hk') (V : Finset (Multiset (TermGroup C γ hk) × ℕ))
    (c : Finset (Finset (C.pi (k + 1) hk').Idx ×
        (Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx))) ×
      Finset (Finset (C.pi (k + 1) hk').Idx × Multiset (Finset (C.pi (k + 1) hk').Idx))) :
    PreGroupingTerm γ hk hk' :=
  ({ b with occurrences := V } : PreGroupingTerm γ hk hk').withCarriers c.1 c.2

/-- **A valid base with valid data and a choice of the carriers assembles to a valid term**
(`isValid_iff`). -/
theorem isValid_assemble {b : PreGroupingTerm γ hk hk'}
    (hb : b.IsValid Inc R IsOld IsVac ∧ b.base = b)
    {x : Data γ hk hk'} (hx : IsData Inc IsOld IsVac b x) {c} (hc : c ∈ carrierChoices b x) :
    (assemble b x.occurrences c).IsValid Inc R IsOld IsVac := by
  obtain ⟨hL, hO⟩ := mem_product.1 hc
  have hls : (assemble b x.occurrences c).linkSet = x.links := (mem_choiceGraphs.1 hL).1
  have hvs : (assemble b x.occurrences c).vacuumSet = x.vacuum := (mem_choiceGraphs.1 hO).1
  have hbase : (assemble b x.occurrences c).base = b := hb.2
  refine isValid_iff.2 ⟨hbase ▸ hb.1, hx.1, hls ▸ hx.2.1, hls ▸ hL, hvs ▸ hx.2.2, hvs ▸ hO⟩

variable (Inc R IsOld IsVac) in
/-- **The valid terms are the valid bases with valid data and a choice of the carriers**
([WL] `sec:groups-of-step`): a term goes to its base, its occurrence vertices, links and vacuum
occurrences, and its carriers; the inverse assembles them (`isValid_iff`). -/
def dataEquiv :
    {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ≃
      Σ p : (Σ b : Base Inc R IsOld IsVac, {x : Data γ hk hk' // IsData Inc IsOld IsVac b.1 x}),
        carrierChoices p.1.1 p.2.1 where
  toFun t :=
    have h := isValid_iff.1 t.2
    ⟨⟨⟨t.1.base, h.1, base_base _⟩, ⟨⟨t.1.occurrences, t.1.linkSet, t.1.vacuumSet⟩,
      h.2.1, h.2.2.1, h.2.2.2.2.1⟩⟩, ⟨(t.1.links, t.1.vacuum),
      mem_product.2 ⟨h.2.2.2.1, h.2.2.2.2.2⟩⟩⟩
  invFun p :=
    ⟨assemble p.1.1.1 p.1.2.1.occurrences p.2.1, isValid_assemble p.1.1.2 p.1.2.2 p.2.2⟩
  left_inv t := rfl
  right_inv p := by
    obtain ⟨⟨⟨b, hb⟩, ⟨x, hx⟩⟩, ⟨c, hc⟩⟩ := p
    obtain ⟨hL, hO⟩ := mem_product.1 hc
    refine Sigma.subtype_ext (Sigma.subtype_ext (Subtype.ext hb.2) ?_) rfl
    exact Data.ext rfl (mem_choiceGraphs.1 hL).1 (mem_choiceGraphs.1 hO).1

@[simp] theorem dataEquiv_symm_apply_coe (p) :
    ((dataEquiv Inc R IsOld IsVac).symm p : PreGroupingTerm γ hk hk') =
      assemble p.1.1.1 p.1.2.1.occurrences p.2.1 :=
  rfl

/-! ### The sum over the terms as a sum over the bases -/

variable {K : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
  (u : Finset (Finset (C.pi (k + 1) hk').Idx) × Multiset (Finset (C.pi (k + 1) hk').Idx) → K)
  (v : ℕ → Multiset (Finset (C.pi (k + 1) hk').Idx) → K) (φ : Multiset (TermGroup C γ hk) → K)

omit [CompleteSpace K] in
/-- **The sum over the choices of the carriers of the terms with given data** is the product of the
factors of the occurrence vertices, of `u` over the links and of `v(s(𝒞))` over the vacuum
occurrences (`sum_termFactor_withCarriers_eq`). -/
theorem sum_carrierChoices_termFactor {b : PreGroupingTerm γ hk hk'}
    (hb : b.IsValid Inc R IsOld IsVac ∧ b.base = b) {x : Data γ hk hk'}
    (hx : IsData Inc IsOld IsVac b x) :
    ∑ c ∈ carrierChoices b x,
        TermConstituent.termFactor u v φ (assemble b x.occurrences c).toConstituents =
      (∏ o ∈ x.occurrences, (-φ o.1) ^ o.2 / o.2.factorial) *
        ((∏ l ∈ x.links, u l) *
          ∏ 𝒞 ∈ x.vacuum, v (incCount Cubes.ClusterNotSim b.polymers 𝒞) 𝒞) := by
  rw [carrierChoices, sum_product]
  exact sum_termFactor_withCarriers_eq (t := { b with occurrences := x.occurrences }) u v φ
    (fun L hL O hO ↦ isValid_assemble hb hx (c := (L, O)) (mem_product.2 ⟨hL, hO⟩))
    (fun l hl ↦ (hx.2.1 l hl).nonempty) fun 𝒞 h𝒞 ↦ (hx.2.2 𝒞 h𝒞).vacuumCarriers_nonempty

/-- **The sum over the terms is the sum over the bases** ([WL] `sec:groups-of-step`, inserting
`eq:old-occurrences`, `eq:link-expansion` and `eq:vacuum-occurrences` into `eq:pre-grouping`, under
the absolute convergence of `prop:regrouping`): if, on every valid base `b = (𝔅, 𝔜, 𝔐)`, the
factors of the valid occurrence vertices sum to `Q(b)`, the products of `u` over the finite sets of
valid links to `X(b)`, and the products of `v(s(𝒞))` over the finite sets of valid vacuum
occurrences to `Y(b)`, and the sum over the valid terms of the numerical factors
(`TermConstituent.termFactor`) times a contribution `h` of the base converges absolutely, then the
sum over the bases of `Q(b) X(b) Y(b) h(b)` converges to the sum over the terms. -/
theorem hasSum_base_of_summable_norm (h : PreGroupingTerm γ hk hk' → K)
    {Q X Y : Base Inc R IsOld IsVac → K}
    (hold : ∀ b : Base Inc R IsOld IsVac,
      HasSum (fun V : {V // IsOldData Inc IsOld b.1.members V} ↦
        ∏ o ∈ V.1, (-φ o.1) ^ o.2 / o.2.factorial) (Q b))
    (hlink : ∀ b : Base Inc R IsOld IsVac,
      HasSum (fun 𝓛 : {𝓛 : Finset (Finset (Finset (C.pi (k + 1) hk').Idx) ×
          Multiset (Finset (C.pi (k + 1) hk').Idx)) // ∀ l ∈ 𝓛, IsLinkData IsVac b.1.polymers l} ↦
        ∏ l ∈ 𝓛.1, u l) (X b))
    (hvac : ∀ b : Base Inc R IsOld IsVac,
      HasSum (fun 𝒪 : {𝒪 : Finset (Multiset (Finset (C.pi (k + 1) hk').Idx)) //
          ∀ 𝒞 ∈ 𝒪, IsVacuumData IsVac b.1.polymers 𝒞} ↦
        ∏ 𝒞 ∈ 𝒪.1, v (incCount Cubes.ClusterNotSim b.1.polymers 𝒞) 𝒞) (Y b))
    (hs : Summable fun t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ↦
      ‖TermConstituent.termFactor u v φ t.1.toConstituents * h t.1.base‖) :
    HasSum (fun b : Base Inc R IsOld IsVac ↦ Q b * (X b * Y b) * h b.1)
      (∑' t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac},
        TermConstituent.termFactor u v φ t.1.toConstituents * h t.1.base) := by
  set e := dataEquiv Inc R IsOld IsVac
  set f : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} → K := fun t ↦
    TermConstituent.termFactor u v φ t.1.toConstituents * h t.1.base with hf
  -- the contribution of the data on a base, summed over the carriers
  set F : (Σ b : Base Inc R IsOld IsVac, {x : Data γ hk hk' // IsData Inc IsOld IsVac b.1 x}) →
      K := fun p ↦ (∏ o ∈ p.2.1.occurrences, (-φ o.1) ^ o.2 / o.2.factorial) *
        ((∏ l ∈ p.2.1.links, u l) *
          ∏ 𝒞 ∈ p.2.1.vacuum, v (incCount Cubes.ClusterNotSim p.1.1.polymers 𝒞) 𝒞) * h p.1.1
    with hF
  have hfib : ∀ p, HasSum (fun c ↦ f (e.symm ⟨p, c⟩)) (F p) := fun p ↦ by
    have hc := (carrierChoices p.1.1 p.2.1).hasSum fun c ↦
      TermConstituent.termFactor u v φ (assemble p.1.1 p.2.1.occurrences c).toConstituents * h p.1.1
    rw [← sum_mul, sum_carrierChoices_termFactor u v φ p.1.2 p.2.2] at hc
    convert hc using 1
    funext c
    simp only [hf, e, dataEquiv_symm_apply_coe, Function.comp_apply]
    congr 2
    exact p.1.2.2
  have hsum : HasSum F (∑' t, f t) :=
    ((e.symm.hasSum_iff (f := f)).2 hs.of_norm.hasSum).sigma hfib
  have hsn : Summable fun q ↦ ‖f (e.symm q)‖ := (e.symm.summable_iff (f := fun t ↦ ‖f t‖)).2 hs
  have hFn : Summable fun p ↦ ‖F p‖ := by
    refine hsn.sigma.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ?_
    rw [← (hfib p).tsum_eq]
    exact norm_tsum_le_tsum_norm (hsn.sigma_factor p)
  refine hsum.sigma fun b ↦ ?_
  by_cases hb0 : h b.1 = 0
  · simp only [hF, hb0, mul_zero]
    exact hasSum_zero
  -- the data on `b` as a product of the three kinds of data
  let e' : {x : Data γ hk hk' // IsData Inc IsOld IsVac b.1 x} ≃
      {V // IsOldData Inc IsOld b.1.members V} ×
        ({𝓛 : Finset (Finset (Finset (C.pi (k + 1) hk').Idx) ×
            Multiset (Finset (C.pi (k + 1) hk').Idx)) // ∀ l ∈ 𝓛, IsLinkData IsVac b.1.polymers l} ×
          {𝒪 : Finset (Multiset (Finset (C.pi (k + 1) hk').Idx)) //
            ∀ 𝒞 ∈ 𝒪, IsVacuumData IsVac b.1.polymers 𝒞}) :=
    { toFun x := (⟨x.1.occurrences, x.2.1⟩, ⟨x.1.links, x.2.2.1⟩, ⟨x.1.vacuum, x.2.2.2⟩)
      invFun z := ⟨⟨z.1.1, z.2.1.1, z.2.2.1⟩, z.1.2, z.2.1.2, z.2.2.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  set g : {V // IsOldData Inc IsOld b.1.members V} ×
      ({𝓛 : Finset (Finset (Finset (C.pi (k + 1) hk').Idx) ×
          Multiset (Finset (C.pi (k + 1) hk').Idx)) // ∀ l ∈ 𝓛, IsLinkData IsVac b.1.polymers l} ×
        {𝒪 : Finset (Multiset (Finset (C.pi (k + 1) hk').Idx)) //
          ∀ 𝒞 ∈ 𝒪, IsVacuumData IsVac b.1.polymers 𝒞}) → K := fun z ↦
    (∏ o ∈ z.1.1, (-φ o.1) ^ o.2 / o.2.factorial) *
      ((∏ l ∈ z.2.1.1, u l) * ∏ 𝒞 ∈ z.2.2.1, v (incCount Cubes.ClusterNotSim b.1.polymers 𝒞) 𝒞)
    with hg
  have hFg : ∀ x, F ⟨b, x⟩ = g (e' x) * h b.1 := fun _ ↦ rfl
  have hg₁ : Summable g := by
    refine (e'.summable_iff (f := g)).1 ?_
    convert ((hFn.sigma_factor b).of_norm).mul_right (h b.1)⁻¹ using 2 with x
    rw [hFg, mul_inv_cancel_right₀ hb0]
    rfl
  have hg₂ : Summable fun y : {𝓛 : Finset (Finset (Finset (C.pi (k + 1) hk').Idx) ×
          Multiset (Finset (C.pi (k + 1) hk').Idx)) // ∀ l ∈ 𝓛, IsLinkData IsVac b.1.polymers l} ×
        {𝒪 : Finset (Multiset (Finset (C.pi (k + 1) hk').Idx)) //
          ∀ 𝒞 ∈ 𝒪, IsVacuumData IsVac b.1.polymers 𝒞} ↦
      (∏ l ∈ y.1.1, u l) * ∏ 𝒞 ∈ y.2.1, v (incCount Cubes.ClusterNotSim b.1.polymers 𝒞) 𝒞 := by
    have := hg₁.comp_injective (i := fun y ↦ (⟨∅, isOldData_empty Inc IsOld _⟩, y))
      fun y y' hy ↦ congrArg Prod.snd hy
    simpa only [Function.comp_def, hg, prod_empty, one_mul] using this
  have htri : HasSum g (Q b * (X b * Y b)) := (hold b).mul ((hlink b).mul (hvac b) hg₂) hg₁
  simp only [hFg]
  exact ((e'.hasSum_iff (f := g)).2 htri).mul_right _

end PreGroupingTerm

end Step

/-! ### The link and vacuum expansions of the vacuum gas over the valid data -/

namespace CubeGrid.IsVacuumBounded

open _root_.CoreLean.PolymerGrid PreGroupingTerm

variable {C : CubeSystem} {k : ℕ} {hk' : k + 1 ≤ C.k} {P : Finset (Finset (C.pi (k + 1) hk').Idx)}
  {H : P → ℂ} {κ' : ℝ} (hH : (C.pi (k + 1) hk').IsVacuumBounded κ' H)
  (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hκ : kappaVac ≤ κ')
include hH hP hκ

/-- **[WL] `eq:link-expansion` over the valid links**: for vacuum-bounded activities `H` and `H₀`
of the vacuum polymers `P` (rates `κ, κ₀ ≥ κ_vac`), the products of the link factors over the
finite sets of links of `𝔐` whose clusters are clusters of `P` sum to
`Π_M e^{-Ψ(M)} Q(𝔐) / (Π_M e^{-Ψ_∘(M)} Q_∘(𝔐))`: the hypothesis `hlink` of
`PreGroupingTerm.hasSum_base_of_summable_norm`. -/
theorem hasSum_linkData {H₀ : P → ℂ} {κ₀ : ℝ} (hH₀ : (C.pi (k + 1) hk').IsVacuumBounded κ₀ H₀)
    (hκ₀ : kappaVac ≤ κ₀) (𝔐 : Finset (Finset (C.pi (k + 1) hk').Idx)) :
    HasSum (fun 𝓛 : {𝓛 : Finset (Finset (Finset (C.pi (k + 1) hk').Idx) ×
          Multiset (Finset (C.pi (k + 1) hk').Idx)) //
          ∀ l ∈ 𝓛, IsLinkData (Cubes.IsCluster P) 𝔐 l} ↦
        ∏ l ∈ 𝓛.1, linkFactor (Cubes.clusterWeight P H) (Cubes.clusterWeight P H₀) l)
      ((∏ M ∈ 𝔐, Complex.exp (-Psi P H M)) * Qm P H 𝔐 /
        ((∏ M ∈ 𝔐, Complex.exp (-Psi P H₀ M)) * Qm P H₀ 𝔐)) := by
  have hc : (∏ M ∈ 𝔐, Complex.exp (-Psi P H₀ M)) * Qm P H₀ 𝔐 ≠ 0 :=
    mul_ne_zero (prod_ne_zero_iff.2 fun _ _ ↦ Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  refine (hasSum_prod_subtype_and_iff (p := ClusterIncidence.IsLink Cubes.ClusterNotSim 𝔐)
    (q := fun l ↦ Cubes.IsCluster P l.2) fun l _ hl ↦ linkFactor_eq_zero_of_eq_zero
      (Cubes.clusterWeight_eq_zero_of_not_isCluster H hl)
      (Cubes.clusterWeight_eq_zero_of_not_isCluster H₀ hl)).2 ?_
  rw [div_eq_inv_mul]
  simpa only [inv_mul_cancel_left₀ hc] using
    (hH.hasSum_linkExpansion hP hκ hH₀ hκ₀ 𝔐).mul_left
      ((∏ M ∈ 𝔐, Complex.exp (-Psi P H₀ M)) * Qm P H₀ 𝔐)⁻¹

/-- **[WL] `eq:vacuum-occurrences` over the valid vacuum occurrences**: for vacuum-bounded
activities `H` of the vacuum polymers `P` (rate `κ ≥ κ_vac`), the products of the factors
`v_𝒞 = exp((s(𝒞) - 1) φ(𝒞)) - 1` over the finite sets of clusters of `P` incompatible with
`s(𝒞) ≥ 2` members of `𝔐` sum to `Q(𝔐)`: the hypothesis `hvac` of
`PreGroupingTerm.hasSum_base_of_summable_norm`. -/
theorem hasSum_vacuumData (𝔐 : Finset (Finset (C.pi (k + 1) hk').Idx)) :
    HasSum (fun 𝒪 : {𝒪 : Finset (Multiset (Finset (C.pi (k + 1) hk').Idx)) //
          ∀ 𝒞 ∈ 𝒪, IsVacuumData (Cubes.IsCluster P) 𝔐 𝒞} ↦
        ∏ 𝒞 ∈ 𝒪.1, vacuumOccurrenceFactor (Cubes.clusterWeight P H)
          (incCount Cubes.ClusterNotSim 𝔐 𝒞) 𝒞)
      (Qm P H 𝔐) :=
  (hasSum_prod_subtype_and_iff (p := fun 𝒞 ↦ 2 ≤ incCount Cubes.ClusterNotSim 𝔐 𝒞)
    (q := Cubes.IsCluster P) fun _ _ h𝒞 ↦ vacuumOccurrenceFactor_eq_zero
      (Cubes.clusterWeight_eq_zero_of_not_isCluster H h𝒞) _).2
    (hH.hasSum_vacuumOccurrences hP hκ 𝔐)

end CubeGrid.IsVacuumBounded

/-! ### The old occurrences of the reference gas over the valid data -/

namespace DressedLoopForm.IsDressed

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)}
  {F : DressedLoopForm t γ (d := d)} {π : ∀ c, UnitaryRep G (d c)} {Λ : ℝ}
  {c : DressedLoopConstants Λ} {b : DressedLoopBounds} {a : ℂ} {hG : G.LieInput}

/-- **[WL] `eq:old-occurrences` over the valid occurrence vertices**: on a term of the class, the
products of `(-φ_k(Γ))ⁿ / n!` over the occurrence vertices valid for a family `𝔅`, with `IsOld`
the clusters of the reference gas and `Inc` its incompatibility, sum to `Q_k(𝔅)`: the hypothesis
`hold` of `PreGroupingTerm.hasSum_base_of_summable_norm`. -/
theorem hasSum_oldData (h : F.IsDressed π c b a hG) (𝔅 : Finset (TermGroup C γ t.label.ord_le)) :
    HasSum (fun V : {V // PreGroupingTerm.IsOldData F.Incompatible F.IsReferenceCluster 𝔅 V} ↦
        ∏ o ∈ V.1, (-F.clusterNumber o.1) ^ o.2 / o.2.factorial)
      (F.interaction 𝔅) :=
  h.hasSum_interaction_occurrenceVertices 𝔅

open _root_.CoreLean.PolymerGrid PreGroupingTerm in
/-- **[WL] `eq:pre-grouping` with the expansions inserted, as a sum over the bases**: on a term of
the class at the step `k`, for vacuum-bounded activities `H` (at the configuration) and `H₀` (at the
reference data) of the vacuum polymers `P` of the step `k + 1` (rates `κ, κ₀ ≥ κ_vac`), any
relation `R` of compatibility of the members and any contribution `w` of the bases, if the sum over
the valid terms `t` of their numerical factors (`TermConstituent.termFactor` with the factors
`u_λ` of `eq:link-factor`, `v_𝒞` of `eq:vacuum-occurrences` and `φ_k` of `eq:old-occurrences`)
times `Π_{M ∈ 𝔐} e^{-Ψ_∘(M)} w(base t)` converges absolutely (the hypothesis of
`prop:regrouping`), then the sum over the bases `b = (𝔅, 𝔜, 𝔐)` of
`Q_k(𝔅) Π_{M ∈ 𝔐} e^{-Ψ(M)} Q_{k+1}(𝔐) w(b)` converges to the sum over the terms.

For `w(b)` the word of `b` with the marked activities `H̃(M)` in the places of the tensors
`Ĥ(M) = e^{-Ψ(M)} H̃(M)` of `prop:marked-polymers`, the summand is that of `eq:pre-grouping`,
`Q_k(𝔅) Q_{k+1}(𝔐) w(𝔅, 𝔜, 𝔐)`, the word being multilinear in the tensors of the marked
polymers; and the contribution of a term is `w(base t)` with the tensors `e^{-Ψ_∘(M)} H̃(M)` of the
insertions `Y_𝒢` of `def:groups-of-step`, times its numerical factors.  This is
`PreGroupingTerm.hasSum_base_of_summable_norm` with the expansions `eq:old-occurrences`
(`hasSum_oldData`), `eq:link-expansion` (`CubeGrid.IsVacuumBounded.hasSum_linkData`) and
`eq:vacuum-occurrences` at the reference data (`CubeGrid.IsVacuumBounded.hasSum_vacuumData`). -/
theorem hasSum_preGrouping_of_summable_norm (h : F.IsDressed π c b a hG) {hk' : k + 1 ≤ C.k}
    {P : Finset (Finset (C.pi (k + 1) hk').Idx)} {H H₀ : P → ℂ} {κ κ₀ : ℝ}
    (hH : (C.pi (k + 1) hk').IsVacuumBounded κ H) (hH₀ : (C.pi (k + 1) hk').IsVacuumBounded κ₀ H₀)
    (hP : ∀ Z ∈ P, Cubes.IsConn Z) (hκ : kappaVac ≤ κ) (hκ₀ : kappaVac ≤ κ₀)
    (R : TermGroup C γ t.label.ord_le → TermGroup C γ t.label.ord_le → Prop)
    (w : PreGroupingTerm γ t.label.ord_le hk' → ℂ)
    (hs : Summable fun t' : {t' : PreGroupingTerm γ t.label.ord_le hk' //
        t'.IsValid F.Incompatible R F.IsReferenceCluster (Cubes.IsCluster P)} ↦
      ‖TermConstituent.termFactor (linkFactor (Cubes.clusterWeight P H) (Cubes.clusterWeight P H₀))
          (vacuumOccurrenceFactor (Cubes.clusterWeight P H₀)) F.clusterNumber
          t'.1.toConstituents *
        ((∏ M ∈ t'.1.polymers, Complex.exp (-Psi P H₀ M)) * w t'.1.base)‖) :
    HasSum (fun b : Base F.Incompatible R F.IsReferenceCluster (Cubes.IsCluster P) ↦
        F.interaction b.1.members *
          ((∏ M ∈ b.1.polymers, Complex.exp (-Psi P H M)) * Qm P H b.1.polymers) * w b.1)
      (∑' t' : {t' : PreGroupingTerm γ t.label.ord_le hk' //
          t'.IsValid F.Incompatible R F.IsReferenceCluster (Cubes.IsCluster P)},
        TermConstituent.termFactor (linkFactor (Cubes.clusterWeight P H) (Cubes.clusterWeight P H₀))
            (vacuumOccurrenceFactor (Cubes.clusterWeight P H₀)) F.clusterNumber
            t'.1.toConstituents *
          ((∏ M ∈ t'.1.polymers, Complex.exp (-Psi P H₀ M)) * w t'.1.base)) := by
  have hb := hasSum_base_of_summable_norm
    (linkFactor (Cubes.clusterWeight P H) (Cubes.clusterWeight P H₀))
    (vacuumOccurrenceFactor (Cubes.clusterWeight P H₀)) F.clusterNumber
    (fun p ↦ (∏ M ∈ p.polymers, Complex.exp (-Psi P H₀ M)) * w p)
    (fun b ↦ h.hasSum_oldData b.1.members)
    (fun b ↦ hH.hasSum_linkData hP hκ hH₀ hκ₀ b.1.polymers)
    (fun b ↦ hH₀.hasSum_vacuumData hP hκ₀ b.1.polymers) hs
  convert hb using 1
  · funext b
    have hA : ∏ M ∈ b.1.polymers, Complex.exp (-Psi P H₀ M) ≠ 0 :=
      prod_ne_zero_iff.2 fun _ _ ↦ Complex.exp_ne_zero _
    have hQ : Qm P H₀ b.1.polymers ≠ 0 := Complex.exp_ne_zero _
    field_simp
  · rfl

end DressedLoopForm.IsDressed

end CoreLean.WilsonLoop
