module

public import CoreLean.WilsonLoop.Proof.PreGroupingTerms

/-!
# The terms as sets of constituents, and the regrouping — [WL] `prop:regrouping`

A term `t = (𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))` of `eq:pre-grouping` with the expansions inserted
(`PreGroupingTerm`, [WL] `Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`,
`sec:groups-of-step`) is determined by its constituents.  This file builds the term of a set of
constituents (`PreGroupingTerm.ofConstituents`), proves that the valid terms are the valid sets of
constituents (`PreGroupingTerm.constituentsEquiv`), and with it the bijection and the rearrangement
of the proof of `prop:regrouping`: `t ↦ 𝔉` is a bijection onto [WL]'s sets of pairwise compatible
groups of the step `k + 1` (`PreGroupingTerm.groupsEquiv`), and under the convergence of the sum
over the terms the sum over these sets converges to it (`PreGroupingTerm.hasSum_regrouping`).

## Main definitions

* `PreGroupingTerm.ofConstituents`: the term of a set of constituents.
* `PreGroupingTerm.constituentsEquiv`: the valid terms are the valid sets of constituents.
* `PreGroupingTerm.groupsEquiv`: **the bijection `t ↦ 𝔉` of `prop:regrouping`**.

## Main statements

* `PreGroupingTerm.isValid_ofConstituents`: the term of a valid set of constituents is valid;
  `PreGroupingTerm.ofConstituents_toConstituents`, `PreGroupingTerm.toConstituents_ofConstituents`:
  the two maps are inverse to each other.
* `PreGroupingTerm.hasSum_regrouping`: **the rearrangement of the proof of [WL]
  `prop:regrouping`**: if the contributions of the terms are summable, the sum over the sets of
  pairwise compatible groups of the contributions of their unions converges to the sum over the
  terms; `PreGroupingTerm.hasSum_regrouping_of_summable_norm`: under [WL]'s absolute convergence.
* `PreGroupingTerm.hasSum_regrouping_mul`, `PreGroupingTerm.hasSum_regrouping_mul_of_summable_norm`:
  the same with the numerical factors distributed over the groups.

## References

* [WL] `def:groups-of-step`, `prop:regrouping`, `eq:regrouped`.
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop

open PolymerGrid

section Step

variable {C : CubeSystem} {κ : Type*} [DecidableEq κ] {γ : κ → List (Bond C.size)} {k : ℕ}
  {hk : k ≤ C.k} {hk' : k + 1 ≤ C.k}

namespace PreGroupingTerm

variable {Inc R : TermGroup C γ hk → TermGroup C γ hk → Prop}
  {IsOld : Multiset (TermGroup C γ hk) → Prop}
  {IsVac : Multiset (Finset (C.pi (k + 1) hk').Idx) → Prop} {t : PreGroupingTerm γ hk hk'}

/-! ### The term of a set of constituents -/

variable (γ hk hk') in
/-- **The term of a set of constituents**, the inverse of `toConstituents` on the valid terms
(`ofConstituents_toConstituents`, `toConstituents_ofConstituents`): its members and occurrence
vertices, the components and the polymers of its marked constituents, and their links and vacuum
occurrences with them as carriers. -/
def ofConstituents (s : Finset (TermConstituent γ hk hk')) : PreGroupingTerm γ hk hk' where
  members := s.toLeft.toLeft
  occurrences := s.toLeft.toRight
  components := s.toRight.sup MarkedConstituent.components
  polymers := s.toRight.image MarkedConstituent.polymer
  links := s.toRight.biUnion fun M ↦ M.links.image (Prod.mk M.polymer)
  vacuum := s.toRight.biUnion fun M ↦ M.vacuum.image (Prod.mk M.polymer)

variable {s : Finset (TermConstituent γ hk hk')}

omit [DecidableEq κ] in
@[simp] theorem mem_ofConstituents_members {W : TermGroup C γ hk} :
    W ∈ (ofConstituents γ hk hk' s).members ↔ .inl (.inl W) ∈ s := by
  simp [ofConstituents]

omit [DecidableEq κ] in
@[simp] theorem mem_ofConstituents_occurrences {v : Multiset (TermGroup C γ hk) × ℕ} :
    v ∈ (ofConstituents γ hk hk' s).occurrences ↔ .inl (.inr v) ∈ s := by
  simp [ofConstituents]

omit [DecidableEq κ] in
theorem mem_ofConstituents_components {Y : Finset (C.pi k hk).Idx} :
    Y ∈ (ofConstituents γ hk hk' s).components ↔ ∃ M, .inr M ∈ s ∧ Y ∈ M.components := by
  simp [ofConstituents]

omit [DecidableEq κ] in
theorem mem_ofConstituents_polymers {P : Finset (C.pi (k + 1) hk').Idx} :
    P ∈ (ofConstituents γ hk hk' s).polymers ↔ ∃ M, .inr M ∈ s ∧ M.polymer = P := by
  simp [ofConstituents]

omit [DecidableEq κ] in
theorem mem_ofConstituents_links {l} :
    l ∈ (ofConstituents γ hk hk' s).links ↔
      ∃ M, .inr M ∈ s ∧ M.polymer = l.1 ∧ l.2 ∈ M.links := by
  simp only [ofConstituents, mem_biUnion, mem_toRight, mem_image]
  exact ⟨fun ⟨M, hM, x, hx, e⟩ ↦ ⟨M, hM, e ▸ rfl, e ▸ hx⟩,
    fun ⟨M, hM, e, hl⟩ ↦ ⟨M, hM, l.2, hl, Prod.ext e rfl⟩⟩

omit [DecidableEq κ] in
theorem mem_ofConstituents_vacuum {o} :
    o ∈ (ofConstituents γ hk hk' s).vacuum ↔
      ∃ M, .inr M ∈ s ∧ M.polymer = o.1 ∧ o.2 ∈ M.vacuum := by
  simp only [ofConstituents, mem_biUnion, mem_toRight, mem_image]
  exact ⟨fun ⟨M, hM, x, hx, e⟩ ↦ ⟨M, hM, e ▸ rfl, e ▸ hx⟩,
    fun ⟨M, hM, e, hl⟩ ↦ ⟨M, hM, o.2, hl, Prod.ext e rfl⟩⟩

/-- **A valid term is the term of its constituents.** -/
theorem ofConstituents_toConstituents (h : t.IsValid Inc R IsOld IsVac) :
    ofConstituents γ hk hk' t.toConstituents = t := by
  ext x
  · simp
  · simp
  · simp only [mem_ofConstituents_components, inr_mem_toConstituents]
    constructor
    · rintro ⟨_, ⟨P, -, rfl⟩, hx⟩
      exact (mem_componentsIn.1 hx).1
    · intro hx
      obtain ⟨P, hP, hxP⟩ := h.exists_cover_subset x hx
      exact ⟨_, ⟨P, hP, rfl⟩, mem_componentsIn.2 ⟨hx, hxP⟩⟩
  · simp only [mem_ofConstituents_polymers, inr_mem_toConstituents]
    exact ⟨fun ⟨_, ⟨P, hP, rfl⟩, e⟩ ↦ e ▸ hP, fun hx ↦ ⟨_, ⟨x, hx, rfl⟩, rfl⟩⟩
  · simp only [mem_ofConstituents_links, inr_mem_toConstituents]
    constructor
    · rintro ⟨_, ⟨P, -, rfl⟩, rfl, hx⟩
      exact mem_marked_links.1 hx
    · intro hx
      have hP := h.subset_polymers_of_mem_links x hx (h.carrier_mem_links x hx)
      exact ⟨_, ⟨x.1, hP, rfl⟩, rfl, mem_marked_links.2 hx⟩
  · simp only [mem_ofConstituents_vacuum, inr_mem_toConstituents]
    constructor
    · rintro ⟨_, ⟨P, -, rfl⟩, rfl, hx⟩
      exact mem_marked_vacuum.1 hx
    · intro hx
      exact ⟨_, ⟨x.1, (h.carrier_mem_vacuum x hx).1, rfl⟩, rfl, mem_marked_vacuum.2 hx⟩

variable (hs : (s : Set (TermConstituent γ hk hk')).Pairwise (TermConstituent.Admissible R))
  (h : TermConstituent.IsTerm Inc IsOld IsVac s)
include hs h

/-- **A marked polymer of a valid set of constituents is the marked polymer of its term**: its
components are those of the term in it, its touched members those which they touch, and its links
and vacuum occurrences those of which it is the carrier. -/
theorem marked_ofConstituents
    {M : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)} (hM : .inr M ∈ s) :
    (ofConstituents γ hk hk' s).marked M.polymer = M := by
  have hc : (ofConstituents γ hk hk' s).componentsIn M.polymer = M.components := by
    ext Y
    rw [mem_componentsIn, mem_ofConstituents_components]
    constructor
    · rintro ⟨⟨M', hM', hY⟩, hYM⟩
      have hM'M := TermConstituent.eq_of_not_disjoint_polymer hs hM' hM <| by
        obtain ⟨y, hy⟩ := (h.isMarked hM').nonempty_of_mem_components hY
        have hy' : CubeGrid.parent (C.pi k hk) (C.pi (k + 1) hk') y ∈
            CubeGrid.cover (C.pi k hk) (C.pi (k + 1) hk') Y := CubeGrid.mem_cover.2 ⟨y, hy, rfl⟩
        exact not_disjoint_iff.2 ⟨_, (h.isMarked hM').cover_subset hY hy', hYM hy'⟩
      exact hM'M ▸ hY
    · exact fun hY ↦ ⟨⟨M, hM, hY⟩, (h.isMarked hM).cover_subset hY⟩
  have hp {M'} (hM' : .inr M' ∈ s) (e : M'.polymer = M.polymer) : M' = M :=
    h.eq_of_polymer_eq hs hM' hM e
  ext x
  · rfl
  · rw [marked_components, hc]
  · rw [mem_marked_touched, mem_ofConstituents_members, MarkedConstituent.touchesSites_iff,
      marked_components, hc, ← MarkedConstituent.touchesSites_iff]
    exact ⟨fun ⟨hW, hMW⟩ ↦ h.touchingValid.mem_touched M hM x hW hMW,
      fun hx ↦ ⟨h.touchingValid.mem_of_mem_touched M hM x hx,
        h.touchingValid.touchesSites_of_mem_touched M hM x hx⟩⟩
  · rw [mem_marked_links, mem_ofConstituents_links]
    exact ⟨fun ⟨M', hM', e, hx⟩ ↦ hp hM' e ▸ hx, fun hx ↦ ⟨M, hM, rfl, hx⟩⟩
  · rw [mem_marked_vacuum, mem_ofConstituents_vacuum]
    exact ⟨fun ⟨M', hM', e, hx⟩ ↦ hp hM' e ▸ hx, fun hx ↦ ⟨M, hM, rfl, hx⟩⟩

/-- **A valid set of constituents is the set of the constituents of its term.** -/
theorem toConstituents_ofConstituents : (ofConstituents γ hk hk' s).toConstituents = s := by
  ext ((W | v) | M)
  · simp
  · simp
  · rw [inr_mem_toConstituents]
    constructor
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨M', hM', rfl⟩ := mem_ofConstituents_polymers.1 hP
      rwa [marked_ofConstituents hs h hM']
    · exact fun hM ↦ ⟨M.polymer, mem_ofConstituents_polymers.2 ⟨M, hM, rfl⟩,
        marked_ofConstituents hs h hM⟩

/-- **The term of a valid set of constituents is valid.** -/
theorem isValid_ofConstituents : (ofConstituents γ hk hk' s).IsValid Inc R IsOld IsVac := by
  have hm {P} (hP : P ∈ (ofConstituents γ hk hk' s).polymers) :
      ∃ M, .inr M ∈ s ∧ M.polymer = P ∧ (ofConstituents γ hk hk' s).marked P = M := by
    obtain ⟨M, hM, rfl⟩ := mem_ofConstituents_polymers.1 hP
    exact ⟨M, hM, rfl, marked_ofConstituents hs h hM⟩
  have hne {M M' : MarkedConstituent (C.pi k hk) (C.pi (k + 1) hk') (TermGroup C γ hk)}
      (hM : .inr M ∈ s) (hM' : .inr M' ∈ s) (hMM' : M ≠ M') :
      M.polymer ≠ M'.polymer := fun e ↦ hMM' (h.eq_of_polymer_eq hs hM hM' e)
  refine ⟨fun W hW W' hW' hWW' ↦ ?_, ⟨fun v hv ↦ ?_, fun v hv v' hv' hvv' ↦ ?_⟩, fun v hv ↦ ?_,
    fun v hv ↦ ?_, ⟨fun Y hY ↦ ?_, fun Y hY Y' hY' hYY' ↦ ?_⟩, fun Y hY ↦ ?_,
    fun P hP P' hP' hPP' ↦ ?_, fun P hP ↦ ?_, fun Y hY ↦ ?_, fun P hP P' hP' W hW hPW hP'W ↦ ?_,
    fun l hl ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_, fun l hl ↦ ?_, fun l hl l' hl' e ↦ ?_,
    fun o ho ↦ ?_, fun o ho ↦ ?_, fun o ho ↦ ?_, fun o ho o' ho' e ↦ ?_⟩
  · simp only [mem_coe, mem_ofConstituents_members] at hW hW'
    exact hs hW hW' fun e ↦ hWW' (Sum.inl_injective (Sum.inl_injective e))
  · exact (h.isValidConstituent_inl_inr (mem_ofConstituents_occurrences.1 hv)).1
  · simp only [mem_coe, mem_ofConstituents_occurrences] at hv hv'
    exact hs hv hv' fun e ↦ hvv' (Sum.inr_injective (Sum.inl_injective e))
  · exact (h.isValidConstituent_inl_inr (mem_ofConstituents_occurrences.1 hv)).2
  · obtain ⟨q, hq, W, hW, hqW⟩ :=
      h.carriersValid.exists_incompatible v (mem_ofConstituents_occurrences.1 hv)
    exact ⟨q, hq, W, mem_ofConstituents_members.2 hW, hqW⟩
  · obtain ⟨M, hM, hYM⟩ := mem_ofConstituents_components.1 hY
    exact (h.isMarked hM).isComponentFamily.1 Y hYM
  · obtain ⟨M, hM, hYM⟩ := mem_ofConstituents_components.1 hY
    obtain ⟨M', hM', hY'M'⟩ := mem_ofConstituents_components.1 hY'
    obtain rfl | hMM' := eq_or_ne M M'
    · exact (h.isMarked hM).isComponentFamily.2 hYM hY'M' hYY'
    · exact (h.isMarked hM).separated (h.isMarked hM') (by_contra fun hd ↦
        hMM' (TermConstituent.eq_of_not_disjoint_polymer hs hM hM' hd)) hYM hY'M'
  · obtain ⟨M, hM, hYM⟩ := mem_ofConstituents_components.1 hY
    exact (h.touchingValid.active M hM Y hYM).imp_right fun ⟨W, hW, hYW⟩ ↦
      ⟨W, mem_ofConstituents_members.2 hW, hYW⟩
  · obtain ⟨M, hM, rfl, -⟩ := hm hP
    obtain ⟨M', hM', rfl, -⟩ := hm hP'
    exact (hs hM hM' fun e ↦ hPP' (by rw [Sum.inr_injective e])).1
  · obtain ⟨M, hM, -, e⟩ := hm hP
    rw [e]
    exact h.isMarked hM
  · obtain ⟨M, hM, hYM⟩ := mem_ofConstituents_components.1 hY
    exact ⟨M.polymer, mem_ofConstituents_polymers.2 ⟨M, hM, rfl⟩,
      (h.isMarked hM).cover_subset hYM⟩
  · obtain ⟨M, hM, rfl, e⟩ := hm hP
    obtain ⟨M', hM', rfl, e'⟩ := hm hP'
    rw [e] at hPW
    rw [e'] at hP'W
    rw [mem_ofConstituents_members] at hW
    rw [h.touchingValid.eq_of_mem_touched M M' hM hM' W
      (h.touchingValid.mem_touched M hM W hW hPW) (h.touchingValid.mem_touched M' hM' W hW hP'W)]
  · obtain ⟨M, hM, e, hl⟩ := mem_ofConstituents_links.1 hl
    exact e ▸ (h.carriersValid.carriesValidly M hM).polymer_mem_of_mem_links _ hl
  · obtain ⟨M, hM, -, hl⟩ := mem_ofConstituents_links.1 hl
    intro P hP
    obtain ⟨M', hM', rfl⟩ := h.exists_mem_of_mem_links M hM _ hl P hP
    exact mem_ofConstituents_polymers.2 ⟨M', hM', rfl⟩
  · obtain ⟨M, hM, -, hl⟩ := mem_ofConstituents_links.1 hl
    exact h.isVac_of_mem_links hM hl
  · obtain ⟨M, hM, -, hl⟩ := mem_ofConstituents_links.1 hl
    exact (h.carriersValid.carriesValidly M hM).notSim_of_mem_links _ hl
  · obtain ⟨M, hM, e₁, h₁⟩ := mem_ofConstituents_links.1 hl
    obtain ⟨M', hM', e₂, h₂⟩ := mem_ofConstituents_links.1 hl'
    obtain rfl : M = M' := by
      by_contra hMM'
      exact disjoint_left.1 (hs hM hM' fun e ↦ hMM' (Sum.inr_injective e)).2.1 h₁ (e ▸ h₂)
    exact Prod.ext (e₁.symm.trans e₂) e
  · obtain ⟨M, hM, -, ho⟩ := mem_ofConstituents_vacuum.1 ho
    exact h.isVac_of_mem_vacuum hM ho
  · obtain ⟨M, hM, e, ho⟩ := mem_ofConstituents_vacuum.1 ho
    exact ⟨mem_ofConstituents_polymers.2 ⟨M, hM, e⟩,
      e ▸ (h.carriersValid.carriesValidly M hM).notSim_of_mem_vacuum _ ho⟩
  · obtain ⟨M, hM, -, ho⟩ := mem_ofConstituents_vacuum.1 ho
    obtain ⟨M₁, M₂, h₁, h₂, h₁₂, hZ₁, hZ₂⟩ := h.exists_ne_of_mem_vacuum M hM _ ho
    exact ⟨_, mem_ofConstituents_polymers.2 ⟨M₁, h₁, rfl⟩, _,
      mem_ofConstituents_polymers.2 ⟨M₂, h₂, rfl⟩, hne h₁ h₂ h₁₂, hZ₁, hZ₂⟩
  · obtain ⟨M, hM, e₁, h₁⟩ := mem_ofConstituents_vacuum.1 ho
    obtain ⟨M', hM', e₂, h₂⟩ := mem_ofConstituents_vacuum.1 ho'
    obtain rfl : M = M' := by
      by_contra hMM'
      exact disjoint_left.1 (hs hM hM' fun e ↦ hMM' (Sum.inr_injective e)).2.2 h₁ (e ▸ h₂)
    exact Prod.ext (e₁.symm.trans e₂) e

omit hs h

/-! ### The bijection `t ↦ 𝔉` and the regrouping -/

variable (Inc R IsOld IsVac) in
/-- **The valid terms are the valid sets of constituents** ([WL] `sec:groups-of-step`): a term goes
to its constituents (`toConstituents`), a set of constituents to its term (`ofConstituents`). -/
def constituentsEquiv :
    {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ≃
      {s : Finset (TermConstituent γ hk hk') //
        (s : Set _).Pairwise (TermConstituent.Admissible R) ∧
          TermConstituent.IsTerm Inc IsOld IsVac s} where
  toFun t := ⟨t.1.toConstituents, t.2.pairwise_admissible, t.2.isTerm⟩
  invFun s := ⟨ofConstituents γ hk hk' s.1, isValid_ofConstituents s.2.1 s.2.2⟩
  left_inv t := Subtype.ext (ofConstituents_toConstituents t.2)
  right_inv s := Subtype.ext (toConstituents_ofConstituents s.2.1 s.2.2)

@[simp] theorem coe_constituentsEquiv_apply
    (t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac}) :
    (constituentsEquiv Inc R IsOld IsVac t : Finset (TermConstituent γ hk hk')) =
      t.1.toConstituents :=
  rfl

@[simp] theorem coe_constituentsEquiv_symm_apply
    (s : {s : Finset (TermConstituent γ hk hk') //
      (s : Set _).Pairwise (TermConstituent.Admissible R) ∧
        TermConstituent.IsTerm Inc IsOld IsVac s}) :
    ((constituentsEquiv Inc R IsOld IsVac).symm s : PreGroupingTerm γ hk hk') =
      ofConstituents γ hk hk' s.1 :=
  rfl

variable [DecidableEq (TermConstituent γ hk hk')]

variable (Inc R IsOld IsVac) in
/-- **The bijection `t ↦ 𝔉` of [WL] `prop:regrouping`**: a valid term goes to the set of its
groups of the step `k + 1` (the merge classes of its constituents), which is a set of pairwise
compatible groups, and every such set is the set of the groups of exactly one term, the union of
their data. -/
noncomputable def groupsEquiv :
    {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ≃
      {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} :=
  (constituentsEquiv Inc R IsOld IsVac).trans
    (TermConstituent.groupFamilyEquiv TermConstituent.isLocalValidity_isTerm)

/-- The groups of a term are the merge classes of its constituents. -/
@[simp] theorem coe_groupsEquiv_apply
    (t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac}) :
    (groupsEquiv Inc R IsOld IsVac t : Finset (Finset (TermConstituent γ hk hk'))) =
      (t.1.toConstituents.mergeClasses
        (TermConstituent.mergeData (hk' := hk') Inc).merging).parts :=
  rfl

/-- The constituents of the term of a set of pairwise compatible groups are the union of their
constituents. -/
@[simp] theorem toConstituents_groupsEquiv_symm_apply
    (𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
      TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉}) :
    ((groupsEquiv Inc R IsOld IsVac).symm 𝔉 : PreGroupingTerm γ hk hk').toConstituents =
      𝔉.1.sup id :=
  congrArg Subtype.val ((constituentsEquiv Inc R IsOld IsVac).apply_symm_apply
    ((TermConstituent.groupFamilyEquiv TermConstituent.isLocalValidity_isTerm).symm 𝔉))

/-- **[WL] `prop:regrouping`, the rearrangement**: if the contributions `F` of the terms (a
function of their constituents) are summable over the valid terms, the sum over the finite sets `𝔉`
of pairwise compatible groups of the step `k + 1` of the contribution of the union of their
constituents converges, to the sum over the terms.  The term `𝔉 = ∅` is the term without
constituents.  It is the reindexing of a sum by the bijection `t ↦ 𝔉` (`groupsEquiv`), in any
topological additive monoid; [WL]'s hypothesis of absolute convergence enters through
`hasSum_regrouping_of_summable_norm`.  That the contribution of a term is the word `w_{k+1}(𝔉)` of
the insertions of its groups, and that the sum over the terms is `⟨F⟩` of `eq:pre-grouping`, are
the other steps of `eq:regrouped`. -/
theorem hasSum_regrouping {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    (F : Finset (TermConstituent γ hk hk') → E)
    (hF : Summable fun t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ↦
      F t.1.toConstituents) :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} ↦
          F (𝔉.1.sup id))
      (∑' t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac},
        F t.1.toConstituents) := by
  have h := ((groupsEquiv Inc R IsOld IsVac).symm.hasSum_iff
    (f := fun t ↦ F t.1.toConstituents)).2 hF.hasSum
  simpa only [Function.comp_def, toConstituents_groupsEquiv_symm_apply] using h

/-- **[WL] `prop:regrouping` under its hypothesis of absolute convergence**: [WL] assumes the
convergence of the products of the absolute values of the numerical factors and of the norms of
the tensors of the terms, which bounds the norms of their contributions; under the convergence of
these norms, in a complete normed group, the sum over the sets of pairwise compatible groups
converges to the sum over the terms. -/
theorem hasSum_regrouping_of_summable_norm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (F : Finset (TermConstituent γ hk hk') → E)
    (hF : Summable fun t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ↦
      ‖F t.1.toConstituents‖) :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} ↦
          F (𝔉.1.sup id))
      (∑' t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac},
        F t.1.toConstituents) :=
  hasSum_regrouping F hF.of_norm

/-- **[WL] `prop:regrouping` with the numerical factors distributed over the groups**: if the
factor `f` of the union of a set of pairwise compatible groups is the product of the factors of
the groups, and the products `f · h` are summable over the valid terms, the sum over the sets `𝔉`
of `∏_{𝒢 ∈ 𝔉} f 𝒢 · h (⋃ 𝔉)` converges to the sum over the terms of `f · h`. -/
theorem hasSum_regrouping_mul {K : Type*} [CommSemiring K] [TopologicalSpace K]
    (f h : Finset (TermConstituent γ hk hk') → K)
    (hf : ∀ 𝔉, TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉 →
      f (𝔉.sup id) = ∏ A ∈ 𝔉, f A)
    (hsum : Summable fun t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ↦
      f t.1.toConstituents * h t.1.toConstituents) :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} ↦
          (∏ A ∈ 𝔉.1, f A) * h (𝔉.1.sup id))
      (∑' t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac},
        f t.1.toConstituents * h t.1.toConstituents) := by
  convert hasSum_regrouping (fun s ↦ f s * h s) hsum using 2 with 𝔉
  rw [hf 𝔉.1 𝔉.2]

/-- **[WL] `prop:regrouping` with the numerical factors distributed over the groups, under its
hypothesis of absolute convergence** (`hasSum_regrouping_mul`). -/
theorem hasSum_regrouping_mul_of_summable_norm {K : Type*} [NormedCommRing K] [CompleteSpace K]
    (f h : Finset (TermConstituent γ hk hk') → K)
    (hf : ∀ 𝔉, TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉 →
      f (𝔉.sup id) = ∏ A ∈ 𝔉, f A)
    (hsum : Summable fun t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac} ↦
      ‖f t.1.toConstituents * h t.1.toConstituents‖) :
    HasSum (fun 𝔉 : {𝔉 : Finset (Finset (TermConstituent γ hk hk')) //
        TermConstituent.IsGroupFamily Inc R (TermConstituent.IsTerm Inc IsOld IsVac) 𝔉} ↦
          (∏ A ∈ 𝔉.1, f A) * h (𝔉.1.sup id))
      (∑' t : {t : PreGroupingTerm γ hk hk' // t.IsValid Inc R IsOld IsVac},
        f t.1.toConstituents * h t.1.toConstituents) :=
  hasSum_regrouping_mul f h hf hsum.of_norm

end PreGroupingTerm

end Step

end CoreLean.WilsonLoop
