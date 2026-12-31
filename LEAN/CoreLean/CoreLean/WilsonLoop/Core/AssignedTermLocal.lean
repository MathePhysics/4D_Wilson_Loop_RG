module

public import CoreLean.WilsonLoop.Core.AssignedTermShares
public import CoreLean.WilsonLoop.Core.TermPiece
public import CoreLean.WilsonLoop.Core.LocalTermsTheorem
public import CoreLean.WilsonLoop.Core.CollectedTerms
public import CoreLean.WilsonLoop.Core.BoundarySupport

/-!
# The domains carrying shares

Core, `cor:assigned-terms`(i), (ii). A nonzero coefficient supplies both the minimising
choices and connectivity. The components met in the construction can be found from the
domain of any linking. Only the extra part of the reading set needs a separate enlargement.
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label Label.TermPieceChain

namespace Cubes

variable {m : ℕ} [NeZero m] {κ : Type*} [Fintype κ]
  {X J : κ → Finset (Fin 4 → ZMod m)} {P S Y : Finset (Fin 4 → ZMod m)}
  {σ : ℕ → Finset (Fin 4 → ZMod m)} {R : ℕ}

omit [Fintype κ] in
/-- The short chains in the extra part join it to the set of the term. -/
theorem PieceGeometry.isConn_assignedReading (h : PieceGeometry X J P S R) :
    IsConn (P ∪ S) := by
  have reach : ∀ x ∈ P ∪ S, ∃ p ∈ P,
      (wallGraph (ZMod m)).ReachableIn (↑(P ∪ S) : Set (Fin 4 → ZMod m)) x p := by
    intro x hx
    rcases mem_union.1 hx with hp | hs
    · exact ⟨x, hp, .refl _⟩
    obtain ⟨p, hp, L, hl, hx', hp'⟩ := h.chain_extra x hs
    exact ⟨p, hp, (SimpleGraph.connected_induce_iff_reachableIn.1 hl.connected).2 x hx' p hp'
      |>.mono le_rfl hl.subset⟩
  refine SimpleGraph.connected_induce_iff_reachableIn.2
    ⟨h.isConn_term.nonempty.mono subset_union_left, fun x hx y hy ↦ ?_⟩
  obtain ⟨p, hp, hxp⟩ := reach x hx
  obtain ⟨q, hq, hyq⟩ := reach y hy
  have hpq := (SimpleGraph.connected_induce_iff_reachableIn.1 h.isConn_term).2 p hp q hq
  exact hxp.trans ((hpq.mono le_rfl (show P ⊆ P ∪ S from subset_union_left)).trans hyq.symm)

/-- Every parameter cube belongs to a member. This is independent of the chosen paths. -/
theorem subset_of_assignedPiece_ne_zero {N A D : Finset (Fin 4 → ZMod m)}
    (hy : assignedPiece N A P D σ R Y ≠ 0) :
    P ⊆ Y ∧ ∀ i < 3, σ i ⊆ Y := by
  obtain ⟨T, _, Λ, _, rfl⟩ := exists_of_assignedPiece_ne_zero hy
  refine ⟨SimpleGraph.subset_linkedUnion (mem_pieceMembers.2 (.inl rfl)), ?_⟩
  intro i hi c hc
  have h : c ∈ σ i ∪ assignedTriple T i := mem_union_left _ hc
  exact SimpleGraph.subset_linkedUnion (mem_pieceMembers.2 (.inr
    ⟨i, hi, mem_components.2 ⟨c, h, rfl⟩⟩)) (self_mem_component h)

/-- A nonempty triple forces a component in the last domain. -/
theorem PieceGeometry.exists_component_of_assignedShare (h : PieceGeometry X J P S R)
    (hy : assignedShare X J P S σ R Y ≠ 0) {i : ℕ} (hi : i < 3)
    (hne : (σ i).Nonempty) (hR : 1 ≤ R) :
    ∃ k, (X k ∩ pieceDomain X (P ∪ S) σ 3).Nonempty := by
  obtain ⟨T, ht, _, _, _⟩ := exists_of_assignedShare_ne_zero hy
  obtain ⟨c, hc⟩ := hne
  have hc' : c ∈ σ i ∪ T i := mem_union_left _ hc
  obtain ⟨d, hd, hd'⟩ := not_disjoint_iff.1
    (SimpleGraph.mem_touchingPart.1 ((ht i hi).joins hc)).2
  obtain ⟨k, e, he, hde⟩ := mem_besideSources.1 hd'
  have hdI : d ∈ enlargeIter 3 (X k) := by
    by_contra hn
    apply h.gap k e he d hn
    rcases hde with rfl | hde
    · exact near_refl _ _
    exact (touch_of_adj hde).symm.mono (by omega)
  have hmeet : (enlargeIter 3 (X k) ∩ enlarge (σ i)).Nonempty := by
    rcases mem_union.1 (SimpleGraph.mem_part_componentsIn.1 hd).2.1 with hσ | hT
    · exact ⟨d, mem_inter.2 ⟨hdI, subset_enlarge _ hσ⟩⟩
    exact (ht i hi).inter_enlarge_nonempty h.disjoint hT hdI
  refine ⟨k, ?_⟩
  have hm := nonempty_inter_pieceDomain_succ (D := P ∪ S) (σ := σ) (i := i) (k := k)
    (hmeet.mono (inter_subset_inter Subset.rfl (enlarge_mono subset_union_right)))
  exact hm.mono (inter_subset_inter Subset.rfl (pieceDomain_mono (show i + 1 ≤ 3 from hi)))

end Cubes

namespace StepFrame

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {P : ROperationParams} {Φ : StepFrame C G}

section Coefficients

variable [ConnectedSpace G.carrier] {t : CoreTerm C G n}
  {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
  {A : TermPieceChain t.label G P 𝒳} {u : A.TermPiecePoint} {b : A.PieceReading}
  {L : DensityCouplings N C} {F : ScaleForms N C.size} {p : t.Pending} {τ : t.label.TermIdx}
  {hn : n ≤ Φ.D₀.toSeqDom.k} {r : ℝ}
  {a c d B S : Finset (C.pi n t.label.ord_le).Idx}

/-- Connectivity of the index domain for the actual expansion (Core, `lem:term-pieces`). -/
theorem connected_indexDomain_of_termPiece (hr : 1 < r) (H : u.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} r)
    (hT : Φ.ReadsTermPiece t u b L F p τ hn {A.pieceStages (pieceTriple a c d) 3} r)
    (hc : u.PieceCompatible (A.pieceStages (pieceTriple a c d) 3) r)
    (hD : A.D = B ∪ S)
    (hg : PieceGeometry (fun X : 𝒳 ↦ X.val) (t.label.pieceSources 𝒳) B S (C.R n))
    (hz : Φ.termPiece t u b L F p τ a c d ≠ 0) :
    ((nearGraph (C.pi n t.label.ord_le).num 3).induce
      (indexDomain (fun X : 𝒳 ↦ X.val) (B ∪ S) (pieceTriple a c d) 3 :
        Set (C.pi n t.label.ord_le).Idx)).Connected := by
  rw [← hD]
  have hd : IsConn A.D := hD.symm ▸ hg.isConn_assignedReading
  refine connected_nearGraph_indexDomain hg.disjoint hd hg.isConn_component ?_
  intro i hi
  let j : Fin 3 := ⟨i, hi⟩
  obtain ⟨T, ht, hσ⟩ := termPiece_connections_of_ne_zero hr H hT hc hz j
  let σ := pieceTriple a c d
  have he : ![a, c, d] j = σ i := by
    change ![a, c, d] j = σ j
    generalize j = l
    fin_cases l <;> rfl
  rw [he] at hσ
  have htarg : A.pieceTarget σ j ⊆ enlarge (pieceDomain (fun X : 𝒳 ↦ X.val) A.D σ j) := by
    generalize j = l
    fin_cases l
    · exact subset_rfl
    · exact subset_enlarge _
    · exact subset_enlarge _
  refine ⟨T ∪ univ.biUnion (t.label.pieceSources 𝒳),
    union_subset ht pieceSources_subset_innerCubes, fun z hz' ↦ ?_⟩
  obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.1 (SimpleGraph.mem_touchingPart.1
    (mem_inter.1 (hσ hz')).2).2
  refine ⟨v, htarg hv', ?_⟩
  rw [← union_assoc]
  exact (SimpleGraph.mem_part_componentsIn.1 hv).2.2

/-- The shares of an old term at a fixed outer triple sum to its coefficient, including
when there are no linkings (Core, `cor:assigned-terms`(i)). -/
theorem sum_assigned_termPiece (hr : 1 < r) (H : u.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} r)
    (hT : Φ.ReadsTermPiece t u b L F p τ hn {A.pieceStages (pieceTriple a c d) 3} r)
    (hc : u.PieceCompatible (A.pieceStages (pieceTriple a c d) 3) r)
    (hD : A.D = B ∪ S)
    (hg : PieceGeometry (fun X : 𝒳 ↦ X.val) (t.label.pieceSources 𝒳) B S (C.R n)) :
    ∑ Y ∈ domains (C.pi n t.label.ord_le).num,
      (assignedShare (fun X : 𝒳 ↦ X.val) (t.label.pieceSources 𝒳) B S (pieceTriple a c d)
        (C.R n) Y : ℂ) * Φ.termPiece t u b L F p τ a c d = Φ.termPiece t u b L F p τ a c d := by
  by_cases hz : Φ.termPiece t u b L F p τ a c d = 0
  · simp [hz]
  rw [← sum_mul, ← Complex.ofReal_sum,
    hg.sum_assignedShare (connected_indexDomain_of_termPiece hr H hT hc hD hg hz)
      (exists_isMinimalJoin_of_termPiece hr H hT hc hz), Complex.ofReal_one, one_mul]

end Coefficients


section Domains

variable {t : FormedTerm C G n} {ρ : t.1.label.RChoice}
  {B S Y : Finset (C.pi n t.1.label.ord_le).Idx}
  {σ : ℕ → Finset (C.pi n t.1.label.ord_le).Idx}

open CubeGrid

/-- One layer of the coarse grid contains the enlargement by `R_n` fine cubes. -/
theorem assigned_componentNbhd {ℓ : Label C n} (X : Finset (C.pi n ℓ.ord_le).Idx) :
    (C.pi n ℓ.ord_le).unionSites (enlargeIter (C.R n) X) ⊆ ℓ.componentNbhd X 1 := by
  have hd := C.pi_side_dvd_r ℓ.ord_le
  have hR : C.R n ≤ (C.r n ℓ.ord_le).side / (C.pi n ℓ.ord_le).side := by
    rw [Nat.le_div_iff_mul_le (C.pi n ℓ.ord_le).side_pos, C.r_side, C.pi_side]
    exact le_of_eq (by ring)
  exact (unionSites_enlargeIter_subset_enlarge_cover hd hR X).trans
    (unionSites_mono (enlarge_mono (cover_subset_meeting hd subset_rfl)))

variable (hg : PieceGeometry (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated)
    B S (C.R n))
  (hR : 22 ≤ C.R n)
  (hy : assignedShare (fun X : ρ.treated ↦ X.val) (t.1.label.pieceSources ρ.treated)
    B S σ (C.R n) Y ≠ 0)

include hg hR hy
omit [NeZero N] in

/-- Every component of a piece is among the components read at its assigned domain. -/
theorem mem_nearTreated_of_assignedShare (X : ρ.treated)
    (hx : (X.val ∩ pieceDomain (fun X : ρ.treated ↦ X.val) (B ∪ S) σ 3).Nonempty) :
    X.val ∈ nearTreated ρ Y := by
  obtain ⟨T, _, Λ, _, rfl⟩ := exists_of_assignedShare_ne_zero hy
  have hi := hg.inter_linkedUnion_nonempty (T := T) le_rfl hR hx Λ
  obtain ⟨z, hz⟩ := unionSites_nonempty (g := C.pi n t.1.label.ord_le) |>.2 hi
  obtain ⟨ha, hb⟩ := mem_inter.1 (mem_unionSites.1 hz)
  exact mem_filter.2 ⟨X.property, not_disjoint_iff.2
    ⟨z, mem_unionSites.2 hb, assigned_componentNbhd (ℓ := t.1.label) X.val (mem_unionSites.2 ha)⟩⟩

omit [NeZero N] in
/-- The empty triple is counted only when it meets a component. A nonempty triple
already forces this condition. -/
theorem mem_restDomains_of_assignedShare
    (hzero : (∀ i < 3, σ i = ∅) → ∃ X : ρ.treated,
      (X.val ∩ pieceDomain (fun X : ρ.treated ↦ X.val) (B ∪ S) σ 3).Nonempty) :
    Y ∈ restDomains ρ := by
  have hm : ∃ X : ρ.treated,
      (X.val ∩ pieceDomain (fun X : ρ.treated ↦ X.val) (B ∪ S) σ 3).Nonempty := by
    by_cases hz : ∀ i < 3, σ i = ∅
    · exact hzero hz
    push Not at hz
    obtain ⟨i, hi, hn⟩ := hz
    exact hg.exists_component_of_assignedShare hy hi hn (by omega)
  obtain ⟨X, hx⟩ := hm
  refine mem_filter.2 ⟨mem_domains.2 ?_, X.val, mem_nearTreated_of_assignedShare hg hR hy X hx⟩
  obtain ⟨T, ht, Λ, hl, rfl⟩ := exists_of_assignedShare_ne_zero hy
  exact (hg.linkedUnion_spec ht hl).1

omit [NeZero N] in
/-- The three layers of the index domain are within the support of `𝖥°` up to the
three layers of the extra part. The latter is empty for non-boundary terms. -/
theorem assignedShare_support (k : ℕ) :
    let g := C.pi n t.1.label.ord_le
    g.unionSites (enlargeIter 3 (indexDomain (fun X : ρ.treated ↦ X.val) (B ∪ S) σ 3)) ⊆
      (restGeometry ρ).support 3 k Y ∪ g.unionSites (enlargeIter 3 S) := by
  intro g z hz
  obtain ⟨a, ha, haz⟩ := mem_enlargeIter.1 (mem_unionSites.1 hz)
  have hsub := subset_of_assignedPiece_ne_zero hy
  have hY (h : a ∈ Y) : z ∈ (restGeometry ρ).support 3 k Y :=
    mem_union_left _ (t.1.label.enlargeIter_subset_boundarySupport n t.1.label.ord_le 3 k Y
      (mem_unionSites.2 (mem_enlargeIter.2 ⟨a, h, haz⟩)))
  rcases mem_indexDomain.1 ha with h | ⟨i, hi, h⟩ | ⟨X, hx, h⟩
  · rcases mem_union.1 h with hb | hs
    · exact mem_union_left _ (hY (hsub.1 hb))
    exact mem_union_right _ (mem_unionSites.2 (mem_enlargeIter.2 ⟨a, hs, haz⟩))
  · exact mem_union_left _ (hY (hsub.2 i hi h))
  · refine mem_union_left _ (mem_union_right _ (mem_biUnion.2
      ⟨X.val, mem_nearTreated_of_assignedShare hg hR hy X hx, ?_⟩))
    have hz' : z ∈ g.unionSites (enlargeIter (3 + 3) X.val) := by
      rw [← enlargeIter_enlargeIter]
      exact mem_unionSites.2 (mem_enlargeIter.2 ⟨a, h, haz⟩)
    exact componentNbhd_two_subset_bodyDomain ((enlargeSites_mono_left _ (by decide : 1 ≤ 2) _)
      (assigned_componentNbhd (ℓ := t.1.label) X.val (unionSites_mono (enlargeIter_mono_left (by omega) _) hz')))

omit hg hR hy in
/-- The range and relic parts specified in the proof of `cor:assigned-terms`(ii) fit
in the old label's boundary support after three more layers. -/
theorem assignedExtra_subset {ℓ : Label C n} {B S Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hB : B ⊆ Y)
    (hs : ∀ a ∈ S, a ∈ ℓ.largeLayers n ℓ.ord_le (C.R n / 8 + 1) (enlargeIter 3 B) ∨
      ∃ q ∈ ℓ.nearRelics n ((C.pi n ℓ.ord_le).unionSites (enlargeIter 3 B)),
        a ∈ enlargeIter 3 (C.relicCubes n ℓ.ord_le q)) :
    (C.pi n ℓ.ord_le).unionSites (enlargeIter 3 S) ⊆
      ℓ.boundarySupport n ℓ.ord_le 3 (C.R n / 8 + 4) Y := by
  intro z hz
  obtain ⟨a, ha, haz⟩ := mem_enlargeIter.1 (mem_unionSites.1 hz)
  refine (ℓ.mem_boundarySupport).2 (.inr ?_)
  rcases hs a ha with h | ⟨q, hq, ha'⟩
  · obtain ⟨b, hb, hba⟩ := mem_enlargeIter.1 h
    obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
    exact .inl (mem_unionSites.2 (mem_enlargeIter.2 ⟨b, mem_inter.2
      ⟨enlargeIter_mono hB 3 hb₁, enlargeIter_mono_left (by omega) _ hb₂⟩, hba.trans haz⟩))
  · obtain ⟨h₁, h₂, h₃⟩ := (ℓ.mem_nearRelics).1 hq
    refine .inr ⟨q, (ℓ.mem_nearRelics).2 ⟨h₁, h₂, fun h ↦ h₃
      (h.mono le_rfl (unionSites_mono (enlargeIter_mono hB 3)) subset_rfl)⟩, ?_⟩
    rw [← enlargeIter_enlargeIter]
    exact mem_unionSites.2 (mem_enlargeIter.2 ⟨a, ha', haz⟩)


omit [NeZero N] in
/-- The components contained in the index domain also meet the last domain. -/
theorem assignedShare_fields (X : ρ.treated)
    (hx : X.val ⊆ indexDomain (fun X : ρ.treated ↦ X.val) (B ∪ S) σ 3) :
    X.val ∈ nearTreated ρ Y := by
  obtain ⟨x, hx'⟩ := (hg.isConn_component X).nonempty
  apply mem_nearTreated_of_assignedShare hg hR hy
  rcases mem_indexDomain.1 (hx hx') with h | ⟨i, hi, h⟩ | ⟨X', hm, h⟩
  · exact ⟨x, mem_inter.2 ⟨hx', pieceDomain_mono (Nat.zero_le 3) (subset_pieceBase h)⟩⟩
  · have hm : x ∈ pieceDomain (fun X : ρ.treated ↦ X.val) (B ∪ S) σ (i + 1) :=
      mem_union_left _ (subset_enlarge _ (mem_union_right _ h))
    exact ⟨x, mem_inter.2 ⟨hx', pieceDomain_mono (show i + 1 ≤ 3 from hi) hm⟩⟩
  · have he : X = X' := by
      by_contra hn
      exact hg.separated hn _ (subset_enlargeIter 3 _ hx') x h (near_refl _ _)
    exact he.symm ▸ hm

/-- Locality in the variables of the assigned domain, for readings which have the same values where the
third configurations agree; the real pairs from which the values are continued agree in the same sense. The inner continuation belongs to the data of its component. -/
theorem assignedShare_termPiece_congr [ConnectedSpace G.carrier]
    {A : TermPieceChain t.1.label G P ρ.treated} {u v : A.TermPiecePoint}
    {b b' : A.PieceReading} {L : DensityCouplings N C}
    {F : ScaleForms N C.size} {p : t.1.Pending} {τ : t.1.label.TermIdx}
    {hn : n ≤ Φ.D₀.toSeqDom.k} {r : ℝ}
    {a c d : Finset (C.pi n t.1.label.ord_le).Idx} (he : σ = pieceTriple a c d)
    (hD : A.D = B ∪ S) (hr : 1 < r) (H : u.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} r) (H' : v.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} r)
    (hT : Φ.ReadsTermPiece t.1 u b L F p τ hn {A.pieceStages (pieceTriple a c d) 3} r)
    (hT' : Φ.ReadsTermPiece t.1 v b' L F p τ hn {A.pieceStages (pieceTriple a c d) 3} r) (hv : Φ.PieceValuesAgree t.1 u b L F p τ v b' {A.pieceStages (pieceTriple a c d) 3} r)
    (ht : ∀ s ∈ ParamExp.admissibleParams (innerCubes (fun X : ρ.treated ↦ X.val)) ![a, c, d] r,
      u.PieceFrameChange v (A.pieceStages σ 3) s)
    (k : ℕ) (hpair : PairFrame.SamePairOn G (C.spacing 0)
      ((restGeometry ρ).support 3 k Y ∪ (C.pi n t.1.label.ord_le).unionSites (enlargeIter 3 S))
      u.F v.F)
    (hf : ∀ X (hX : X ∈ ρ.treated), X ∈ nearTreated ρ Y →
      (A.h𝒳 X hX).FieldsAgree A.hL (u.f X) (v.f X))
    (hi : ∀ X ∈ nearTreated ρ Y, ∀ b ∈ bondsIn ((C.pi n t.1.label.ord_le).unionSites X),
      b ∉ bondsIn (t.1.label.chainOuterRegion P.toOperationParams ρ.treated) →
        u.inner b.1 b.2 = v.inner b.1 b.2)
    (hm : ∀ᶠ x in 𝓝 (0 : ℝ), (b.member x).AgreeOnPiece (b'.member x) (pieceTriple a c d) ∧
      ∀ s ∈ ParamExp.admissibleParams (innerCubes (fun X : ρ.treated ↦ X.val)) ![a, c, d] r,
        (b.member x).PieceFrameChange (b'.member x) (A.pieceStages (pieceTriple a c d) 3) s) :
    Φ.termPiece t.1 u b L F p τ a c d = Φ.termPiece t.1 v b' L F p τ a c d := by
  subst σ
  refine termPiece_congr hr H H' hT hT' hv ⟨hpair.mono ?_, ?_, ?_⟩ ht hm
  · refine (unionSites_mono (H.geometry.pieceDomains_subset _).2.2.2.2).trans ?_
    rw [hD]
    exact assignedShare_support hg hR hy k
  · intro X hX hx
    rw [hD] at hx
    exact hf X hX (assignedShare_fields hg hR hy ⟨X, hX⟩ hx)
  · intro X hX hx
    rw [hD] at hx
    exact hi X (assignedShare_fields hg hR hy ⟨X, hX⟩ hx)

end Domains

end StepFrame

end CoreLean.WilsonLoop

end
