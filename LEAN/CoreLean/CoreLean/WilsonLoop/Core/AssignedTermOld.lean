module

public import CoreLean.WilsonLoop.Core.AssignedTermEmpty
public import CoreLean.WilsonLoop.Core.LowerScaleDomains

/-!
# Assignment of the old effective action

Core, `def:term-pieces`, `def:left-behind`(K1), (K2), `cor:assigned-terms`.
The set whose linear size is paid for is distinguished from the reading set.
The identity at the background is before cancellation of the untouched empty
triples against the corresponding new terms.
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes CubeGrid Label Label.TermPieceChain

variable {N : ℕ} {C : CubeSystem} {n : ℕ}

namespace TermAction

variable {ℓ : Label C n} {Q : Type*} (T : TermAction N C Q)

/-- `X'` of the old term. Only the boundary family has extra reading cubes. -/
def assignedBase : ℓ.TermIdx → Finset (C.pi n ℓ.ord_le).Idx
  | .inr (.inr (.inr (.inr (.inr ⟨j, X⟩)))) =>
    (C.pi n ℓ.ord_le).meeting (C.scaleSet j.2 ℓ.ord_le X)
  | τ => T.pieceReadingSet τ

/-- `S_T` of the old term. -/
def assignedExtra (τ : ℓ.TermIdx) : Finset (C.pi n ℓ.ord_le).Idx :=
  T.pieceReadingSet τ \ T.assignedBase τ

theorem assignedBase_union_extra (τ : ℓ.TermIdx) :
    T.assignedBase τ ∪ T.assignedExtra τ = T.pieceReadingSet τ := by
  apply union_sdiff_of_subset
  match τ with
  | .inl _ | .inr (.inl _) | .inr (.inr (.inl _)) | .inr (.inr (.inr (.inl _)))
  | .inr (.inr (.inr (.inr (.inl _)))) => exact subset_rfl
  | .inr (.inr (.inr (.inr (.inr ⟨j, X⟩)))) =>
    intro c hc
    obtain ⟨x, hx, rfl⟩ := mem_meeting_iff_exists_cubeOf_eq.1 hc
    exact mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, mem_union_left _ hx, rfl⟩

/-- The set of every term counted by `outsideValue` is connected. -/
theorem isConn_assignedBase {τ : ℓ.TermIdx} (hτ : τ ∈ T.termIdx ℓ) :
    IsConn (T.assignedBase τ) := by
  have hs {j : ℕ} (hj : j ≤ n) (X : Finset (C.pi j (hj.trans ℓ.ord_le)).Idx)
      (h : X ∈ domains (C.pi j (hj.trans ℓ.ord_le)).num) :
      IsConn ((C.pi n ℓ.ord_le).meeting (C.scaleSet hj ℓ.ord_le X)) := by
    rcases hj.eq_or_lt with rfl | hlt
    · rw [CubeSystem.scaleSet, dite_eq_right (lt_irrefl _), meeting_unionSites]
      exact mem_domains.1 h
    rw [CubeSystem.scaleSet_of_lt hlt, meeting_unionSites]
    exact mem_domains.1 (CubeSystem.scaleDomain_mem_domains hlt _ h)
  match τ with
  | .inl ⟨j, b⟩ =>
    change IsConn ((C.pi n ℓ.ord_le).meeting ((C.pi n ℓ.ord_le).unionSites (ℓ.cellDomain (ℓ.succ_le_k j) b)))
    rw [meeting_unionSites]
    exact isConn_cellDomain
  | .inr (.inl ⟨j, z, X⟩) =>
    simp only [termIdx, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hτ
    exact hs j.2 X (filter_subset _ _ (singleDomains_subset j z hτ.2.2))
  | .inr (.inr (.inl ⟨j, z, X⟩)) =>
    simp only [termIdx, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hτ
    exact hs j.2 X (filter_subset _ _ hτ.2.2)
  | .inr (.inr (.inr (.inl ⟨j, z⟩))) =>
    exact hs j.2 _ (couplingDomain_mem_domains j z)
  | .inr (.inr (.inr (.inr (.inl ⟨j, X⟩)))) =>
    simp only [termIdx, inr_mem_disjSum, inl_mem_disjSum, mem_sigma] at hτ
    exact hs j.2 X (mem_filter.1 hτ.2).1
  | .inr (.inr (.inr (.inr (.inr ⟨j, X⟩)))) =>
    simp only [termIdx, inr_mem_disjSum, mem_sigma] at hτ
    exact hs j.2 X (mem_filter.1 hτ.2).1

end TermAction

namespace StepFrame

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  {Φ : StepFrame C G} {t : CoreTerm C G n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)} {L : DensityCouplings N C}
  {F : ScaleForms N C.size} {p : t.Pending} {hn : n ≤ Φ.D₀.toSeqDom.k}

/-- **The old sum in `TermAction.outsideValue`** distributed on connected domains.
The hypotheses on a chain are needed only for terms outside all bodies. -/
theorem sum_assigned_old_outside {r : ℝ} (hr : 1 < r)
    (A : t.label.TermIdx → TermPieceChain t.label G P 𝒳)
    (u : ∀ τ, (A τ).TermPiecePoint) (b : ∀ τ, (A τ).PieceReading)
    {U₃ U₂ U₀ : GField G C.size} {h : ScaleForms N C.size}
    (H : ∀ τ ∈ t.action.termIdx t.label, (∀ X ∈ 𝒳, ¬t.action.termSet τ ⊆ t.label.bodyDomain X 0) →
      (u τ).IsPieceChain (A τ).pieceStageSet r ∧ Φ.ReadsTermPiece t (u τ) (b τ) L F p τ hn (A τ).pieceStageSet r ∧
      (u τ).AtMembers U₃ U₂ U₀ ∧
      (∀ᶠ x in 𝓝 (0 : ℝ), ∃ V₃ V₂ V₀ : GField G C.size, ((b τ).member x).AtMembers V₃ V₂ V₀) ∧
      ((b τ).read ((A τ).pieceStages (fun _ ↦ ∅) 0) 1).gauge U₀.toConfig = 1 ∧
      ((b τ).read ((A τ).pieceStages (fun _ ↦ ∅) 0) 1).inputRotation = 1 ∧
      ((b τ).read ((A τ).pieceStages (fun _ ↦ ∅) 0) 1).boundary U₀.toConfig = h)
    (hg : ∀ τ ∈ t.action.termIdx t.label, (∀ X ∈ 𝒳, ¬t.action.termSet τ ⊆ t.label.bodyDomain X 0) →
      (A τ).D = t.action.pieceReadingSet τ ∧
      PieceGeometry (fun X : 𝒳 ↦ X.val) (t.label.pieceSources 𝒳)
        (t.action.assignedBase τ) (t.action.assignedExtra τ) (C.R n) ∧
      let S := (innerCubes (fun X : 𝒳 ↦ X.val))ᶜ.powerset
      ∀ a ∈ S, ∀ c ∈ S, ∀ d ∈ S, (u τ).PieceCompatible
        ((A τ).pieceStages (pieceTriple a c d) 3) r) :
    let S := (innerCubes (fun X : 𝒳 ↦ X.val))ᶜ.powerset
    let I := (t.action.termIdx t.label).filter fun τ ↦
      ∀ X ∈ 𝒳, ¬t.action.termSet τ ⊆ t.label.bodyDomain X 0
    (∑ τ ∈ I, t.action.termValue L (C.spacing 0) Φ.c.hG U₀.toConfig F p h τ) =
      ∑ Y ∈ domains (C.pi n t.label.ord_le).num, ∑ τ ∈ I, ∑ a ∈ S, ∑ c ∈ S, ∑ d ∈ S,
        (assignedShare (fun X : 𝒳 ↦ X.val) (t.label.pieceSources 𝒳)
          (t.action.assignedBase τ) (t.action.assignedExtra τ) (pieceTriple a c d) (C.R n) Y : ℂ) *
          Φ.termPiece t (u τ) (b τ) L F p τ a c d := by
  intro S I
  refine (sum_termPiece_outside hr A u b H).trans ?_
  symm
  rw [sum_comm]
  refine sum_congr rfl fun τ hτ ↦ ?_
  obtain ⟨hm, ho⟩ := mem_filter.1 hτ
  obtain ⟨hD, hgeom, hc⟩ := hg τ hm ho
  obtain ⟨hu, hT, _⟩ := H τ hm ho
  rw [sum_comm]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun c hcx ↦ ?_
  rw [sum_comm]
  exact sum_congr rfl fun d hd ↦ sum_assigned_termPiece hr (hu.mono (Set.singleton_subset_iff.2 ⟨pieceTriple a c d, 3, rfl⟩)) (hT.mono (Set.singleton_subset_iff.2 ⟨pieceTriple a c d, 3, rfl⟩)) (hc a ha c hcx d hd)
    (hD.trans (t.action.assignedBase_union_extra τ).symm) hgeom

/-- **The estimate for an old summand from the unexpanded term on the polydisc**.
This is the input for one triple in `norm_assignedRest_le`. -/
theorem norm_assigned_old_piece {A : TermPieceChain t.label G P 𝒳}
    {u : A.TermPiecePoint} {b : A.PieceReading} {τ : t.label.TermIdx}
    {a c d Y : Finset (C.pi n t.label.ord_le).Idx} {k₁ kT k M w : ℝ}
    (hM : 0 ≤ M) (hk : 0 ≤ k + 3) (hT : k + kappaC + 4 ≤ kT) (hw : 0 ≤ w)
    (h₁ : 420 * (k + 3) + 2 * w ≤ k₁ - 1) (hκ : 1 ≤ k₁)
    (H : u.IsPieceChain {A.pieceStages (pieceTriple a c d) 3} (Real.exp k₁)) (ht : Φ.ReadsTermPiece t u b L F p τ hn {A.pieceStages (pieceTriple a c d) 3} (Real.exp k₁))
    (hc : u.PieceCompatible (A.pieceStages (pieceTriple a c d) 3) (Real.exp k₁))
    (hD : A.D = t.action.pieceReadingSet τ)
    (hg : PieceGeometry (fun X : 𝒳 ↦ X.val) (t.label.pieceSources 𝒳)
      (t.action.assignedBase τ) (t.action.assignedExtra τ) (C.R n))
    (hσ : ∀ i < 3, Disjoint (pieceTriple a c d i) (innerCubes (fun X : 𝒳 ↦ X.val)))
    (hb : ∀ s ∈ ParamExp.admissibleParams (innerCubes (fun X : 𝒳 ↦ X.val))
      ![a, c, d] (Real.exp k₁), let D := A.pieceStages (pieceTriple a c d) 3
      Φ.ReadsOldTerms t hn A.readSites ((b.read D s).pieceRep (u.pieceThird D s)) →
      ‖Φ.termPieceFunction t u b L F p τ D s‖ ≤
        M * Real.exp (-kT * (C.pi n t.label.ord_le).linSize (t.action.assignedBase τ))) :
    let B := t.action.assignedBase τ
    let g := C.pi n t.label.ord_le
    let X := fun X : 𝒳 ↦ X.val
    let J := t.label.pieceSources 𝒳
    let σ := pieceTriple a c d
    ‖(assignedShare X J B (t.action.assignedExtra τ) σ (C.R n) Y : ℂ) *
        Φ.termPiece t u b L F p τ a c d‖ ≤
      M * g.assignedReserve B w (pieceCount (g := g) X J σ 3) *
        Real.exp (-(kappaC * g.linSize B)) * Real.exp (-(k + 3) * g.linSize Y) *
        (Real.exp (-w) ^ #a * Real.exp (-w) ^ #c * Real.exp (-w) ^ #d) :=
  norm_assignedShare_mul_le hM hk hT hw h₁ hg hσ
    (connected_indexDomain_of_termPiece (Real.one_lt_exp_iff.2 (zero_lt_one.trans_le hκ))
      H ht hc (hD.trans (t.action.assignedBase_union_extra τ).symm) hg)
    (norm_termPiece_le hκ H ht hc hb)

end StepFrame

end CoreLean.WilsonLoop

end
