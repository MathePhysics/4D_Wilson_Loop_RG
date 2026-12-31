module

public import CoreLean.WilsonLoop.Core.TermPieceChain

/-!
# Locality of the three configurations of a piece

Core, `lem:term-pieces`(ii). The two pairs may be given in different frames and their
second entries may be written in different divergence forms. Only the old data of the
components in the index domain enter.
-/

@[expose] public section

open Finset Metric Function
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Cubes Label ParamExp

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
  {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}

namespace Label.TermPieceChain

variable {A : TermPieceChain ℓ G P 𝒳}
  {u v : A.TermPiecePoint} {σ : ℕ → Finset (C.pi n ℓ.ord_le).Idx}
  {s : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ} {D : ℓ.ChainDomains}

/-- The pairs agree on `Y` and the fields in each component contained in `Y_ι` agree
(Core, `lem:term-pieces`(ii)). The inner continuation `U₂` is part of the component fields. -/
structure TermPiecePoint.AgreeOnPiece (u v : A.TermPiecePoint)
    (σ : ℕ → Finset (C.pi n ℓ.ord_le).Idx) : Prop where
  pair : PairFrame.SamePairOn G (C.spacing 0)
    ((C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 3).Y) u.F v.F
  fields : ∀ X (hX : X ∈ 𝒳), X ⊆ indexDomain (fun X : 𝒳 ↦ X.val) A.D σ 3 →
    (A.h𝒳 X hX).FieldsAgree A.hL (u.f X) (v.f X)
  inner : ∀ X ∈ 𝒳, X ⊆ indexDomain (fun X : 𝒳 ↦ X.val) A.D σ 3 →
    ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
      b ∉ bondsIn (ℓ.chainOuterRegion P.toOperationParams 𝒳) → u.inner b.1 b.2 = v.inner b.1 b.2

/-- The transition functions of the intermediate frames of one pair (Core,
`lem:second-entry`(i)). -/
structure TermPiecePoint.PieceFrameChange (u v : A.TermPiecePoint) (D : ℓ.ChainDomains)
    (s : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) : Prop where
  first : u.pieceFirst D s = v.pieceFirst D s → ∀ x ∈ (C.pi n ℓ.ord_le).unionSites D.Y₃,
    ((v.pieceFrames D s).first.gauge x)⁻¹ * (u.pieceFrames D s).first.gauge x ∈ G.carrier
  second : u.pieceSecond D s = v.pieceSecond D s → ∀ x ∈ (C.pi n ℓ.ord_le).unionSites D.Y₂,
    ((v.pieceFrames D s).second.gauge x)⁻¹ * (u.pieceFrames D s).second.gauge x ∈ G.carrier

namespace TermPiecePoint.AgreeOnPiece

variable (h : u.AgreeOnPiece v σ)

private theorem pieceComponent {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ (A.pieceStages σ 3).Y) :
    X ⊆ indexDomain (fun X : 𝒳 ↦ X.val) A.D σ 3 := by
  obtain ⟨x, hx⟩ := nonempty_of_mem_largeComponents (A.h𝒳 _ hX).mem_largeComponents
  exact pieceDomain_component_subset_indexDomain (A := A) (σ := σ) hX ⟨x, mem_inter.2 ⟨hx, hXY hx⟩⟩

include h

/-- The continuation of the old data agrees on the bonds used by the third link. -/
theorem pieceOldField {B : Finset (Site C.size)}
    (hB : B ⊆ (C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 3).Y)
    (i : ℕ) (hi : i ≤ C.k) (b : Fin 4 × Site (C.cellNum i)) (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hb' : b ∈ C.bondsMeeting i hi (ℓ.chainNbhd P.toOperationParams (ℓ.componentsIn 𝒳 B) 1)) :
    (A.centre.chainOf 𝒳 u.f).oldField i b.1 b.2 = (A.centre.chainOf 𝒳 v.f).oldField i b.1 b.2 := by
  rw [chainNbhd, Scales.bondsMeeting_biUnion] at hb'
  obtain ⟨X, hX, hbX⟩ := mem_biUnion.1 hb'
  obtain ⟨hX, hXY⟩ := mem_componentsIn.1 hX
  have hin := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hb
  have hsub := (A.h𝒳 X hX).oldNbhd_subset_componentInterior_two le_rfl
    (A.h𝒳 X hX).oldOrder_lt (by decide : 1 ≤ 8)
  have hbY := Scales.bondsMeeting_mono (hsub.trans (componentInterior_subset X)) hbX
  rw [BodyCentre.chainOf_oldField A.h𝒳 hX hin hbY, BodyCentre.chainOf_oldField A.h𝒳 hX hin hbY]
  exact (h.fields X hX (pieceComponent (A := A) (σ := σ) hX
    (CubeGrid.unionSites_subset_unionSites.1 (hXY.trans hB)))).old i hi b hb hbX

/-- The data of the label in a component use the pair there and its fields. -/
theorem pieceLabelData {B : Finset (Site C.size)}
    (hB : B ⊆ (C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 3).Y)
    {H₁ H₂ H₃ H₁' H₂' H₃' : Form1 N C.size}
    (X : Finset (C.pi n ℓ.ord_le).Idx) (hX : X ∈ ℓ.componentsIn 𝒳 B) :
    (A.h𝒳.pairArguments A.hL A.𝔫 A.R A.size A.centre u.F.pairConfig u.f H₁ H₂ H₃).labelData X =
    (A.h𝒳.pairArguments A.hL A.𝔫 A.R A.size A.centre v.F.pairConfig v.f H₁' H₂' H₃').labelData X := by
  obtain ⟨hX, hXY⟩ := mem_componentsIn.1 hX
  exact AreSmallOld.labelData_pairArguments_congr hX (h.pair.config.mono (hXY.trans hB))
    (h.fields X hX (pieceComponent (A := A) (σ := σ) hX
      (CubeGrid.unionSites_subset_unionSites.1 (hXY.trans hB))))

variable [ConnectedSpace G.carrier] {r : ℝ} (H : u.IsPieceChain {A.pieceStages σ 3} r) (H' : v.IsPieceChain {A.pieceStages σ 3} r)
  (hs : s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r)
  (ht : u.PieceFrameChange v (A.pieceStages σ 3) s)

include H H' hs

/-- The first configuration agrees. -/
theorem pieceFirst_congr :
    u.pieceFirst (A.pieceStages σ 3) s = v.pieceFirst (A.pieceStages σ 3) s := by
  have a := H.defined _ (Set.mem_singleton _) s hs
  have b := H'.defined _ (Set.mem_singleton _) s hs
  have hY := H.geometry.union_pieceDomain (σ := σ) 3
  have h₃ : (A.pieceStages σ 3).Y₃ ⊆ (A.pieceStages σ 3).Y :=
    pieceDomain_mono (by decide : 2 ≤ 3)
  have hH := AreSmallOld.firstField_eq_of_samePairOn H.pair.new hY
    (a.small 16 (.inl rfl)).first (b.small 1 (.inr rfl)).first (fun _ _ ↦ rfl)
    h.pair b.base_mem (a.small 16 (.inl rfl)).first_small (b.small 1 (.inr rfl)).first_small
  unfold pieceFirst AreSmallOld.domainFirstConfig
  refine AreSmallOld.firstConfig_congr (ℓ.isUnion_cells_unionSites _)
    (h.pair.config.mono (CubeGrid.unionSites_mono h₃)) (fun e he he' ↦ ?_)
    (fun e _ ↦ congrFun₂ hH e.1 e.2)
  obtain ⟨X, hX, heX⟩ := exists_mem_treatedBoxBonds (P := P) he'
  have hXY := hY.subset_of_mem_unionSites hX
    (Scales.mem_bondsWithin.1 ((A.h𝒳 X hX).treatedBoxBonds_subset_bondsWithin heX)).1
    (CubeGrid.unionSites_mono h₃ (Scales.mem_bondsWithin.1 he).1)
  exact AreSmallOld.boxField_pairArguments_congr hX
    (h.pair.config.mono (CubeGrid.unionSites_mono hXY)) heX

include ht

/-- The two frames of `c₃` represent the same pair, including its current. -/
theorem pieceFirst_samePair :
    PairFrame.SamePairOn G (C.spacing 0) ((C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 3).Y₃)
      (u.pieceFrames (A.pieceStages σ 3) s).first (v.pieceFrames (A.pieceStages σ 3) s).first := by
  have a := (H.defined _ (Set.mem_singleton _) s hs).frames
  have b := (H'.defined _ (Set.mem_singleton _) s hs).frames
  have hc := h.pieceFirst_congr H H' hs
  unfold pieceFirst at hc
  refine ⟨a.first_config.trans (EqOnBondsIn.trans ?_ b.first_config.symm), fun e he ↦
    (a.first_entry e he).trans (Eq.trans ?_ (b.first_entry e he).symm), ht.first hc⟩ <;> rw [hc]

/-- The second configuration agrees. -/
theorem pieceSecond_congr :
    u.pieceSecond (A.pieceStages σ 3) s = v.pieceSecond (A.pieceStages σ 3) s := by
  have a := H.defined _ (Set.mem_singleton _) s hs
  have b := H'.defined _ (Set.mem_singleton _) s hs
  have hY := H.geometry.union_pieceDomain (σ := σ) 3
  have h₃ : (A.pieceStages σ 3).Y₃ ⊆ (A.pieceStages σ 3).Y :=
    pieceDomain_mono (by decide : 2 ≤ 3)
  have h₂ : (A.pieceStages σ 3).Y₂ ⊆ (A.pieceStages σ 3).Y :=
    pieceDomain_mono (by decide : 1 ≤ 3)
  have hH := AreSmallOld.secondField_eq_of_samePairOn H.pair.outer
    (H.geometry.union_pieceDomain (σ := σ) 2) (a.small 16 (.inl rfl)).second
    (b.small 1 (.inr rfl)).second (fun _ _ ↦ rfl)
    (fun X hX hXY _ hb ↦ AreSmallOld.cutReference_pairArguments_congr hX
      (h.pair.config.mono (CubeGrid.unionSites_mono (hXY.trans h₃))) hb)
    (h.pair.config.mono (CubeGrid.unionSites_mono h₃)) (h.pieceFirst_samePair H H' hs ht)
    b.first_mem (a.small 16 (.inl rfl)).second_small (b.small 1 (.inr rfl)).second_small
  unfold pieceSecond AreSmallOld.domainSecondConfig
  refine AreSmallOld.secondConfig_congr (ℓ.isUnion_cells_unionSites _) ?_
    (h.pair.config.mono (CubeGrid.unionSites_mono h₂)) (fun e he he' ↦ ?_)
    (fun e _ ↦ congrFun₂ hH e.1 e.2)
  · rw [AreSmallOld.firstConfig_pairArguments, AreSmallOld.firstConfig_pairArguments]
    exact h.pieceFirst_congr H H' hs
  obtain ⟨X, hX, heX⟩ := exists_mem_treatedBoxBonds (P := P) he'
  have hXY := hY.subset_of_mem_unionSites hX
    (Scales.mem_bondsWithin.1 ((A.h𝒳 X hX).treatedBoxBonds_subset_bondsWithin heX)).1
    (CubeGrid.unionSites_mono h₂ (Scales.mem_bondsWithin.1 he).1)
  exact AreSmallOld.cutReference_pairArguments_congr hX
    (h.pair.config.mono (CubeGrid.unionSites_mono hXY)) heX

/-- The cut configurations and their currents agree on the bonds used in the third frame. -/
theorem pieceSecond_samePair :
    PairFrame.SamePairOn G (C.spacing 0) ((C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 3).Y₂)
      (u.pieceFrames (A.pieceStages σ 3) s).second (v.pieceFrames (A.pieceStages σ 3) s).second := by
  have a := (H.defined _ (Set.mem_singleton _) s hs).frames
  have b := (H'.defined _ (Set.mem_singleton _) s hs).frames
  have hc := h.pieceSecond_congr H H' hs ht
  have h₂ : (A.pieceStages σ 3).Y₂ ⊆ (A.pieceStages σ 3).Y :=
    pieceDomain_mono (by decide : 1 ≤ 3)
  have hcut : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 3).Y₂)
      (ℓ.cutPairConfig P.toOperationParams 𝒳 (u.pieceSecond (A.pieceStages σ 3) s) u.inner)
      (ℓ.cutPairConfig P.toOperationParams 𝒳 (v.pieceSecond (A.pieceStages σ 3) s) v.inner) := by
    rw [hc]
    exact A.h𝒳.eqOnBondsIn_cutPairConfig_congr A.𝔫.toBoundaryParams A.hL
      (H.geometry.union_pieceDomain (σ := σ) 1) fun X hX hXY ↦
        h.inner X hX (pieceComponent (A := A) (σ := σ) hX (hXY.trans h₂))
  refine ⟨a.second_config.trans (hcut.trans b.second_config.symm), fun e he ↦
    (a.second_entry e he).trans (Eq.trans ?_ (b.second_entry e he).symm), ht.second hc⟩
  unfold pieceSecond at hc hcut
  unfold cutPairEntry
  exact congrArg₂ (· + ·) (congrArg (_ • ·) (current_congr_of_eqOnBondsIn _
    A.𝔫.cubeTest.hG hcut he)) (by rw [hc])

/-- The field of the third configuration agrees on the sites of the second. -/
theorem pieceThirdField_congr {x : Site C.size}
    (hx : x ∈ (C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 3).Y₂) (μ : Fin 4) :
    A.h𝒳.domainThirdField A.hL A.𝔫 A.R A.size (A.pieceStages σ 3) A.centre A.E u.F u.f
        (pieceParameters (A.pieceStages σ 3) s) (u.pieceFrames (A.pieceStages σ 3) s) μ x =
      A.h𝒳.domainThirdField A.hL A.𝔫 A.R A.size (A.pieceStages σ 3) A.centre A.E v.F v.f
        (pieceParameters (A.pieceStages σ 3) s) (v.pieceFrames (A.pieceStages σ 3) s) μ x := by
  have a := (H.defined _ (Set.mem_singleton _) s hs).small 16 (.inl rfl)
  have b := H'.defined _ (Set.mem_singleton _) s hs
  have b' := b.small 1 (.inr rfl)
  have h₂ : (A.pieceStages σ 3).Y₂ ⊆ (A.pieceStages σ 3).Y :=
    pieceDomain_mono (by decide : 1 ≤ 3)
  have hB := CubeGrid.unionSites_mono (g := C.pi n ℓ.ord_le) h₂
  refine AreSmallOld.thirdField_apply_eq_on_subdomain H.pos H.pair.label A.𝔫.one_le_eMc
    (H.geometry.union_pieceDomain (σ := σ) 1) Subset.rfl a.third b'.third (fun _ _ _ ↦ rfl)
    (fun X hX hXY i hi e he heX ↦ ?_) (h.pieceSecond_samePair H H' hs ht)
    b.second_mem a.third_small b'.third_small hx μ
  exact A.h𝒳.pairLabelData_apply_congr (ℓ.isUnion_cells_unionSites _) (h.pair.config.mono hB)
    (h.pieceLabelData hB) (DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) he)
    (Scales.bondsWithin_mono ((componentInterior_subset X).trans (CubeGrid.unionSites_mono hXY)) heX)
    (h.pieceOldField hB i hi e he)

/-- **Locality of the third configuration** (Core, `lem:term-pieces`(ii)). The old field in
the centre need agree only at the bonds which meet the old neighbourhoods in `Y₁`. -/
theorem pieceThird_congr :
    u.pieceThird (A.pieceStages σ 3) s = v.pieceThird (A.pieceStages σ 3) s := by
  have h₁ : (A.pieceStages σ 3).Y₁ ⊆ (C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 3).Y₂ :=
    H.geometry.pieceStage_subset (σ := σ)
  have h₂ : (A.pieceStages σ 3).Y₂ ⊆ (A.pieceStages σ 3).Y :=
    pieceDomain_mono (by decide : 1 ≤ 3)
  have hB := h₁.trans (CubeGrid.unionSites_mono h₂)
  unfold pieceThird AreSmallOld.domainThirdConfig
  refine Eq.trans (AreSmallOld.thirdConfig_congr_oldField (Z := A.centre.chain)
    (h.pieceOldField hB)) ?_
  refine AreSmallOld.thirdConfig_congr H.geometry.cells ?_ (h.pair.config.mono hB)
    (h.pieceLabelData hB) fun e he ↦ h.pieceThirdField_congr H H' hs ht (h₁ (mem_bondsIn.1 he).1) e.1
  exact h.pieceSecond_congr H H' hs ht

end TermPiecePoint.AgreeOnPiece

end Label.TermPieceChain

end CoreLean.WilsonLoop

end

