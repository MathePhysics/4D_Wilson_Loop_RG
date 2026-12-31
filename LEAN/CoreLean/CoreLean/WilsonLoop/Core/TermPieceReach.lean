module

public import CoreLean.WilsonLoop.Core.TermPieceChain
public import CoreLean.WilsonLoop.Core.TermPieceField

/-!
# Which parameters reach a term

Core, `def:term-pieces` and `lem:term-pieces`(ii). The sources and the centres of the fields
lie in the sets `J_X`. In each expansion the minimiser reads the field only on the preceding
domain. Restricting the parameters preserves that configuration and hence all subsequent ones.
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

open Blocks Lattices SequenceIndex
open scoped Label

namespace Label

/-- The cubes meeting the contraction of the component by one layer of the coarse grid
(Core, `def:term-pieces`). -/
def pieceSources (ℓ : Label C n) (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx))
    (X : 𝒳) : Finset (C.pi n ℓ.ord_le).Idx :=
  (C.pi n ℓ.ord_le).meeting (ℓ.componentInterior X.val)

theorem pieceSources_subset (X : 𝒳) : ℓ.pieceSources 𝒳 X ⊆ X.val := by
  intro i hi
  obtain ⟨x, hx, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hi
  exact CubeGrid.mem_unionSites.1 (componentInterior_subset _ hx)

theorem pieceSources_subset_innerCubes :
    univ.biUnion (ℓ.pieceSources 𝒳) ⊆ innerCubes (fun X : 𝒳 ↦ X.val) := by
  intro i hi
  obtain ⟨X, _, hi⟩ := mem_biUnion.1 hi
  exact mem_innerCubes.2 ⟨X, subset_enlargeIter 3 _ (pieceSources_subset X hi)⟩

private theorem mem_pieceSources {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
    {x : Site C.size} (hx : x ∈ ℓ.componentInterior X) :
    x ∈ (C.pi n ℓ.ord_le).unionSites (univ.biUnion (ℓ.pieceSources 𝒳)) :=
  CubeGrid.mem_unionSites.2 (mem_biUnion.2 ⟨⟨X, hX⟩, mem_univ _,
    CubeGrid.mem_meeting_iff_exists_cubeOf_eq.2 ⟨x, hx, rfl⟩⟩)

/-- The centres lie in the sets of the sources. -/
theorem labelFieldCentre_subset_pieceSources {Y : Finset (C.pi n ℓ.ord_le).Idx} :
    ℓ.labelFieldCentre 𝒳 Y ⊆ univ.biUnion (ℓ.pieceSources 𝒳) := by
  intro i hi
  obtain ⟨X, hX, hi⟩ := mem_biUnion.1 (mem_inter.1 hi).2
  obtain ⟨y, hy, rfl⟩ := CubeGrid.mem_meeting_iff_exists_cubeOf_eq.1 hi
  obtain ⟨x, hx, hxy⟩ := mem_siteNbhd.1 hy
  rw [dinf_comm] at hxy
  exact CubeGrid.mem_unionSites.1 (mem_pieceSources hX (mem_componentInterior_of_dinf_le hx
    (hxy.trans ((Nat.one_le_pow _ _ C.L_pos).trans (C.pow_le_M_mul_R_mul_pow n)))))

namespace TermPieceChain

variable {A : TermPieceChain ℓ G P 𝒳} {u : A.TermPiecePoint}
  {D : ℓ.ChainDomains} {S Q : Finset (C.pi n ℓ.ord_le).Idx}
  {x y z : (C.pi n ℓ.ord_le).Idx → ℂ}

private theorem pieceSource_box {e R : ℕ} {he : e ≤ C.mT} [NeZero R]
    {Δ : DomainSeq C.toScales e he R} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hΔ : Δ.Ω (n + 1) = ∅) {c : LBond Δ.toSeqDom}
    (hc : ∃ X ∈ 𝒳, (c.1.2.2, Δ.lbondSite c) ∈ C.bondsMeeting c.scale c.2.1
      (ℓ.treatedBox P.toOperationParams X)) :
    (C.cells c.scale c.2.1).centre (Δ.lbondSite c) ∈
      (C.pi n ℓ.ord_le).unionSites (univ.biUnion (ℓ.pieceSources 𝒳)) := by
  obtain ⟨X, hX, hb⟩ := hc
  have hin := DomainSeq.le_of_mem_layerBonds hΔ (Δ.mem_layerBonds_lbondSite c)
  refine mem_pieceSources hX ?_
  obtain hb | hb := Scales.mem_bondsMeeting.1 hb
  · exact (h𝒳 X hX).treatedBox_subset_componentInterior (by decide) hb
  refine mem_componentInterior_of_dinf_le ((h𝒳 X hX).treatedBox_subset_componentInterior_two hb) ?_
  rw [dinf_comm]
  exact ((C.cells c.scale c.2.1).dinf_centre_add_unit_le _ _).trans
    ((Nat.pow_le_pow_right C.L_pos hin).trans (C.pow_le_M_mul_R_mul_pow n))

variable (hκ : 0 < A.κ)

include hκ

/-- Deleting components in the last expansion preserves `c₃`. -/
theorem TermPiecePoint.pieceFirst_mask
    (h : IsPieceMask S (univ.biUnion (ℓ.pieceSources 𝒳)) D.Y₃ Q) (hz : ∀ i ∉ S, z i = 0)
    (hs : u.IsPieceFrame D ![x, y, z]) (ht : u.IsPieceFrame D ![x, y, Q.piecewise z 0]) :
    u.pieceFirst D ![x, y, z] = u.pieceFirst D ![x, y, Q.piecewise z 0] := by
  have a := hs.small 16 (.inl rfl)
  have b := ht.small 1 (.inr rfl)
  unfold pieceFirst AreSmallOld.domainFirstConfig
  refine AreSmallOld.firstConfig_congr (ℓ.isUnion_cells_unionSites _) (fun _ _ ↦ rfl)
    (fun _ _ _ ↦ rfl) fun e he ↦ ?_
  refine DomainSeq.paramCubeField_pieceMask hκ h
    (A.h𝒳.chainFieldCentre_subset.trans labelFieldCentre_subset_pieceSources) hz
    a.first b.first (fun c hc ↦ ?_) (mem_bondsIn.1 he).1 a.first_small b.first_small e.1
  refine pieceSource_box (P := P) (Δ := newWalkSeq[A.h𝒳, A.hL, A.E.eW_le_eM])
    A.h𝒳 (AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := A.h𝒳) (hL := A.hL)) (c := c)
    (exists_mem_bondsMeeting_treatedBox ?_)
  exact by_contra fun h' ↦ hc (AreSmallOld.firstFieldRows_eq_zero h')

/-- Deleting components in the middle expansion preserves `c₂`. -/
theorem TermPiecePoint.pieceSecond_mask
    (h : IsPieceMask S (univ.biUnion (ℓ.pieceSources 𝒳)) D.Y₂ Q) (hy : ∀ i ∉ S, y i = 0)
    (hs : u.IsPieceFrame D ![x, y, z]) (ht : u.IsPieceFrame D ![x, Q.piecewise y 0, z]) :
    u.pieceSecond D ![x, y, z] = u.pieceSecond D ![x, Q.piecewise y 0, z] := by
  have a := hs.small 16 (.inl rfl)
  have b := ht.small 1 (.inr rfl)
  unfold pieceSecond AreSmallOld.domainSecondConfig
  refine AreSmallOld.secondConfig_congr_domain (ℓ.isUnion_cells_unionSites _) ?_
    (AreSmallOld.pairArguments_eq_fields ..).1 (AreSmallOld.pairArguments_eq_fields ..).2.1
    fun e he ↦ ?_
  · rw [AreSmallOld.firstConfig_pairArguments, AreSmallOld.firstConfig_pairArguments]
    simp only [AreSmallOld.domainFirstField, pieceParameters, Matrix.cons_val_two]
    exact fun _ _ ↦ rfl
  refine DomainSeq.paramCubeField_pieceMask hκ h
    (A.h𝒳.chainFieldCentre_subset.trans labelFieldCentre_subset_pieceSources) hy
    a.second b.second (fun c hc ↦ ?_) (mem_bondsIn.1 he).1 a.second_small b.second_small e.1
  exact pieceSource_box (P := P) (Δ := outerWalkSeq[A.h𝒳, A.hL, A.𝔫.toBoundaryParams, A.E.eW_le])
    A.h𝒳 (A.h𝒳.isSourceRegion_outerWalkSeq A.hL A.𝔫.toBoundaryParams A.E.eW_le).Ω_succ
    (c := c) (AreSmallOld.exists_mem_bondsMeeting_of_secondFieldRows_ne_zero hc)

/-- Deleting components in the first expansion preserves `c₁`. -/
theorem TermPiecePoint.pieceThird_mask (h₁ : D.Y₁ = A.Y₁) (hg : A.IsPieceGeometry)
    (h : IsPieceMask S (univ.biUnion (ℓ.pieceSources 𝒳))
      (enlarge (pieceBase (fun X : 𝒳 ↦ X.val) A.D)) Q)
    (hx : ∀ i ∉ S, x i = 0)
    (hs : u.IsPieceFrame D ![x, y, z]) (ht : u.IsPieceFrame D ![Q.piecewise x 0, y, z]) :
    u.pieceThird D ![x, y, z] = u.pieceThird D ![Q.piecewise x 0, y, z] := by
  have a := hs.small 16 (.inl rfl)
  have b := ht.small 1 (.inr rfl)
  unfold pieceThird AreSmallOld.domainThirdConfig
  refine AreSmallOld.thirdConfig_congr_domain (h₁.symm ▸ hg.cells) ?_
    (AreSmallOld.pairArguments_eq_fields ..).1 (AreSmallOld.pairArguments_eq_fields ..).2.2 fun e he ↦ ?_
  · rw [AreSmallOld.secondConfig_pairArguments, AreSmallOld.secondConfig_pairArguments]
    simp only [AreSmallOld.domainFirstField, AreSmallOld.domainSecondField, pieceFrames,
      pieceParameters, Matrix.cons_val_two, Matrix.cons_val_one]
    exact fun _ _ ↦ rfl
  have he' := (mem_bondsIn.1 he).1
  rw [h₁] at he'
  refine DomainSeq.paramCubeSourceField_pieceMask hκ h labelFieldCentre_subset_pieceSources hx
    a.third b.third (fun c hc ↦ ?_) (hg.subset he') (fun μ w hw ↦ ?_) a.third_small b.third_small e.1
  · unfold thirdFieldRows DomainSeq.cutRows at hc
    split_ifs at hc with hrow
    · obtain ⟨X, hX, hX'⟩ := mem_biUnion.1 hrow
      exact mem_pieceSources hX (Scales.mem_bondsWithin.1 hX').1
    exact (hc rfl).elim
  · refine CubeGrid.mem_unionSites.2 (labelFieldCentre_subset_pieceSources (Y := univ) ?_)
    exact by_contra fun h' ↦ hw (AreSmallOld.pairSource_apply_eq_zero_of_notMem
      isChainCut_chainCutoff A.𝔫.one_le_eMc (mem_univ _) h' μ)

omit hκ

variable {r : ℝ} {σ : ℕ → Finset (C.pi n ℓ.ord_le).Idx}
  {s t : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ}

/-- The domains on which the three configurations read their fields. At the first stage
we use the cubes covering the enlargement on the finer grid. -/
def pieceTarget (A : TermPieceChain ℓ G P 𝒳) (σ : ℕ → Finset (C.pi n ℓ.ord_le).Idx) :
    Fin 3 → Finset (C.pi n ℓ.ord_le).Idx :=
  ![enlarge (pieceBase (fun X : 𝒳 ↦ X.val) A.D), (A.pieceStages σ 3).Y₂, (A.pieceStages σ 3).Y₃]

namespace TermPiecePoint.IsPieceChain

variable [ConnectedSpace G.carrier] (H : u.IsPieceChain {A.pieceStages σ 3} r)
  (hc : u.PieceCompatible {A.pieceStages σ 3} r)
  (hs : s ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r)
  (ht : t ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r)
  (hsr : ∀ j i, (s j i).im = 0) (htr : ∀ j i, (t j i).im = 0)

include H hc hs ht hsr htr

/-- Propagation of equality of the first configurations through the second link. -/
theorem pieceSecond_of_first (hy : s 1 = t 1)
    (he : u.pieceFirst (A.pieceStages σ 3) s = u.pieceFirst (A.pieceStages σ 3) t) :
    u.pieceSecond (A.pieceStages σ 3) s = u.pieceSecond (A.pieceStages σ 3) t := by
  have a := H.defined _ (Set.mem_singleton _) s hs
  have b := H.defined _ (Set.mem_singleton _) t ht
  have h : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 3).Y₃)
      (u.pieceFirst (A.pieceStages σ 3) s) (u.pieceFirst (A.pieceStages σ 3) t) := by rw [he]
  exact AreSmallOld.domainSecondConfig_eq H.pos H.pair.outer rfl
    (pieceDomain_mono (by decide : 1 ≤ 2)) Subset.rfl (H.geometry.union_pieceDomain (σ := σ) 2)
    a.frames b.frames (a.small 16 (.inl rfl)) (b.small 1 (.inr rfl))
    (fun _ _ _ ↦ by simp only [pieceParameters, hy]) ((hc _ (Set.mem_singleton _) _ (Set.mem_singleton _) Subset.rfl Subset.rfl s hs t ht hsr htr).first h) b.first_mem h

/-- Propagation of equality of the second configurations through the third link. -/
theorem pieceThird_of_second (hx : s 0 = t 0)
    (he : u.pieceSecond (A.pieceStages σ 3) s = u.pieceSecond (A.pieceStages σ 3) t) :
    u.pieceThird (A.pieceStages σ 3) s = u.pieceThird (A.pieceStages σ 3) t := by
  have a := H.defined _ (Set.mem_singleton _) s hs
  have b := H.defined _ (Set.mem_singleton _) t ht
  have h : EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites (A.pieceStages σ 3).Y₂)
      (u.pieceSecond (A.pieceStages σ 3) s) (u.pieceSecond (A.pieceStages σ 3) t) := by rw [he]
  exact AreSmallOld.domainThirdConfig_eq H.pos H.pair.label A.𝔫.one_le_eMc rfl
    (H.geometry.pieceStage_subset (σ := σ)) Subset.rfl H.geometry.cells
    (H.geometry.union_pieceDomain (σ := σ) 1) a.frames b.frames (a.small 16 (.inl rfl))
    (b.small 1 (.inr rfl)) (fun _ _ _ ↦ by simp only [pieceParameters, hx])
    ((hc _ (Set.mem_singleton _) _ (Set.mem_singleton _) Subset.rfl Subset.rfl s hs t ht hsr htr).second h) b.second_mem (fun _ _ ↦ rfl) h

omit hs ht hsr htr

/-- A restriction of the parameters in one field leaves the third configuration unchanged
when the discarded components miss its sources or its reading domain. -/
theorem pieceThird_update (j : Fin 3)
    (h : IsPieceMask S (univ.biUnion (ℓ.pieceSources 𝒳)) (A.pieceTarget σ j) Q)
    (hx : ∀ i ∉ S, x i = 0)
    (h₁ : update s j x ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r)
    (h₂ : update s j (Q.piecewise x 0) ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r)
    (r₁ : ∀ l i, (update s j x l i).im = 0) (r₂ : ∀ l i, (update s j (Q.piecewise x 0) l i).im = 0) :
    u.pieceThird (A.pieceStages σ 3) (update s j x) =
      u.pieceThird (A.pieceStages σ 3) (update s j (Q.piecewise x 0)) := by
  have a := H.defined _ (Set.mem_singleton _)
  obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by fin_cases j <;> decide
  · have e : ∀ p, update s 0 p = ![p, s 1, s 2] := by
      intro p
      funext i
      fin_cases i <;> rfl
    rw [e] at h₁ h₂ r₁ r₂
    rw [e, e]
    exact pieceThird_mask H.pos rfl H.geometry h hx (a _ h₁) (a _ h₂)
  · have e : ∀ p, update s 1 p = ![s 0, p, s 2] := by
      intro p
      funext i
      fin_cases i <;> rfl
    rw [e] at h₁ h₂ r₁ r₂
    rw [e, e]
    exact H.pieceThird_of_second hc h₁ h₂ r₁ r₂ rfl
      (pieceSecond_mask H.pos h hx (a _ h₁) (a _ h₂))
  · have e : ∀ p, update s 2 p = ![s 0, s 1, p] := by
      intro p
      funext i
      fin_cases i <;> rfl
    rw [e] at h₁ h₂ r₁ r₂
    rw [e, e]
    exact H.pieceThird_of_second hc h₁ h₂ r₁ r₂ rfl (H.pieceSecond_of_first hc h₁ h₂ r₁ r₂ rfl
      (pieceFirst_mask H.pos h hx (a _ h₁) (a _ h₂)))

include hs hsr in
/-- **Dependence on the active components** (Core, `lem:term-pieces`(ii), (iii)): at real parameters, the parameters of one expansion which vanish off `M` enter the third configuration on `ρ(M)` only. -/
theorem pieceThird_reached (j : Fin 3) {ρ : Finset (C.pi n ℓ.ord_le).Idx → Finset (C.pi n ℓ.ord_le).Idx}
    (hρ : ∀ M, IsPieceMask M (univ.biUnion (ℓ.pieceSources 𝒳)) (A.pieceTarget σ j) (ρ M)) {M : Finset (C.pi n ℓ.ord_le).Idx} {p : (C.pi n ℓ.ord_le).Idx → ℂ}
    (hp : ∀ i, ‖p i‖ < r) (hp₀ : ∀ i ∉ M, p i = 0) (hpr : ∀ i, (p i).im = 0) :
    u.pieceThird (A.pieceStages σ 3) (update s j p) = u.pieceThird (A.pieceStages σ 3) (update s j ((ρ M).piecewise p 0)) := by
  have hr := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1 hs)
  have hball : p ∈ ball (0 : (C.pi n ℓ.ord_le).Idx → ℂ) r :=
    mem_ball_zero_iff.2 ((pi_norm_lt_iff hr).2 hp)
  have hupdate : ∀ v ∈ ball (0 : (C.pi n ℓ.ord_le).Idx → ℂ) r,
      update s j v ∈ ball (0 : Fin 3 → (C.pi n ℓ.ord_le).Idx → ℂ) r := by
    intro v hv
    rw [mem_ball_zero_iff, pi_norm_lt_iff hr] at hs ⊢
    intro i
    by_cases hi : i = j
    · subst i
      rw [update_self]
      exact mem_ball_zero_iff.1 hv
    rw [update_of_ne hi]
    exact hs i
  have hreal : ∀ v : (C.pi n ℓ.ord_le).Idx → ℂ, (∀ i, (v i).im = 0) → ∀ l i, (update s j v l i).im = 0 := by
    intro v hv l i
    by_cases hl : l = j
    · subst l
      rw [update_self]
      exact hv i
    · rw [update_of_ne hl]
      exact hsr l i
  refine H.pieceThird_update hc j (hρ M) hp₀ (hupdate _ hball) (hupdate _ (piecewise_mem_ball hball (mem_ball_self hr))) (hreal p hpr) (hreal _ fun i ↦ ?_)
  by_cases hi : i ∈ ρ M
  · rw [Finset.piecewise_eq_of_mem _ _ _ hi]
    exact hpr i
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
    exact Complex.zero_im

end TermPiecePoint.IsPieceChain

end TermPieceChain

end Label

end CoreLean.WilsonLoop

end

