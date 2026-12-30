module

public import CoreLean.WilsonLoop.Core.ThirdOuterDomains
public import CoreLean.WilsonLoop.Core.StageOuterCases
public import CoreLean.WilsonLoop.Core.StageOuterBox

/-!
# The bonds on which the third and the second configuration are compared

Core, the proof of `prop:third-configuration`, "The bonds": the bonds of the layers of the refinement of the sequence of the label on `Y₁ ∖ 𝒲₂` are of four kinds.  They are bonds of the same layer of the label, off the interiors of the components or in one of them; or they lie next to `𝒲₂`, in a layer below the order of the old
region; or they are boundary bonds of `Y₁`.  A bond of the label in the interior of a component is a bond of the last stage, or of a set `𝖻(D_j)`, whose data the stage `j - h` replaces.

* `Label.IsSmallOld.mem_layerBonds_or_exists_stageFineBonds`: a bond of the label is one of the last stage or of a set `𝖻(D_j)`.
* `Label.AreSmallOld.layerBonds_commonSeqOn_cases`: **the four kinds of bonds**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop.Label

open Blocks CubeGrid SequenceIndex

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}

/-- **A bond of a layer of the label is one of the last stage or of a set `𝖻(D_j)`** (Core, `def:successive-sequences`(iv)): the sequences of the stages grow from that of the label to the reduced one, at the stage `j - h` in the domain of the scale `j + 1` only. -/
theorem IsSmallOld.mem_layerBonds_or_exists_stageFineBonds {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi) :
    b ∈ (hX.stageSeq hL P.depth).layerBonds i hi ∨ ∃ (m : ℕ) (hm : P.oldOrder n + m < n) (e : i = P.oldOrder n + m), (b.1, b.2.cast (congrArg C.cellNum e)) ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm := by
  have hdep : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have h₀ : b ∈ (hX.stageSeq hL 0).layerBonds i hi := by
    obtain ⟨h₀, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hb
    refine (DomainSeq.mem_layerBonds _).2 ?_
    simp only [stageSeq_Ω, stageΩ_zero]
    exact ⟨h₀, h₁, h₂⟩
  by_cases hN : b ∈ (hX.stageSeq hL P.depth).layerBonds i hi
  · exact .inl hN
  -- the first stage after which the bond is lost
  obtain ⟨m, hmd, hm, hm'⟩ : ∃ m < P.depth, b ∈ (hX.stageSeq hL m).layerBonds i hi ∧ b ∉ (hX.stageSeq hL (m + 1)).layerBonds i hi := by
    by_contra! h
    have key : ∀ m ≤ P.depth, b ∈ (hX.stageSeq hL m).layerBonds i hi := fun m ↦ by
      induction m with
      | zero => exact fun _ ↦ h₀
      | succ m ih => exact fun hm ↦ h m hm (ih (by omega))
    exact hN (key _ le_rfl)
  have e : i = P.oldOrder n + m := by
    by_contra hne
    refine hm' ((DomainSeq.mem_layerBonds _).2 ?_)
    obtain ⟨k₀, k₁, k₂⟩ := (DomainSeq.mem_layerBonds _).1 hm
    simp only [stageSeq_Ω] at k₀ k₁ k₂ ⊢
    rw [stageΩ_succ_of_ne (by omega : i + 1 ≠ P.oldOrder n + m + 1)]
    exact ⟨k₀.imp (hX.stageΩ_mono (Nat.le_succ m) i ·) (hX.stageΩ_mono (Nat.le_succ m) i ·), k₁, k₂⟩
  refine .inr ⟨m, by omega, e, ?_⟩
  subst e
  rw [hX.stageFineBonds_eq hL (by omega)]
  exact mem_sdiff.2 ⟨hm, hm'⟩

namespace AreSmallOld

variable [CompactSpace G.carrier] {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P 𝒳} {𝔫 : StageNumbers C G} {hL : 28 ≤ C.L}

/-- **The four kinds of bonds** (Core, the proof of `prop:third-configuration`, "The bonds"): a bond of the layer `i` of the refinement on `Y₁ ∖ 𝒲₂` is a bond of the layer `i` of the label off the interiors of the components in `Y₁`; or it is one in the interior of a component `X`, where it is a bond of the last stage, and of the
sequence of the second link localised to `X`, or `i = h + m` and it belongs to `𝖻(D_i)`; or `i < h` and it lies within `(4M_c + 1)a_h` of `𝒲₂`; or it is a boundary bond of `Y₁`. -/
theorem layerBonds_commonSeqOn_cases {Y : Finset (C.pi n ℓ.ord_le).Idx} (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n) (hYc : Cubes.IsConn Y) (hY : Cubes.IsUnionOfComponents 𝒳 Y) (hb : b ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).layerBonds i hi)
    (hbW : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites Y ∩ ℓ.chainOuterRegion P 𝒳)) :
    (b ∈ ℓ.toDomainSeq.layerBonds i hi ∧ ∀ X ∈ ℓ.componentsIn 𝒳 ((C.pi n ℓ.ord_le).unionSites Y), b ∉ C.bondsWithin i hi (ℓ.componentInterior X)) ∨
      (∃ (X : Finset (C.pi n ℓ.ord_le).Idx) (hX : X ∈ 𝒳), X ∈ ℓ.componentsIn 𝒳 ((C.pi n ℓ.ord_le).unionSites Y) ∧ b ∈ C.bondsWithin i hi (ℓ.componentInterior X) ∧ b ∈ ℓ.toDomainSeq.layerBonds i hi ∧
        (b ∈ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds i hi ∧ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi ∨
          ∃ (m : ℕ) (hm : P.oldOrder n + m < n) (e : i = P.oldOrder n + m), (b.1, b.2.cast (congrArg C.cellNum e)) ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm)) ∨
      (i < P.oldOrder n ∧ b ∈ C.bondsWithin i hi (siteNbhd (ℓ.chainNbhd P 𝒳 2) (5 * (C.L ^ 𝔫.toBoundaryParams.eMc * C.L ^ P.oldOrder n)))) ∨
      b ∈ (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).boundaryBonds n ((C.pi n ℓ.ord_le).unionSites Y) i hi := by
  have hp : 0 < C.L ^ 𝔫.toBoundaryParams.eMc := pow_pos C.L_pos _
  by_cases hbℓ : b ∈ ℓ.toDomainSeq.layerBonds i hi
  · by_cases hint : ∀ X ∈ ℓ.componentsIn 𝒳 ((C.pi n ℓ.ord_le).unionSites Y), b ∉ C.bondsWithin i hi (ℓ.componentInterior X)
    · exact .inl ⟨hbℓ, hint⟩
    push Not at hint
    obtain ⟨X, hXY, hbX⟩ := hint
    obtain ⟨hX, hXs⟩ := mem_componentsIn.1 hXY
    refine .inr (.inl ⟨X, hX, hXY, hbX, hbℓ, ((h𝒳 X hX).mem_layerBonds_or_exists_stageFineBonds hL hbℓ).imp (fun hN ↦ ⟨hN, ?_⟩) id⟩)
    have hin : i ≤ n := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt (n + 1) n.lt_succ_self) hbℓ
    obtain ⟨h₀, -, -⟩ := (DomainSeq.mem_layerBonds _).1 hb
    obtain ⟨-, h₁, h₂⟩ := (DomainSeq.mem_layerBonds _).1 hN
    obtain ⟨hx₁, hx₂⟩ := Scales.mem_bondsWithin.1 hbX
    -- the interior of the component lies in the minimal domains of the component
    have key {z : Site C.size} (hz : z ∈ ℓ.componentInterior X) (hzi : z ∈ (h𝒳.commonSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Ω i) : z ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X)).Ω i := by
      refine mem_inter.2 ⟨DomainSeq.localisedSeq_Ω_subset i (h𝒳.commonSeqOn_Ω_subset_outerSeqOn 𝔫.toBoundaryParams hL subset_rfl i hzi), ?_⟩
      change z ∈ minimalΩ C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ ((C.pi n ℓ.ord_le).unionSites X) n i
      rw [minimalΩ_of_le hin]
      refine C.mem_minimalDomain_of_le_two_mul_dinf hL 𝔫.toBoundaryParams.M₁_le 𝔫.eMc_add_two_le ℓ.ord_le (fun y hy ↦ ?_) hin
      have hd := distGE_componentInterior X 1 z hz y hy
      omega
    have hst (j) : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X)).Ω j ⊆ ((h𝒳 X hX).stageSeq hL P.depth).Ω j := fun z h ↦ DomainSeq.localisedSeq_Ω_subset j (h𝒳.outerSeqOn_Ω_subset_stageLocalSeq hX hL 𝔫 j h)
    exact (DomainSeq.mem_layerBonds _).2 ⟨h₀.imp (key hx₁) (key hx₂), fun h ↦ h₁ (hst _ h), fun h ↦ h₂ (hst _ h)⟩
  · have H := h𝒳.isHoleRefinement_thirdSetting (𝔟 := 𝔫.toBoundaryParams) (hL := hL) h1 hn hYc hY
    rcases H.exists_end_or_mem_bondsWithin (by omega) 𝔫.toBoundaryParams.M₁_le ℓ.ord_le hb hbℓ with ⟨y, hy, -, hyY⟩ | ⟨hih, hbn⟩
    · refine .inr (.inr (.inr (mem_inter.2 ⟨mem_sdiff.2 ⟨hb, hbℓ⟩, ?_⟩)))
      obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 hbW
      have hyb : (C.cells i hi).centre y ∈ (h𝒳.thirdSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).boundarySites n ((C.pi n ℓ.ord_le).unionSites Y) := by
        have hyY₁ : (C.cells i hi).centre y ∈ (C.pi n ℓ.ord_le).unionSites Y := by
          rcases hy with rfl | rfl
          exacts [(mem_inter.1 hw₁).1, (mem_inter.1 hw₂).1]
        refine mem_inter.2 ⟨mem_inter.2 ⟨?_, subset_siteNbhd _ _ hyY₁⟩, siteNbhd_mono subset_rfl (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by norm_num))) hyY⟩
        rw [H.X_eq]
        exact CubeGrid.subset_enlargeSites _ 1 _ hyY₁
      rcases hy with rfl | rfl
      exacts [Scales.mem_bondsMeeting.2 (.inl hyb), Scales.mem_bondsMeeting.2 (.inr hyb)]
    · refine .inr (.inr (.inl ⟨hih, Scales.bondsWithin_mono (siteNbhd_mono subset_rfl ?_) hbn⟩))
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (by change 4 * C.L ^ 𝔫.toBoundaryParams.eMc + 1 ≤ _; omega)

end AreSmallOld

end CoreLean.WilsonLoop.Label

end
