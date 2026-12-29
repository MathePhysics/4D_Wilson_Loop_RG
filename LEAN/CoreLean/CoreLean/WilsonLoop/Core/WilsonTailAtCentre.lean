module

public import CoreLean.WilsonLoop.Core.BoxGeneralLandau
public import CoreLean.WilsonLoop.Core.OldRegionCollar
public import CoreLean.WilsonLoop.Core.OldRegionStages
public import CoreLean.WilsonLoop.Core.WilsonPartMoves
public import CoreLean.WilsonLoop.Core.WilsonTailAtData
public import CoreLean.WilsonLoop.Core.WilsonTailAtMinimisers

/-!
# The data of the Wilson tail at the centres of the Wilson part

The lemma `lem:wilson-tail` asks that the data of its five configurations agree near the complement
of `X`, and that they are regular with a common bound. At a new background this is
`lem:component-hypotheses`(ii).  Here it is proved at the base of the two pairs of
`lem:wilson-tail-complex`: for the centres of the configurations at a gauge field `U` and at real
fields of a term (`Label.AreSmallOld.IsWilsonPartCentreAt`).

The second field of the centre of the body is arbitrary off the bonds of the label.  It does not
enter: in the shell between `X^{∼1}` and the second shrink every bond of the localised sequence of
`c₁` is a bond of the label.

## Main statements

* `CoreLean.WilsonLoop.Label.AreSmallOld.IsWilsonPartCentreAt.wilsonTailDataAgree`: the data agree.
* `CoreLean.WilsonLoop.MinimiserConstants.IsBoxGeneralConstants.exists_wilsonTailRegular`: they are
  regular with a common bound `d ≥ 2a_⋆`.

## References

* Core, `lem:wilson-tail-complex`, `lem:wilson-tail`, `lem:component-hypotheses`(ii),
  `def:label-data`, `lem:label-data-real`(i), `prop:box-general`(i).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

section
variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-- A bond of the scales `i ≤ n` with an end in `W_h^{∼1}` lies in the second shrink. -/
theorem IsSmallOld.bondsMeeting_oldNbhd_one_subset (hX : ℓ.IsSmallOld P X) {i : ℕ} (hi : i ≤ C.k)
    (hin : i ≤ n) : C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) ⊆
      C.bondsWithin i hi (ℓ.componentInterior X 2) := by
  have h₁ := hX.isActive.oldOrder_lt_baseOrder
  have h₂ := hX.isActive.baseOrder_add_one_lt
  refine (Scales.bondsMeeting_mono (hX.oldNbhd_subset_oldNbhd (j' := n - 1) le_rfl
    (by omega) (by omega) (by norm_num))).trans
      ((bondsMeeting_oldNbhd_subset_bondsWithin hi (j := n - 1) (by omega) 0).trans
        (Scales.bondsWithin_mono ?_))
  rw [← hX.unionSites_sdiff_Ω_eq_componentInterior_two, hX.unionSites_sdiff_Ω_eq_oldNbhd]
  exact oldNbhd_mono (by norm_num)

omit [CompactSpace G.carrier] in
/-- **A bond of a layer of the label in `X` with an end in `W_h^{∼1}` lies in `W_h^{∼3}`** (Core,
`def:successive-sequences`): its layer is at most `h + 1`, since `Ω_{h+1}` does not meet
`W_h^{∼8}`. -/
theorem IsSmallOld.mem_bondsWithin_oldNbhd_three_of_mem_bondsMeeting (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 0).layerBonds i hi)
    (hbW : b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1)) :
    b ∈ C.bondsWithin i hi (ℓ.oldNbhd X (P.oldOrder n) 3) := by
  have hih : i ≤ P.oldOrder n + 1 := by
    by_contra h
    have hcells := (hX.stageLocalSeq hL 𝔫 0).bondCells_subset_Ω_pred
      𝔫.two_mul_L_le_mul_pow_eMc hi hb
    have hno {x : Site C.size} (hx : x ∈ ℓ.oldNbhd X (P.oldOrder n) 1)
        (hxb : x ∈ C.bondCells hi b) : False :=
      hX.notMem_stageLocalSeq_zero_Ω hL 𝔫 le_rfl hX.oldOrder_lt
      (oldNbhd_mono (by norm_num) hx) (DomainSeq.Ω_anti _ (by omega) (hcells hxb))
    exact (Scales.mem_bondsMeeting.1 hbW).elim (fun h ↦ hno h (C.centre_mem_bondCells_left hi b))
      fun h ↦ hno h (C.centre_mem_bondCells_right hi b)
  exact Scales.bondsWithin_mono (oldNbhd_mono (by norm_num))
    (bondsMeeting_oldNbhd_subset_bondsWithin hi hih 1 hbW)

omit [CompactSpace G.carrier] in
/-- **The data of `c₁` on the body of a component** (Core, `def:chain-pair`(i)), for values in any
type: at a bond of a layer of the label they are the data of the component in the first shrink and
the averages elsewhere, if the data of the component are the field of the label at its bonds with an
end in `W_h^{∼1}`. -/
theorem AreSmallOld.gluedLabelData_bodyDomain {α : Type*} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hX : X ∈ 𝒳)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) {F A : ∀ i, Fin 4 → Site (C.cellNum i) → α}
    {VX : Finset (C.pi n ℓ.ord_le).Idx → ∀ i, Fin 4 → Site (C.cellNum i) → α} {i : ℕ}
    {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.toDomainSeq.layerBonds i hi)
    (hF : b ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 0).layerBonds i hi →
      b ∈ C.bondsWithin i hi (ℓ.componentInterior X) →
      b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → VX X i b.1 b.2 = F i b.1 b.2) :
    ℓ.gluedLabelData P.toOperationParams 𝒳 (ℓ.bodyDomain X 0) F VX A i b.1 b.2 =
      if b ∈ C.bondsWithin i hi (ℓ.componentInterior X) then VX X i b.1 b.2 else A i b.1 b.2 := by
  have hcomp := h𝒳.componentsIn_bodyDomain hX (Nat.zero_le 3)
  refine h𝒳.gluedLabelData_eq (hi := hi) (fun hW ↦ ?_) (fun X' hX' hI ↦ ?_) fun hI ↦ ?_
  · rw [hcomp, chainNbhd, singleton_biUnion] at hW
    have hin := DomainSeq.le_of_mem_layerBonds (ℓ.Ω_of_lt _ n.lt_succ_self) hb
    have hI : b ∈ C.bondsWithin i hi (ℓ.componentInterior X) :=
      Scales.bondsWithin_mono (componentInterior_anti X one_le_two)
        ((h𝒳 X hX).bondsMeeting_oldNbhd_one_subset hi hin hW)
    rw [ite_eq_left hI, hF ((h𝒳 X hX).mem_layerBonds_stageLocalSeq_zero hL 𝔫 hb hI) hI hW]
  · rw [hcomp, mem_singleton] at hX'
    subst hX'
    rw [ite_eq_left hI]
  · rw [ite_eq_right (hI X (by simp [hcomp]))]

end

namespace AreSmallOld

variable [NeZero N] {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}

/-- **At the centres of the Wilson part the tail data agree** (Core,
`lem:wilson-tail`, `def:wilson-part`, `def:label-data`(iii)), for every transport `R'` and every
number `s` of the box: on the bonds of the label in `X^{∼1}` off the first shrink of `X` the data of
`c₁` are the averages of `U`, and on those in the first shrink the data of `c^{(0)}_X`; off the
second shrink the latter are the straight extension of `M^n(U)`; and the field of the box is
`M^n(U)` on the bonds with no end in the box.  So the hypotheses of `lem:wilson-tail` on the pairs
of data hold with `b = 0`. -/
theorem IsWilsonPartCentreAt.wilsonTailDataAgree {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
    {Kd : BackgroundFieldNumbers} {c₉ B₈ ε εs : ℝ} {U : GField G C.size}
    (h : h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉ B₈ ε εs U) (R' : SignedPerm (Fin 4))
    (s : ℝ) :
    ℓ.WilsonTailDataAgree P.toOperationParams X 𝔫.toBoundaryParams U (bodyCentre 𝒳 𝔫 X 𝒵 f).data
      ((h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0)
      (ℓ.boxBackgroundAt P X 𝔫 R' s (Data.averages 𝔫.cubeTest.hr U n)) := by
  have hdata := h.label.data_eq
  rw [Label.IsSmallOld.lastStageDataAt_eq] at hdata
  refine ⟨fun i hi c hc hcY ↦ ?_, fun i hi c hc hcX hcI ↦ ?_, fun c hc ↦ ?_⟩
  · refine (Data.piecewise_apply_of_mem hi hc).trans ((h𝒳.gluedLabelData_bodyDomain hX hL 𝔫 hc
      fun hc₀ _ hW ↦ (congrFun₂ (congrFun h.chain_labelData i) c.1 c.2).trans
        (IsSmallOld.realLabelData_apply_of_mem_bondsMeeting hdata _ hc₀
          ((h𝒳 X hX).mem_bondsWithin_oldNbhd_three_of_mem_bondsMeeting hL 𝔫 hc₀ hW) hW)).trans ?_)
    refine if_congr Iff.rfl (congrFun₂ (congrFun h.chain_labelData i) c.1 c.2) ?_
    exact congrArg (fun U' ↦ Data.averages 𝔫.cubeTest.hr U' i c.1 c.2) h.chain_base
  · rw [← (h𝒳 X hX).stageLocalSeq_zero hL 𝔫] at hc
    exact (h𝒳 X hX).realLabelData_eq_cubeData hL 𝔫 hdata (fun _ _ ↦ rfl) _ 0
      (h𝒳 X hX).oldOrder_lt.le hc hcX hcI
  · exact CubeTestParams.boxBackground_mem_extensions c (Scales.mem_outerBonds.1 hc).2

end AreSmallOld

end Label

/-- **At the centres of the Wilson part the tail data are regular with `d ≥ 2a_⋆`** (Core,
`lem:wilson-tail-complex`, `lem:wilson-tail`): there is `c > 0`, which depends on `a_⋆`, such that
the five data have this at every centre whose data of `c₁` are regular with `ε_⋆ ≤ d`, if the
averages of `U` are regular for the new sequence with `2a_⋆` and the plaquettes of `M^n(U)` in `X`
are at most `α ≤ 2a_⋆` with `M¹⁶α ≤ 5c` and `M⁵R_nα ≤ 5c`.  The data of the label are regular by
`lem:label-data-real`(i), and the field of the box has small plaquettes by `prop:box-general`(i).
At a pair of `def:evaluation-pairs` the conditions on `U` hold for small couplings
(`Label.AreSmallOld.exists_averages_of_isLayerPairRep`). -/
theorem MinimiserConstants.IsBoxGeneralConstants.exists_wilsonTailRegular [NeZero N]
    {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ} (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄)
    (hB₈ : 1 ≤ B₈) {aStar : ℝ} (ha : 0 < aStar) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}, P.aStar = aStar →
      ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → Label.ComponentFields C n P.toOperationParams G}
        {Kd : BackgroundFieldNumbers} {c₉' B₈' ε εs : ℝ} {U : GField G C.size},
      h𝒳.IsWilsonPartCentreAt hL 𝔫 R hX 𝒵 f K Kd c₉' B₈' ε εs U →
      ∀ {d : ℝ}, 2 * aStar ≤ d → εs ≤ d →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.newSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 2))
        (ℓ.bodyDomain X 2 ∩ ℓ.chainNewSupport 𝒳) (Data.averages 𝔫.cubeTest.hr U) (2 * aStar) →
      ∀ {α : ℝ}, 0 < α → α ≤ 2 * aStar →
      (C.M : ℝ) ^ 16 * α ≤ 5 * c → (C.M : ℝ) ^ 5 * C.R n * α ≤ 5 * c →
      C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) α
        (Data.averages 𝔫.cubeTest.hr U n) → ∀ R' : SignedPerm (Fin 4),
      h𝒳.WilsonTailRegular hL 𝔫.toBoundaryParams X d U
        (Label.AreSmallOld.bodyCentre 𝒳 𝔫 X 𝒵 f).data
        ((h𝒳 X hX).realLabelData hL 𝔫 (𝒵.label X).data (𝒵.label X).coord 0)
        (ℓ.boxBackgroundAt P X 𝔫 R' (c₉ * (C.M : ℝ)⁻¹ ^ 10)
          (Data.averages 𝔫.cubeTest.hr U n)) := by
  obtain ⟨c, D, hc, -, H⟩ := hb.exists_small hB₈ (by positivity : 0 < 2 * aStar)
  refine ⟨c, hc, ?_⟩
  intro C hL 𝔫 h𝔫 n ℓ P 𝒳 h𝒳 X hX hPa R 𝒵 f Kd c₉' B₈' ε εs U h d hd hεs hfull α hα hαa h16 h5 hV R'
  subst hPa
  have hcells := Label.isUnion_cells_unionSites ℓ X
  obtain ⟨εp, εb, α', hprop, hεp, -⟩ := H C h𝔫.L_eq h𝔫.eMc_le_mT h𝔫.eMc_le_eM₂ 𝔫.𝔱 n ℓ
    P.toOperationParams X (h𝒳 X hX) α hα h16 h5 _ hV
  have hbox := hprop.plaqSmallOn R'.perm fun μ ↦ decide (R'.sign μ = 1)
  rw [← h𝔫.cubeTest_eq] at hbox
  have hlabel := h.label.isRegularCentre.isRegularData 0 (h𝒳 X hX).oldOrder_lt.le
  rw [(h𝒳 X hX).stageLocalSeq_zero hL 𝔫] at hlabel
  have hd₀ : 0 ≤ d := by linarith
  exact {
    body := h.body_isRegularData.mono hεs
    full := hfull.mono hd
    label := hlabel.mono hd
    box := CubeTestParams.isRegularData_cubeData_freeSeq _ (hbox.mono (hεp.trans hd)) hd₀ hcells
    free := CubeTestParams.isRegularData_cubeData_freeSeq _ (hV.mono (hαa.trans hd)) hd₀ hcells }

end CoreLean.WilsonLoop
