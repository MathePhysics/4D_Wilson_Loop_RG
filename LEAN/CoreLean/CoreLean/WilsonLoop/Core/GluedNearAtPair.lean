module

public import CoreLean.WilsonLoop.Core.GluedFieldRegular
public import CoreLean.WilsonLoop.Core.GluedFieldStages
public import CoreLean.WilsonLoop.Core.LabelConfigRealPair

/-!
# The glued field is near the last stage at a real pair

Core, `def:chain-pair`(i), (iv), `lem:third-link-identity`, `prop:chain-regular`.  The gauge field
of the third pair of the body is glued from the second configuration `c₂` and from the inner
configuration `𝖢₂` of the fields of the term.  Its distance from the data of the label is bounded
under the hypotheses `Label.AreSmallOld.IsGluedNear` on two minimal problems.  This file proves
these hypotheses at a real pair.

The data of `c₂` are `𝖵^c[𝐔]` on the inner bonds, that is the reference data `V₀[𝐔]` of the box on
the bonds of `T^{(n)}` in the boxes, `1` next to the surface, and the averages of `𝐔` elsewhere.
The data of the last stage of a component are `e^{iB'}V₀[𝐔]` in the box and the same averages
elsewhere.  So the two differ by `B'` and by the distance of `V₀[𝐔]` from `1` below the scale `n`.

## Main results

* `Label.AreSmallOld.bodySecondData_eq_chainCutData`: in a component the data of `c₂` on the inner
  bonds are `𝖵^c`, formed with the averages of the pair and the reference data of the box.
* `Label.AreSmallOld.IsRealLabelStagesAt.exists_isGluedNear`: where the box and the label of a
  component are real, with all the stages, the inner problem and the problem of `c₂` are near the
  last stage, within the size of `B'` and of the reference data.
* `Label.AreSmallOld.exists_forall_isGluedNear_of_isRealMinimiser`: the same if `c₂` is a gauge
  field with small plaquettes, with the numbers.

## References

* Core, `def:chain-pair`, `def:chain-members`(i), `def:label-data`(i), `lem:third-link-identity`,
  `lem:inner-regular`, `prop:chain-regular`, `lem:label-data-real`(i), `prop:box-pair`(iv).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup SupportField MinimiserConstants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳)
  {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
  {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
  {U : Config N C.size}

omit [NeZero N] [CompactSpace G.carrier] in
include hX in
/-- **A bond of `T^{(n)}` in a component with an end in `Λ_X` and no end in `𝒲₂` is a bond of
`𝐁_0`** (Core, `def:box-fluctuation`(i)), if it is a bond of the layer `n` of the outer part. -/
theorem mem_boxBonds_of_mem_layerBonds_outerSeq {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds n ℓ.ord_le)
    (hbX : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X ∩
      ℓ.chainOuterRegion P.toOperationParams 𝒳))
    (hΛ : b ∈ ℓ.treatedBoxBonds P X) : b ∈ (h𝒳 X hX).boxBonds hL n ℓ.ord_le := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbX
  obtain ⟨h₁X, h₁Y⟩ := mem_inter.1 h₁
  obtain ⟨h₂X, h₂Y⟩ := mem_inter.1 h₂
  have hW {x : Site C.size} (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X)
      (hxY : x ∈ ℓ.chainOuterRegion P.toOperationParams 𝒳) :
      x ∉ ℓ.oldNbhd X (P.oldOrder n) 1 := fun h ↦ mem_compl.1 hxY
    ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hxX).2
      (oldNbhd_mono (by norm_num) h))
  have hΩ {x : Site C.size} (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X)
      (hx : x ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω n) :
      x ∈ ((h𝒳 X hX).stageSeq hL P.depth).Ω n := by
    have := h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔫.M₁_le 𝔫.eMc_add_two_le n hx
    rw [chainCutSeq_Ω] at this
    exact (h𝒳.mem_stageSeq_Ω_iff hX hL hxX).2 (chainCutΩ_subset_chainOldΩ n this)
  have hnot {x : Site C.size} (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) :
      x ∉ ((h𝒳 X hX).stageSeq hL P.depth).Ω (n + 1) := fun h ↦ by
    have := (h𝒳.mem_stageSeq_Ω_iff hX hL hxX).1 h
    rw [chainOldΩ_of_gt n.lt_succ_self] at this
    exact notMem_empty _ this
  refine ((h𝒳 X hX).mem_boxBonds hL).2 ⟨(DomainSeq.mem_layerBonds _).2
    ⟨((DomainSeq.mem_layerBonds _).1 hb).1.imp (hΩ h₁X) (hΩ h₂X), hnot h₁X, hnot h₂X⟩, ?_, ?_⟩
  · exact Scales.mem_bondsMeeting.2 ((Scales.mem_bondsMeeting.1 hΛ).imp
      (fun h ↦ mem_sdiff.2 ⟨h, hW h₁X h₁Y⟩) fun h ↦ mem_sdiff.2 ⟨h, hW h₂X h₂Y⟩)
  · exact fun h ↦ (Scales.mem_bondsMeeting.1 h).elim (hW h₁X h₁Y) (hW h₂X h₂Y)

include hX in
/-- **The data of the second configuration in a component** (Core, `def:chain-pair`(i), (iv)): on
the bonds of the layers of the outer part in `X ∩ 𝒴` they are the data `𝖵^c`, formed with data `V`
which are the averages of `𝐔` on the bonds of `T^{(n)}` in `X` with no end in `Λ_X`, and with data
`W₀` which are the reference data `V₀[𝐔]` of the box on `𝐁_0`. -/
theorem bodySecondData_eq_chainCutData {H₁ H₂ H₃ : Form1 N C.size} {V W₀ : Data G C.toScales}
    (hV : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
        C.complexAverages U n b.1 b.2 = V n b.1 b.2)
    (hW₀ : ∀ b ∈ (h𝒳 X hX).boxBonds hL n ℓ.ord_le,
      (W₀ n b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
        ℓ.boxPairReferenceAt P X 𝔫 (R X) s (𝒵.box X) (C.complexAverages U n) n b.1 b.2)
    {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X ∩
      ℓ.chainOuterRegion P.toOperationParams 𝒳)) :
    h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ i b.1 b.2 =
      ℓ.chainCutData P.toOperationParams 𝒳 V W₀ i b.1 b.2 := by
  have hbY := Scales.bondsWithin_mono inter_subset_right hbX
  have hbX' := Scales.bondsWithin_mono inter_subset_left hbX
  rw [bodySecondData, DomainSeq.linkData_of_mem hi hb]
  by_cases hbox : b ∈ ℓ.chainBoxBonds P.toOperationParams 𝒳 i hi
  · -- a bond of the box
    obtain ⟨rfl, hbΛ⟩ := mem_chainBoxBonds.1 hbox
    obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbX'
    have hbΛX : b ∈ ℓ.treatedBoxBonds P X := Scales.mem_bondsMeeting.2
      ((Scales.mem_bondsMeeting.1 hbΛ).imp
        (fun h ↦ h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, h₁⟩)
        fun h ↦ h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, h₂⟩)
    rw [pairCutData, ComplexData.piecewise_apply_of_mem hi hbox, chainCutData_self_of_mem hbΛ,
      hW₀ b (h𝒳.mem_boxBonds_of_mem_layerBonds_outerSeq hL 𝔫 hX hb hbX hbΛX)]
    refine (congrFun (congrFun (Pi.mulSingle_eq_same
      (M := fun j ↦ Config N (C.cellNum j)) i _) b.1) b.2).trans ?_
    exact h𝒳.glueBoxes_of_mem hX hbΛX
  rw [pairCutData, ComplexData.piecewise_apply_of_notMem hi hbox]
  by_cases htriv : b ∈ ℓ.chainCutTrivialBonds P.toOperationParams 𝒳 i hi
  · rw [ComplexData.piecewise_apply_of_mem hi htriv,
      chainCutData_of_mem_chainCutTrivialBonds hi htriv]
    rfl
  -- the other bonds have no end in a box, and so they are bonds of `T^{(n)}` off `Λ_X`
  have hbΛ := h𝒳.notMem_bondsMeeting_treatedBoxRegion_of_chainOuterSeq
    𝔫.toBoundaryParams.M₁_le 𝔫.toBoundaryParams.eMc_add_two_le hb hbY hbox htriv
  rw [ComplexData.piecewise_apply_of_notMem hi htriv,
    chainCutData_of_notMem_of_notMem hi hbox htriv]
  obtain rfl := DomainSeq.eq_of_mem_layerBonds_of_subset_Ω h𝒳.chainNewSeq_Ω_succ
    (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX) (h𝒳.mem_layerBonds_chainNewSeq_of_chainOuterSeq hL
      𝔫.toBoundaryParams.M₁_le 𝔫.toBoundaryParams.eMc_add_two_le hb hbΛ) hbX'
  exact hV b (mem_sdiff.2 ⟨hbX', fun h ↦ hbΛ (Scales.bondsMeeting_mono
    (subset_biUnion_of_mem (ℓ.treatedBox P.toOperationParams) hX) h)⟩)

variable {h𝒳 hL 𝔫 hX}

/-- **The glued field is near the last stage at a real pair** (Core, `lem:third-link-identity`,
`prop:chain-regular`, with `lem:label-data-real`(i)).  Let the box and the label of `X` be real at
`𝐔`, with all the stages, for a field `V'` which is the average of `𝐔` on the bonds in `X` with no
end in `Λ_X`; let `B'` have values in `𝔤` with `‖B'‖ ≤ δ`; let `F` be the field of the label on the
bonds with an end in `W_h^{∼1}`, with regular data of the inner problem; and let the data of `c₂`
be on the bonds of the layers the averages of a gauge field `F₂`, regular with `a`, whose minimal
configuration is `F₂`.  Then the data `W` of the last stage are, on the support `X ∩ W⁺`, those of
a field `V`, for which the two sides of the glued field of `F` and `F₂` are near the last stage,
within `δ + ϑ`. -/
theorem IsRealLabelStagesAt.exists_isGluedNear {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {L eMc : ℕ} {K : MinimiserConstants G r L} (hS : 𝔫.MinimiserSetting K hr hG eMc)
    {a ϑ δ : ℝ} {V' : GField G (C.cellNum n)} {W F : Data G C.toScales} {F₂ : GField G C.size}
    {H₁ H₂ H₃ : Form1 N C.size} {k : ℕ} (hk : k ≤ 3) (hϑ : 0 ≤ ϑ) (hδ : 0 ≤ δ)
    (h : h𝒳.IsRealLabelStagesAt hL 𝔫 R s hX 𝒵 f U a ϑ V' W)
    (hV' : ∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X), C.complexAverages U n b.1 b.2 = V' b.1 b.2)
    (hB : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
      (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ δ)
    (hF : ∀ i (hi : i ≤ C.k), i ≤ P.oldOrder n →
      ∀ b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1),
        F i b.1 b.2 = (f X).old i b.1 b.2)
    (hinner : IsRegularData 𝔫.cubeTest.hr (h𝒳.chainInnerSeq hL 𝔫.cubeTest.M₁
      𝔫.toBoundaryParams.eMc_le_eM) (ℓ.chainNbhd P.toOperationParams 𝒳 2)
        (ℓ.chainInnerData P.toOperationParams 𝒳 F) a)
    (hdata : ∀ i hi, ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL
      (ℓ.bodyDomain X k)).layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.bodyDomain X k ∩
        (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus)) →
      h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃ i b.1 b.2 =
        Data.averages 𝔫.cubeTest.hr F₂ i b.1 b.2)
    (hreg : IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k))
      (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
        (Data.averages 𝔫.cubeTest.hr F₂) a)
    (hF₂ : restrict (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩
        ℓ.supportPlus)) F₂ =
      axialMinimiser 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k))
        (ℓ.bodyDomain X k ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
          𝔫.cubeTest.hG (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG)
            𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v (Data.averages 𝔫.cubeTest.hr F₂)) :
    ∃ V : Data G C.toScales,
      W.EqOnLayers ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
        ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth V) ∧
      h𝒳.IsGluedNear hX hL 𝔫 k V F (Data.averages 𝔫.cubeTest.hr F₂) F₂ a (δ + ϑ) := by
  obtain ⟨V, W₀, hWV, hVn, hVF, hW₀, hVW₀⟩ :=
    (h𝒳 X hX).exists_stageData_of_lastStageData hL 𝔫 𝔫.cubeTest.hG h.data_eq hV' hB
  have hW : W.EqOnLayers ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
      ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth V) :=
    hWV ▸ (h𝒳 X hX).supportStageData_eqOnLayers hL 𝔫 P.depth V
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
  have HS := hS.minimiserHyp_stageLocalSeq (h𝒳 X hX) hL P.depth
  -- the last stage
  have hstage : IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth V) a := by
    have := h.isRegularData_stage P.depth hdepth.le
    rw [(h𝒳 X hX).realLabelData_of_not_lt hL 𝔫 (by omega)] at this
    exact (hW.isRegularData_iff HS.toMinimiserUniquenessHyp.two_mul_L_le HS.hasCollar).1 this
  -- the data of the box
  have hbox (i) (hi : i ≤ C.k) (b) (hb : b ∈ (h𝒳 X hX).boxBonds hL i hi) :
      bondDeviation (V i) (ℓ.chainCutData P.toOperationParams 𝒳 V W₀ i) b ≤
        ENNReal.ofReal (δ + ϑ) := by
    refine Label.bondDeviation_chainCutData_le hδ hϑ hi (W := W₀) (fun _ ↦ rfl)
      (hVW₀ i hi b hb) fun hin ↦ ?_
    rw [hW₀ i hi b hb]
    refine (h.norm_reference_sub_one_le i hi hin b hb).trans (mul_le_of_le_one_right hϑ ?_)
    exact div_le_one_of_le₀ (C.spacing_monotone hin.le) (C.spacing_pos n).le
  refine ⟨V, hW, h𝒳.isLastStageNear_chainInnerSeq hX hL 𝔫 hstage hinner hbox
    fun i hi hih b hb ↦ (hVF i hi hih b hb).trans (hF i hi hih b hb).symm,
    h𝒳.isLastStageNear_outerSeqOn hX hL 𝔫 hk hstage hreg hbox fun i hi b hb hbX ↦ ?_, hF₂⟩
  have hbX' := Scales.bondsWithin_mono inter_subset_left hbX
  -- in `X` the localised sequence has the bonds of the outer part
  have hbk : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X k)).layerBonds i hi := by
    have hin := DomainSeq.le_of_mem_layerBonds (chainOuterSeq_Ω_succ 𝔫.toBoundaryParams.M₁_le
      𝔫.toBoundaryParams.eMc_add_two_le) hb
    refine (DomainSeq.mem_layerBonds_congr fun j x hj hx ↦ ?_).1 hb
    have hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X := by
      obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbX'
      rcases hx with rfl | rfl
      exacts [h₁, h₂]
    refine ⟨fun hx ↦ mem_inter.2 ⟨hx, ?_⟩, fun hx ↦ (mem_inter.1 hx).1⟩
    rcases le_or_gt j n with hjn | hjn
    · exact (minimalΩ_of_le hjn).ge
        (unionSites_subset_minimalDomain_bodyDomain hL 𝔫.toBoundaryParams hjn hxX)
    · obtain rfl : j = n + 1 := by omega
      rw [chainOuterSeq_Ω_succ 𝔫.toBoundaryParams.M₁_le 𝔫.toBoundaryParams.eMc_add_two_le] at hx
      exact absurd hx (notMem_empty x)
  refine Subtype.ext ((hdata i hi b hbk (Scales.bondsWithin_mono (fun x hx ↦ ?_) hbX)).symm.trans
    (h𝒳.bodySecondData_eq_chainCutData hL 𝔫 hX (fun b hb ↦ (hV' b hb).trans
      (congrArg Subtype.val (hVn b hb).symm)) (hW₀ n ℓ.ord_le) hb hbX))
  exact h𝒳.unionSites_sdiff_chainNbhd_subset hX hk
    (mem_sdiff.2 ⟨(mem_inter.1 hx).1, mem_compl.1 (mem_inter.1 hx).2⟩)

variable (N G) in
/-- **The glued field is near the last stage at a real pair, with the numbers** (Core,
`lem:third-link-identity`, `prop:chain-regular`, `prop:second-configuration`): there is `c > 0`,
depending on `G`, `r_G` and `L` only, with the following property.  Let the box and the label of `X`
be real at `𝐔`, with all the stages, with the constants `a ≤ a^v_1` and `ϑ`, and let `‖B'‖ ≤ δ`.
Let the data `D_h` of the field `F` of the term be regular with `a` in every component, and `F` that
of the label next to `W_h(X)`.  Let the centre of `c₂` be regular with a small polydisc, and `c₂` on
its support a gauge field `F₂` with plaquettes of the size `α`, `L²α ≤ c` and `2L²α ≤ a`.  Then the
two sides of the glued field of `F` and `F₂` are near the last stage of `X`, within `δ + ϑ`, for a
field `V` of which the data `W` of the last stage are formed on the support `X ∩ W⁺`. -/
theorem exists_forall_isGluedNear_of_isRealMinimiser {r : ℝ} (hr : G.IsLogRadius r)
    (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {K : MinimiserConstants G r L}, K.IsMinimalOrbit hr hG →
      ∀ {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc →
        L * K.R₂ * K.M₁ ≤ L ^ eMc →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
        {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳}
        {hL : 28 ≤ C.L} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : X ∈ 𝒳}
        {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
        {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG}
        {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G}
        {U : Config N C.size} {a ϑ δ : ℝ} {V' : GField G (C.cellNum n)} {W : Data G C.toScales},
      0 ≤ a → a ≤ K.a₁v → 0 ≤ ϑ → 0 ≤ δ →
      h𝒳.IsRealLabelStagesAt hL 𝔫 R s hX 𝒵 f U a ϑ V' W →
      (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), C.complexAverages U n b.1 b.2 = V' b.1 b.2) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi,
        (f X).box i b ∈ G.lie ∧ ‖(f X).box i b‖ ≤ δ) →
      ∀ {F : Data G C.toScales}, (∀ X' ∈ 𝒳, IsRegularData 𝔫.cubeTest.hr (ℓ.boxHalfSeq P X' 𝔫)
        (ℓ.oldNbhd X' (P.oldOrder n) 3) (ℓ.boxHalfData P X' F) a) →
      (∀ i (hi : i ≤ C.k), i ≤ P.oldOrder n →
        ∀ b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1),
          F i b.1 b.2 = (f X).old i b.1 b.2) →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRegularCentre 𝔫.cubeTest.hr
        𝔫.cubeTest.hG (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩
          ℓ.supportPlus)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v
            (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X))) →
      0 ≤ 𝒵.chain.bound → (𝒵.chainAt (f X)).HasSmallPolydisc 𝔫.cubeTest.a₀v c →
      ∀ {H₁ H₂ H₃ : Form1 N C.size} {F₂ : GField G C.size} {α : ℝ},
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL (ℓ.bodyDomain X 1)).IsRealMinimiser 𝔫.cubeTest.hG
        (ℓ.bodyDomain X 1 ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.supportPlus))
          𝔫.cubeTest.a₀v (h𝒳.secondLink 𝔫.toBoundaryParams hL (𝒵.chainAt (f X)))
            (h𝒳.bodySecondData hL 𝔫 R s X 𝒵 f U H₁ H₂ H₃) F₂ α →
      0 ≤ α → (L : ℝ) ^ 2 * α ≤ c → 2 * ((L : ℝ) ^ 2 * α) ≤ a →
      ∃ V : Data G C.toScales,
        W.EqOnLayers ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X)
          ((h𝒳 X hX).stageLocalData hL 𝔫 P.depth V) ∧
        h𝒳.IsGluedNear hX hL 𝔫 1 V F (Data.averages 𝔫.cubeTest.hr F₂) F₂ a (δ + ϑ) := by
  obtain ⟨c, hc, Hreg⟩ :=
    DomainSeq.IsRegularCentre.exists_regular_of_centredMinimiser_eq (N := N) hr hG L
  refine ⟨c, hc, ?_⟩
  intro K hK eMc C 𝔫 hS hMc n ℓ P 𝒳 h𝒳 hL X hX R s 𝒵 f U a ϑ δ V' W ha haK hϑ hδ h hV' hB F hF
    hFX hZ hB₆ hpoly H₁ H₂ H₃ F₂ α hF₂ hα hαc hαa
  have h𝔫 := hS.toUsesMinimiserConstants
  have hCL := h𝔫.L_eq
  have hr𝔫 := h𝔫.r_eq
  have he𝔫 := h𝔫.eMc_eq
  subst hCL hr𝔫 he𝔫
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hav₁ : 𝔫.cubeTest.a₁v = K.a₁v := h𝔟.a₁v_eq
  have H := h𝔟.minimiserHyp_outerSeqOn hK h𝒳 hL (isUnion_bodyDomain (ℓ := ℓ) (X := X) (k := 1))
  have hαv : 2 * ((C.L : ℝ) ^ 2 * α) ≤ 𝔫.cubeTest.a₁v := (hαa.trans haK).trans_eq hav₁.symm
  -- `c₂` is the minimal configuration for its averages, which are its data
  obtain ⟨hreg, hdata, -⟩ := Hreg rfl C.two_le_mT H.toMinimiserUniquenessHyp H.hasCollar
    hpoly.a₀v_le (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hZ hB₆ hpoly.radius_le
      hpoly.bound_mul_radius_le hF₂.defined hF₂.eq hα hαc hαv
        fun i hi ↦ hF₂.plaqDev_le i (hi.trans ℓ.ord_le)
  exact h.exists_isGluedNear hS (by norm_num) hϑ hδ hV' hB hFX
    (h𝒳.isRegularData_chainInnerData_of_oldNbhd (𝔟 := 𝔫.toBoundaryParams) hL rfl ha hF _)
      hdata (hreg.mono hαa) (hZ.restrict_eq_axialMinimiser H.toMinimiserUniquenessHyp H.hasCollar
        hdata (hreg.mono hαv) hF₂.defined hF₂.eq)

end Label.AreSmallOld

end CoreLean.WilsonLoop
