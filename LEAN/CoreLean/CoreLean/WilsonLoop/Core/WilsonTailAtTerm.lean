module

public import CoreLean.WilsonLoop.Core.ChainRealTerm
public import CoreLean.WilsonLoop.Core.OperationTestsOfFactor
public import CoreLean.WilsonLoop.Core.WilsonTailAtMinimisers

/-!
# The data of the Wilson tail at the fields of a term

The proof of `lem:component-hypotheses`(ii) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
applies `lem:wilson-tail` to the configurations of a treated component `X` at a pair.  This file has
two of its hypotheses at the new background, for the fields of a term on which an operation acts:
the data of the five minimisers agree near the complement of `X`, and the data `𝖵^{(0)}_X` of
`def:label-data` are regular with the constant `2a_⋆`.

## Main statements

* `CoreLean.WilsonLoop.Label.RChoice.IsChainRegularTerm.exists_wilsonTailDataAgree`: where
  `prop:chain-regular` holds at a term, the recursion of `def:label-data` gives the data of the
  stages in the gauge of the boxes, and the data of the Wilson tail agree, for every centre of the
  recursion.
* `CoreLean.WilsonLoop.MinimiserConstants.IsOperationTestsConstants.isRegularData_labelSeqOn`: the
  data `𝖵^{(0)}_X` are regular with `2a_⋆`.

## Implementation notes

* **The gauge.**  The data `𝖵^{(0)}_X` are formed in the gauge of the boxes.  The regularity of the
  data of a stage and the tests do not depend on the gauge.
* **The reference field of the box.**  `HasSupportMovedMinimiser.exists_isRegularData_labelSeqOn`
  has the regularity at all real fields with the bounds of `lem:label-data-real`, for the data
  `𝖵^{(N)}_X` formed with the centre `Label.boxPairCentreAt` of the box
  (`Label.IsSmallOld.lastStageDataAt`), while the chain at a term has any centres of the boxes.  At
  the fields of a term both are the data of `U^{(N)}_{n,X}`, whatever the centre is
  (`Label.IsSmallOld.lastStageData_bondRows_eq_toComplex`).  This is the use of `RecoversStages`
  here; the centre `Label.boxPairCentreAt` occurs only in the proof of `lem:operation-tests`.

## References

* Core, `lem:component-hypotheses`(ii), `lem:wilson-tail`, `prop:chain-real`, `prop:chain-regular`,
  `lem:label-data-background`, `lem:label-data-real`(i), `lem:operation-tests`,
  `def:box-fluctuation`(iv).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Label.IsSmallOld SupportField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **At the fields of a term the data of the Wilson tail agree near the complement of `X`** (Core,
the proof of `lem:component-hypotheses`(ii)): there is `c > 0`, depending on `G`, `r_G` and `L`,
with the following property.  Let `prop:chain-regular` hold at the fields of a term
(`IsChainRegularTerm`) with a constant `a > 0` of the data such that `a ≤ ε₁` and `B₃a ≤ α₀`, and
let the data of the label be within `α₁` of the averages of `U_{1,2}` in the gauge `v` of the boxes
(`HasThirdLinkBound`).  Let `V_n` be a field after the operation, `U` a continuation of the new
background `U_n`, `X` a treated component, `F` a field which is `V` next to `W_h`, and `ZX` a centre
of the recursion of `def:label-data` at `U` for the data `V^v` (`IsLabelDataCentre`).  Then

* the recursion gives the data of the stages at `V^v` (`RecoversStages`);
* the averages of the background `U^{(0)}_n` of the term, transformed by `v` at the centres of the
  blocks, the data `𝖵^{(0)}_X` and the background `V^r_Λ` of the box of `X` at `V_n` agree with the
  averages of `U` near the complement of `X` (`WilsonTailDataAgree`). -/
theorem Label.RChoice.IsChainRegularTerm.exists_wilsonTailDataAgree {r : ℝ} (hr : G.IsLogRadius r)
    (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n}
      {P : ROperationParams} {𝔫 : StageNumbers C G}, 𝔫.cubeTest.r = r → ∀ {hL : 28 ≤ C.L}
      {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
      {K' : MinimiserConstants G 𝔫.cubeTest.r C.L} {Kd : BackgroundFieldNumbers}
      {Kc : CriticalExpansionNumbers} {eMc : ℕ} {ε₁ α₀ α₁ a c' : ℝ}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s B₃ ϑ εp εb α : ℝ}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Vt : GField G (C.cellNum n)}
      {V W₀ : Data G C.toScales} {v : Site C.size → G.carrier}
      {Θ : Finset (C.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (C.cellNum j)},
      0 < a → a ≤ ε₁ → K'.B₃ * a ≤ α₀ →
      RChoice.IsChainRegularTerm 𝔫 R s hρ hL B₃ ϑ εp εb α a z Vt V K' Kd ε₁ α₀ Θ v W₀ →
      RChoice.HasThirdLinkBound hρ 𝔫.toBoundaryParams hL
        ((ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V).gauge v) W₀ (V.gauge v)
        α₁ →
      ∀ {PN : PropagatorNumbers C.L K'.R₂},
      K'.IsChainNumbers 𝔫.cubeTest.hr 𝔫.cubeTest.hG PN Kd Kc c c' →
      K'.IsStageSetting 𝔫.cubeTest.hr 𝔫.cubeTest.hG eMc c' 𝔫 P n →
      Kc.IsSmall C.L (C.L ^ 𝔫.cubeTest.eMc) K'.M₁ α₀ α₁ →
      ∀ {Vn : GField G (C.cellNum n)}, ρ.IsOperationField (P := P) 𝔫 R s V Vn →
      ∀ {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated) {U : GField G C.size},
      restrict (ℓ.chainNewSupport ρ.treated) U = ρ.chainNewMember 𝔫.toBoundaryParams hL hρ
        (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) Vn →
      ∀ {F : Data G C.toScales}, (∀ i (hi : i ≤ C.k), ∀ b ∈ ℓ.toDomainSeq.layerBonds i hi,
        b ∈ C.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → F i b.1 b.2 = V i b.1 b.2) →
      ∀ {ZX : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      (hρ X hX).IsLabelDataCentre hL 𝔫 (V.gauge v) (F.gauge v) (C.complexAverages U.toConfig n)
        (ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages U.toConfig n)) ZX →
      (hρ X hX).RecoversStages hL 𝔫 (V.gauge v) ZX.data ∧
        ℓ.WilsonTailDataAgree P.toOperationParams X 𝔫.toBoundaryParams U
          (Data.averages 𝔫.cubeTest.hr
            ((ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V).gauge (ℓ.toDomainSeq.cellGauge v)))
          ((hρ X hX).realLabelData hL 𝔫 ZX.data ZX.coord 0)
          (ℓ.boxBackgroundAt P X 𝔫 (R X) s Vn) := by
  obtain ⟨c₁, hc₁, H₁⟩ := RChoice.ChainHyp.exists_wilsonTailDataAgree hr L
  obtain ⟨c₂, hc₂, Havg⟩ := RChoice.ChainHyp.exists_complexAverages_eq_stageData hr L
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, ?_⟩
  intro C hCL n ℓ P 𝔫 h𝔫 hL ρ hρ K' Kd Kc eMc ε₁ α₀ α₁ a c' R s B₃ ϑ εp εb α z Vt V W₀ v Θ ha haε
    haα H hthird PN hN hO hK Vn hVn X hX U hU F hF ZX hZ
  have hn : n ≠ 0 := Nat.ne_zero_of_lt (hρ X hX).oldOrder_lt
  have hv := H.isGaugeOfBoxes.eq_one_of_notMem
  have Hinv := H.chainInvariantHyp Vn hVn
  rw [← (show 𝔫.toBoundaryParams.M₁ = K'.M₁ from Hinv.isOfMinimiser.M₁_eq)] at hK
  have Hc := RChoice.ChainHyp.mk (Hinv.gauge v hv) H.chainCutHyp hK
  have hmin := hO.minimiserSetting.isMinimalOrbit
  have hεa := Hc.ε₁_le_a₁v
  have hB₃ε : K'.B₃ * ε₁ ≤ min c₁ c₂ := (mul_le_mul_of_nonneg_left
    (hεa.trans_eq Hinv.isOfMinimiser.a₁v_eq) K'.B₃_nonneg).trans hN.B₃_mul_a₁v_le
  -- the hypotheses of the third link, in the gauge of the boxes
  have H₀ := RChoice.thirdLinkHyp_chainOldData (W₀ := W₀) (α₁ := 2) hρ hL hO.minimiserSetting hn
    ha.le (haε.trans hεa) haε haα H.isRegularData fun i _ b _ _ ↦ by
      refine (norm_sub_le _ _).trans ?_
      rw [CStarRing.norm_of_mem_unitary (G.unitary _ (Subtype.prop _)), norm_one]
      norm_num
  obtain ⟨W, hW⟩ := Hinv.isOfMinimiser.exists_support_toDomainSeq_eq_supportPlus ℓ
  have HU := (hW ▸ Hinv.isOfMinimiser.minimiserHyp hmin
    𝔫.toBoundaryParams.eMc_le_eM _ W).toMinimiserUniquenessHyp
  have hU' := hU.trans (RChoice.chainNewMember_gauge 𝔫.toBoundaryParams hL hρ (fun x hx ↦
    hv x fun hx' ↦ hx (hρ.treatedBoxRegion_subset_treatedRegion hx')) _ Vn).symm
  -- the averages of `U` on the bonds in `X` with no end in the box are those of the last stage
  have havg := Havg hCL h𝔫 Hc hmin (hB₃ε.trans (min_le_right _ _)) hU' hX (V₀ := V.gauge v)
    fun b hb ↦ by
      rw [← chainOldData_gauge]
      exact (AreSmallOld.chainOldData_of_mem_bondsMeeting hρ hX ℓ.ord_le
        (Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_outerBonds.1 hb).1)).symm
  have hR := MinimiserConstants.IsStageFieldConstant.recoversStages _ hL hN.isStageFieldConstant hO
    havg
    (H.isGaugeOfBoxes.labelDataHyp X hX _ (fun b hb ↦ by
      have h := havg b hb
      rwa [stageData_gauge, Data.gauge_apply_of_notMem_bondsMeeting hv _
        (AreSmallOld.notMem_bondsMeeting_treatedBoxRegion hρ hX hb)] at h) F hF) hZ
  refine ⟨hR, ?_⟩
  have hbg : ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 (V.gauge v) =
      (ℓ.backgroundField 𝔫.cubeTest 𝔫.𝔱 V).gauge (ℓ.toDomainSeq.cellGauge v) :=
    backgroundField_gauge HU (H.isRegularData.mono (haε.trans hεa)) v
  rw [← hbg]
  refine H₁ hCL h𝔫 Hc (H₀.gauge HU hεa v hthird) hmin (hB₃ε.trans (min_le_left _ _)) hU' hX
    hZ.data_eq (fun i hi b hb hbX ↦ ?_) (R X) s
  rw [hZ.coord_eq]
  exact hR.data_zero_eq i hi b hb hbX

/-! ### The data of the label -/

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {c₉ aStar β γ₀ : ℝ} {a : AdmissibleConstants} {M : ℕ}
  {S : ParameterSystem} {ĝ : ℕ → ℝ} {𝔫 : StageNumbers S.toCubeSystem G} {n : ℕ}
  {ℓ : Label S.toCubeSystem n} {P : ROperationParams} {c : ℝ} {V : Data G S.toScales}

/-- **The data `𝖵^{(0)}_X` at the new background are regular with `2a_⋆`** (Core,
`lem:label-data-real`(i), as used in `lem:component-hypotheses`(ii)), for the sequence of the label
localised to a treated component `X`: let `v` be a transformation into the gauge of the boxes, let
`Π^Θ_X` and the test function `χ_n` in `X` not vanish at the data `V` of the label, and let the
recursion of `def:label-data` from the data `W` give the data of the stages at `V^v`
(`RecoversStages`, `lem:label-data-background`).  Then the data formed with `W` and the coordinates
at `V^v` are those of `U^{(0)}_{n,X}` at `V^v`. -/
theorem MinimiserConstants.IsOperationTestsConstants.isRegularData_labelSeqOn
    (h : K.IsOperationTestsConstants hr hG eMc c₉ aStar a β M γ₀)
    (hadm : S.IsAdmissible a ĝ) (hM : S.M = M) (hγ : ĝ S.k ≤ γ₀) {hL : 28 ≤ S.L}
    (hnum : 𝔫.HasSystemNumbers n) (hβ : P.β = β) (hκ : S.κs ≤ P.β / 4) (haStar : P.aStar = aStar)
    (hdepth : P.depth = S.depth a ĝ n) (hδ' : ∀ i ≤ n, P.δ' i = a.opThreshold ĝ i)
    (hc : K.IsStageFieldConstant hr hG c) (hO : K.IsStageNumbers hr hG eMc c 𝔫 P n)
    {ρ : ℓ.RChoice} {hρ : ρ.TreatsSmallOld P.toOperationParams}
    {R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
    {z : Finset (S.pi n ℓ.ord_le).Idx → BoxPairCentre S.toCubeSystem n G}
    {Θ : Finset (S.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (S.cellNum j)}
    {v : Site S.size → G.carrier}
    (hv : RChoice.IsGaugeOfBoxes hρ hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) z V Θ v)
    {X : Finset (S.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.treated)
    (hΘ : (hρ X hX).operationGaugeProduct hL 𝔫 (R X) (c₉ * (S.M : ℝ)⁻¹ ^ 10) V (Θ X) ≠ 0)
    (hχ : 𝔫.cubeTest.testProduct n ℓ.ord_le 𝔫.κs (𝔫.ε n)
      ((S.pi n ℓ.ord_le).unionSites X ∩ (S.r n ℓ.ord_le).unionSites
        (Cubes.enlargeIter 4 ((S.r n ℓ.ord_le).inner (ℓ.Ω n))))
      (ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n) ≠ 0)
    {W : Data G S.toScales} (hW : (hρ X hX).RecoversStages hL 𝔫 (V.gauge v) W) :
    IsRegularData 𝔫.cubeTest.hr
      (ℓ.labelSeqOn 𝔫.toBoundaryParams ((S.pi n ℓ.ord_le).unionSites X))
      ((S.pi n ℓ.ord_le).unionSites X)
      ((hρ X hX).realLabelData hL 𝔫 W ((hρ X hX).labelCoordinates hL 𝔫 (V.gauge v)) 0)
      (2 * P.aStar) := by
  have H := hO.minimiserSetting.minimiserHyp_stageLocalSeq (hρ X hX) hL 0
  have hreg := h.isRegularData_stageLocalData (m := 0) hadm hM hγ hnum hβ hκ haStar hdepth hδ'
    hc hO ((hv.operationGaugeProduct_eq X hX _ fun _ _ _ ↦ rfl).trans_ne hΘ) (by
      rw [stageData_gauge, Data.gauge_apply_of_le _ _ ℓ.ord_le, CubeTestParams.testProduct_gauge]
      exact hχ) (P.oldOrder_le n)
  exact (hρ X hX).stageLocalSeq_zero hL 𝔫 ▸
    ((hW.data_eqOnLayers 0 (P.oldOrder_le n)).isRegularData_iff H.two_mul_L_le H.hasCollar).2 hreg

end CoreLean.WilsonLoop
