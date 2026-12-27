module

public import CoreLean.WilsonLoop.Core.LabelDataNewBackground
public import CoreLean.WilsonLoop.Core.RegularDataPerturbation
public import CoreLean.WilsonLoop.Core.StepMoveField

/-!
# The data of the label at a real pair are regular

`lem:label-data-real`(i) of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) says that the data
`𝖵^{(m)}_X[U]` of `def:label-data` at a real pair are regular at every stage `m`.  This file has the
step from `m + 1` to `m`, for all real data and coordinates, and the statement at the new
background, where the tests of the operation do not vanish.

The step does not follow the proof of the Core.  The data of the stage `m` are the averages of the
minimal configuration `c^{(m+1)}_X` on the bonds of the layers of `𝒮^X_m`, multiplied on `𝖻(D_j)`
with `e^{iB'}`, `‖B'‖ ≤ K_sc ‖g_jB_j‖`.  These averages are regular (`lem:two-minimisers`(i)), and
data near regular data are regular (`exists_isRegularData_of_deviationOnLayersLe`).

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_isCoordinateSetting_localReferenceField`: the
  reference field of a stage is a setting of `thm:fluctuation-coordinates`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_deviationOnLayersLe_realStageStep`: one step changes
  the averages of the minimal configuration by a multiple of the coordinates; off the bonds of
  `𝖻(D_j)` it does not change them (`Label.IsSmallOld.realStageStep_apply_eq_averages`).
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_isRegularData_realStageStep`: one step gives regular
  data.
* `CoreLean.WilsonLoop.Label.IsSmallOld.RecoversStages.isRegularData_realLabelData_succ`: the data
  of the stages `m ≥ 1` at the new background, with the constant `2a_⋆` of the Core.
* `CoreLean.WilsonLoop.Label.IsSmallOld.exists_isRegularData_realLabelData`: the data of every stage
  at the new background, with one constant for all.

## Implementation notes

* **The constant.**  The Core has `2a_⋆` at every stage.  Here the stages `m ≥ 1` have it, by the
  test `𝟏^{(m)}_X` in `φ_{m-1}`
  (`Label.IsSmallOld.RecoversStages.isRegularData_realLabelData_succ`), and the stage `0` has
  `A(2B₃a_⋆ + 4δ'_h)`, by one step.  For small couplings the stage `0` has `2a_⋆` too, by
  `lem:operation-tests` (`MinimiserConstants.IsOperationTestsConstants.isRegularData_labelSeqOn`).
* **General real fields.**  The lemma of the Core is for real fields at which the tests may vanish.
  There the step loses a factor `A B₃` at each stage, and the number of the stages is the depth `N`
  of the operation, which is not bounded as the coupling decreases.  The Core avoids the loss by the
  plaquettes of the configurations, part (ii) of the lemma, whose proof uses
  `lem:two-minimisers`(ii); that step is in `Core/LabelDataStep.lean`.  The statement for these
  fields is `HasSupportMovedMinimiser.exists_isRegularData_realLabelData`.
* **The test `χ^{(0)}_X`** does not enter: it bounds the plaquettes of the data of the label away
  from the old region only.

## References

* Core, `lem:label-data-real`(i), `def:label-data`(iii), `eq:label-data`, `lem:two-minimisers`(i),
  `prop:unit-linearising`(ii), `eq:stage-factors`, `lem:label-data-background`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.Label.IsSmallOld

open GaugeGroup SupportField

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ}
  {ℓ : Label C n}

/-! ### One step -/

variable [NeZero N] {r : ℝ}

/-- **The local minimal configuration of a stage is regular and has the data** (Core,
`thm:minimiser`(i), `def:label-data`(ii)): for data `V` which are regular on `X` for `𝒮^X_m` with a
constant `0 ≤ a ≤ a^v_1` it lies in `𝔘_X(B₃a)`, and its averages on the bonds of the layers in `X`
are `V`. -/
theorem localMinimiser_mem_regularFields_inter_fieldsWithData {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ}
    {K : MinimiserConstants G r L} {eMc : ℕ} {𝔫 : StageNumbers C G}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {m : ℕ}
    {V : Data G C.toScales} {a : ℝ} (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hV : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
      V a) :
    hX.localMinimiser hL 𝔫 m V ∈
      regularFields (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.hG
        (K.B₃ * a) ∩ fieldsWithData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m)
          ((C.pi n ℓ.ord_le).unionSites X) V := by
  have H := hS.minimiserHyp_stageLocalSeq hX hL m
  have hU := H.axialMinimiser_mem 𝔫.𝔱 (haK.trans hS.a₁v_eq.ge) hV
  rwa [← H.toMinimiserUniquenessHyp.measurableAxialMinimiser_eq, max_eq_left ha] at hU

/-- **The data of a stage off the variables of its integral** (Core, `def:label-data`(iii),
`eq:label-data`): on the bonds of the layers of `𝒮^X_m` with both ends in `X` which are not in
`𝖻(D_j)`, `j = h + m`, the data of the stage `m` at real coordinates `B` are the averages of the
minimal configuration for the data `V` of the stage `m + 1`.  On `𝖻(D_j)` they are near them
(`exists_deviationOnLayersLe_realStageStep`). -/
theorem realStageStep_apply_eq_averages {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ}
    {K : MinimiserConstants G r L} {eMc : ℕ} {𝔫 : StageNumbers C G}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) {P : OperationParams}
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {m : ℕ}
    (hm : P.oldOrder n + m < n) {V : Data G C.toScales} {a : ℝ} (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hV : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1))
      ((C.pi n ℓ.ord_le).unionSites X) V a)
    (B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds → LieSpace 𝔫.cubeTest.hG)
    {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)}
    (hb : b ∈ (hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
    (hbX : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X))
    (hbD : (⟨i, b⟩ : C.toScales.Bond) ∉ ℓ.stageVariableBonds P X (P.oldOrder n + m) hm) :
    hX.realStageStep hL 𝔫 m hm B V i b.1 b.2 = Data.averages 𝔫.cubeTest.hr
      ((hX.localMinimiser hL 𝔫 (m + 1) V).extend V.background) i b.1 b.2 := by
  obtain ⟨hb₁, hb₂⟩ := Scales.mem_bondsWithin.1 hbX
  rcases hX.mem_stageFineBonds_or_realStageStep_apply hL 𝔫 hm B V hi hb with
    ⟨rfl, hfine⟩ | ⟨-, hb', heq⟩
  · exact absurd (mk_mem_stageVariableBonds.2 hfine) hbD
  · exact heq.trans ((congrFun₂ (Data.averages_apply_of_le _ _ hi) _ _).trans
      ((localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK hV).2
        i hi b hb' hb₁ hb₂)).symm

/-- **The reference field of a stage at a real pair is a setting of the coordinates** (Core,
`lem:stage-coordinates`(i), the proof of `lem:label-data-real`(i)).  There is `c > 0`, depending on
`G`, `r_G` and `L` only, with the following property.  Let `thm:minimiser` hold at the numbers of
the tests, and let `V` be data with values in `G` which are regular on `X` for `𝒮^X_{m+1}` with a
constant `0 ≤ a ≤ a^v_1`, `B₃a ≤ c`.  Then `M^j(U^{ax}_X(V))`, `j = h + m`, is in the setting of
`thm:fluctuation-coordinates` on the sets of the stage, with the fixed field `V_j`. -/
theorem exists_isCoordinateSetting_localReferenceField (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {hG : G.LieInput} {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
      (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n) {V : Data G C.toScales} {a : ℝ},
      0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ c →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) ((C.pi n ℓ.ord_le).unionSites X)
        V a →
      IsCoordinateSetting G 𝔫.cubeTest.r (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm)
        ((V (P.oldOrder n + m)).cast (ℓ.cellNum_eq_of_lt hm)).toConfig
        ((hX.localReferenceField hL 𝔫 m hm V).cast (ℓ.cellNum_eq_of_lt hm)).toConfig := by
  obtain ⟨β, hβ, hset⟩ := DomainSeq.exists_isCoordinateSetting_fieldAverage G r L
  refine ⟨β, hβ, ?_⟩
  intro hG K eMc C 𝔫 hS n ℓ P X hX hL m hm V a ha haK hac hV
  have H := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
  have hU := localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK hV
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have hpart := hX.isPartOfStep_stageLocalSeq hL 𝔫 hm
  exact (hset 𝔫.cubeTest.hr rfl _ H.two_mul_L_le (hm.trans_le ℓ.ord_le)
    (fun c hc ↦ H.hasCollar.bondCells_subset H.two_mul_L_le _ (by omega) le_rfl hc)
    𝔫.cubeTest.hG (mul_nonneg K.B₃_nonneg ha) hac hU.1 hU.2).mono hpart.coarse_subset_coarse
      hpart.fixedBonds_subset fun _ _ ↦ rfl

/-- **One step changes the averages of the minimal configuration by the size of the coordinates**
(Core, `eq:label-data`, `prop:unit-linearising`(ii)).  There are `c > 0` and `A ≥ 1`, depending on
`G`, `r_G` and `L` only, with the following property.  Let `thm:minimiser` hold at the numbers of
the tests, let `V` be data with values in `G` which are regular on `X` for `𝒮^X_{m+1}` with a
constant `0 ≤ a ≤ a^v_1`, `B₃a ≤ c`, and let the coordinates `B = g_jB_j` of the stage have
`‖B‖_∞ ≤ δ ≤ c`.  Then the data `eq:label-data` of the stage `m` deviate from the averages of the
minimal configuration for `V` by at most `Aδ` on the bonds of the layers of `𝒮^X_m` in `X`.  Off the
bonds of `𝖻(D_j)` they are these averages (`realStageStep_apply_eq_averages`). -/
theorem exists_deviationOnLayersLe_realStageStep (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
      (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n) {V : Data G C.toScales} {a δ : ℝ},
      0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ c → δ ≤ c →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) ((C.pi n ℓ.ord_le).unionSites X)
        V a →
      ∀ {B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds →
        LieSpace 𝔫.cubeTest.hG}, ‖lieForm 𝔫.cubeTest.hG _ B‖ ≤ δ →
      (hX.realStageStep hL 𝔫 m hm B V).DeviationOnLayersLe (hX.stageLocalSeq hL 𝔫 m)
        ((C.pi n ℓ.ord_le).unionSites X) (Data.averages 𝔫.cubeTest.hr
          ((hX.localMinimiser hL 𝔫 (m + 1) V).extend V.background)) (A * δ) := by
  obtain ⟨β, hβ, hset⟩ := exists_isCoordinateSetting_localReferenceField hr L
  by_cases hL0 : 0 < L
  swap
  · refine ⟨1, 1, one_pos, le_rfl, fun hS ↦ absurd (hS.L_eq ▸ Scales.L_pos _) hL0⟩
  have hu := unitConst_pos hr.pos hL0
  have ha₇ := unitFixedRadius_pos hr.pos hL0
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 1 + 2 * L ^ 3 * unitConst r L := ⟨_, rfl⟩
  have hQ₁ : 1 ≤ Q := by rw [hQ]; have : 0 ≤ 2 * (L : ℝ) ^ 3 * unitConst r L := by positivity
                         linarith
  refine ⟨min β (unitFixedRadius r L / Q), 7 / 6 * Q, by positivity, by linarith, ?_⟩
  intro K eMc C 𝔫 hS n ℓ P X hX hL m hm V a δ ha haK hac hδc hV B hB
  have haβ := hac.trans (min_le_left _ _)
  have hδQ := hδc.trans (min_le_right _ _)
  rw [le_div_iff₀' (by positivity)] at hδQ
  -- the reference field is a setting of the coordinates
  have hsetting := hset hS hX hL hm ha haK haβ hV
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  have hj := (hm.trans_le ℓ.ord_le).le
  have h3 : 3 ≤ C.cellNum (P.oldOrder n + m + 1) := C.three_le_cellNum_succ (hm.trans_le ℓ.ord_le)
  have hC := (hsetting.norm_unitProj_le 𝔫.cubeTest.hr C.odd_L (by omega)
    (lieForm 𝔫.cubeTest.hG _ B)).trans
      ((mul_le_mul_of_nonneg_left hB (hQ ▸ by linarith)).trans (hQ ▸ hδQ))
  have hform := hsetting.norm_linearisedForm_le_mul 𝔫.cubeTest.hr C.odd_L (by omega) hC
  rw [← (IsRealCoordinateSetting.of_gField hsetting).lieForm_linearisedField 𝔫.cubeTest.hr C.odd_L
    (by omega) hC, ← hQ] at hform
  -- the data of the stage deviate from the averages by at most `(7/6) Q δ`
  intro i hi b hb hb₁ hb₂
  by_cases hbD : (⟨i, b⟩ : C.toScales.Bond) ∈ ℓ.stageVariableBonds P X (P.oldOrder n + m) hm
  · obtain ⟨b, hfine, ⟨⟩⟩ := hbD
    have hfine' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈
        (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).fine := by
      rw [hX.fine_stageCoordinateSets]
      exact mem_map_of_mem _ hfine
    have e : hX.realStageStep hL 𝔫 m hm B V (P.oldOrder n + m) b.1 b.2 =
        LieSpace.expChart ((1 : ℝ) • linearisedField 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _
          ((hX.localReferenceField hL 𝔫 m hm V).cast (ℓ.cellNum_eq_of_lt hm)).toConfig B
            ⟨_, hfine'⟩) *
        Data.averages 𝔫.cubeTest.hr ((hX.localMinimiser hL 𝔫 (m + 1) V).extend V.background)
          (P.oldOrder n + m) b.1 b.2 := by
      rw [one_smul, Data.averages_apply_of_le _ _ hj]
      refine (stageFieldData_apply_of_mem hfine').trans ?_
      rw [fluctCoord_apply]
      exact congrArg _ (GField.cast_apply_cast (ℓ.cellNum_eq_of_lt hm) _ b.1 b.2)
    refine (bondDeviation_le_of_apply_eq_expChart_mul e).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [abs_one, one_mul]
    refine ((norm_lieForm_le_iff (norm_nonneg _)).1 le_rfl ⟨_, hfine'⟩).trans (hform.trans ?_)
    exact mul_le_mul_of_nonneg_left hB (by linarith)
  · rw [bondDeviation_congr (realStageStep_apply_eq_averages hS hX hL hm ha haK hV B hi hb
      (Scales.mem_bondsWithin.2 ⟨hb₁, hb₂⟩) hbD) rfl, bondDeviation_self]
    exact zero_le

/-- **One step of the data of the label at a real pair gives regular data** (Core,
`lem:label-data-real`(i), from `m + 1` to `m`).  There are `c > 0` and `A ≥ 1`, depending on `G`,
`r_G` and `L` only, with the following property.  Let `thm:minimiser` hold at the numbers of the
tests, let `V` be data with values in `G` which are regular on `X` for `𝒮^X_{m+1}` with a constant
`0 ≤ a ≤ a^v_1`, `B₃a ≤ c`, and let the coordinates `B = g_jB_j` of the stage have `‖B‖_∞ ≤ δ ≤ c`.
Then the data `eq:label-data` of the stage `m` are regular on `X` for `𝒮^X_m` with the constant
`A(B₃a + δ)`. -/
theorem exists_isRegularData_realStageStep (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → ∀ {n : ℕ} {ℓ : Label C n}
      {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
      (hL : 28 ≤ C.L) {m : ℕ} (hm : P.oldOrder n + m < n) {V : Data G C.toScales} {a δ : ℝ},
      0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ c → δ ≤ c →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) ((C.pi n ℓ.ord_le).unionSites X)
        V a →
      ∀ {B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds →
        LieSpace 𝔫.cubeTest.hG}, ‖lieForm 𝔫.cubeTest.hG _ B‖ ≤ δ →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
        (hX.realStageStep hL 𝔫 m hm B V) (A * (K.B₃ * a + δ)) := by
  obtain ⟨c₁, Q, hc₁, hQ, hstep⟩ := exists_deviationOnLayersLe_realStageStep hr hG L
  obtain ⟨c₀, C₀, hc₀, hC₀, hpert⟩ := exists_isRegularData_of_deviationOnLayersLe hr hG L
  by_cases hL0 : 0 < L
  swap
  · refine ⟨1, 1, one_pos, le_rfl, fun hS ↦ absurd (hS.L_eq ▸ Scales.L_pos _) hL0⟩
  have hs := regAvgSmallConst_pos (G := G) hr.pos hL0
  have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL0)
  -- the factor of the regular data before `C₀`
  obtain ⟨T, hT, hT₁, hT₂⟩ : ∃ T : ℝ, 1 ≤ T ∧ 2 * (L : ℝ) ^ 2 ≤ T ∧ Q ≤ T :=
    ⟨2 * (L : ℝ) ^ 2 + Q, by linarith, by linarith, by linarith⟩
  refine ⟨min c₁ (min (regAvgSmallConst G r L / (L : ℝ) ^ 2) (c₀ / (2 * T))), C₀ * T,
    by positivity, one_le_mul_of_one_le_of_one_le hC₀ hT, ?_⟩
  intro K eMc C 𝔫 hS n ℓ P X hX hL m hm V a δ ha haK hac hδc hV B hB
  -- the data of the stage are near the averages of the minimal configuration
  have hdev := hstep hS hX hL hm ha haK (hac.trans (min_le_left _ _)) (hδc.trans (min_le_left _ _))
    hV hB
  simp only [le_min_iff] at hac hδc
  obtain ⟨-, has, hac₀⟩ := hac
  obtain ⟨-, -, hδc₀⟩ := hδc
  rw [le_div_iff₀' (by positivity)] at has hac₀ hδc₀
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hB
  have H₀ := hS.minimiserHyp_stageLocalSeq hX hL m
  have hU := localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK hV
  obtain rfl := hS.L_eq
  obtain rfl := hS.r_eq
  -- these averages are regular for `𝒮^X_m`
  have havg := isRegularData_averages_extend_of_mem_regularFields 𝔫.cubeTest.hr
    (hX.stageLocalSeq hL 𝔫 m) H₀.two_mul_L_le H₀.hasCollar (hX.stageLocalSeq hL 𝔫 (m + 1))
    (hX.stageLocalSeq_Ω_subset_succ hL 𝔫 m) subset_rfl 𝔫.cubeTest.hG hα has hU.1 V.background
  -- both constants are at most `T (B₃a + δ)`
  have h₁ : 2 * ((C.L : ℝ) ^ 2 * (K.B₃ * a)) ≤ T * (K.B₃ * a + δ) := by nlinarith
  have h₂ : Q * δ ≤ T * (K.B₃ * a + δ) := by nlinarith
  have hW := hpert rfl _ H₀.two_mul_L_le (hS.stageSupport hX hL m)
    (by have := K.two_le_eM₁; omega)
    (by have := K.twentyOne_mul_le_R₂; have := C.L_pos; omega)
    (by positivity : 0 ≤ T * (K.B₃ * a + δ)) (by linarith) (havg.mono h₁)
    (hdev.mono h₂ subset_rfl)
  rwa [← mul_assoc] at hW

/-! ### The new background -/

/-- **The data of the stages `m ≥ 1` at the new background are regular with the constant `2a_⋆` of
the Core** (`lem:label-data-real`(i), at the fields of `lem:label-data-background`): they are the
data of `U^{(m)}_{n,X}` (`RecoversStages`), and the test `𝟏^{(m)}_X` in `φ_{m-1} ≠ 0` says that
these are regular (`isRegularData_stageData_succ_of_stageFactor_ne_zero`). -/
theorem RecoversStages.isRegularData_realLabelData_succ {hr : G.IsLogRadius r} {hG : G.LieInput}
    {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {R : SignedPerm (Fin 4)} {s : ℝ}
    {V W : Data G C.toScales} {F : (j : ℕ) → Form1 N (C.cellNum j)}
    (hW : hX.RecoversStages hL 𝔫 V W) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (hΘ : hX.operationGaugeProduct hL 𝔫 R s V F ≠ 0) {m : ℕ} (hm : P.oldOrder n + m < n) :
    IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 (m + 1)) ((C.pi n ℓ.ord_le).unionSites X)
      (hX.realLabelData hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) (m + 1)) (2 * P.aStar) := by
  have H := hS.minimiserHyp_stageLocalSeq hX hL (m + 1)
  rw [(hW.data_eqOnLayers (m + 1) hm).isRegularData_iff H.two_mul_L_le H.hasCollar]
  exact isRegularData_stageData_succ_of_stageFactor_ne_zero
    (stageFactor_ne_zero_of_operationProduct_ne_zero hΘ hm)

/-- **The data of the label at the new background are regular at every stage** (Core,
`lem:label-data-real`(i), at the fields of `lem:label-data-background`).  There are `c > 0` and
`A ≥ 1`, depending on `G`, `r_G` and `L` only, with the following property.  Let `thm:minimiser`
hold at the numbers of the tests, with `2a_⋆ ≤ a^v_1`, `2B₃a_⋆ ≤ c` and `4δ'_h ≤ c`.  Let
`Π^Θ_X ≠ 0` at the field `V` of the label, and let the recursion of `def:label-data` from the data
`W` give the data of the stages at `V` (`RecoversStages`).  Then for every `m` with `h + m ≤ n` the
data `𝖵^{(m)}_X` are regular on `X` with the constant `A(2B₃a_⋆ + 4δ'_h)`.

**The constant of the Core** is `2a_⋆`.  The stages `m ≥ 1` have it: for them use
`RecoversStages.isRegularData_realLabelData_succ`, which has no condition on `a_⋆` and `δ'_h`.  Only
the stage `0` has the larger constant, being one step from the stage `1`
(`exists_isRegularData_realStageStep`), with the coordinates `g_hB_h`, which are at most `4δ'_h` as
`χ'_h ≠ 0`.  The statement has one constant for all `m`, as the centre of the recursion of
`def:label-data` has one. -/
theorem exists_isRegularData_realLabelData (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c A : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem}
      {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 0 < 𝔫.κs → 𝔫.κs ≤ 1 / 4 →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      {hX : ℓ.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L},
      2 * P.aStar ≤ K.a₁v → K.B₃ * (2 * P.aStar) ≤ c → 4 * P.δ' (P.oldOrder n) ≤ c →
      ∀ {R : SignedPerm (Fin 4)} {s : ℝ} {V W : Data G C.toScales}
      {F : (j : ℕ) → Form1 N (C.cellNum j)}, hX.operationGaugeProduct hL 𝔫 R s V F ≠ 0 →
      hX.RecoversStages hL 𝔫 V W → ∀ {m : ℕ}, P.oldOrder n + m ≤ n →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) ((C.pi n ℓ.ord_le).unionSites X)
        (hX.realLabelData hL 𝔫 W (hX.labelCoordinates hL 𝔫 V) m)
          (A * (K.B₃ * (2 * P.aStar) + 4 * P.δ' (P.oldOrder n))) := by
  obtain ⟨c, A, hc, hA, hstep⟩ := exists_isRegularData_realStageStep hr hG L
  by_cases hL0 : 0 < L
  swap
  · refine ⟨1, 1, one_pos, le_rfl, fun hS ↦ absurd (hS.L_eq ▸ Scales.L_pos _) hL0⟩
  have ha₈ := fluctCoordRadius_pos hr.pos hL0
  refine ⟨min c (4 * (fluctCoordRadius r L / (5 * Real.pi))), A, by positivity, hA, ?_⟩
  intro K eMc C 𝔫 hS hκ hκ' n ℓ P X hX hL haK hac hδc R s V W F hΘ hW
  have ha : 0 ≤ 2 * P.aStar := by have := P.aStar_pos; linarith
  have hδ : 0 ≤ 4 * P.δ' (P.oldOrder n) := by have := P.δ'_pos (P.oldOrder n); linarith
  intro m hm
  rcases m with _ | m
  · have hm₀ : P.oldOrder n + 0 < n := hX.oldOrder_lt
    rw [hX.realLabelData_of_lt hL 𝔫 hm₀]
    refine hstep hS hX hL hm₀ ha haK (hac.trans (min_le_left _ _)) (hδc.trans (min_le_left _ _))
      (hW.isRegularData_realLabelData_succ hS hΘ hm₀)
      (norm_lieForm_labelCoordinates_le hκ hκ' V hm₀ ?_
        (stageDeviationTest_ne_zero_of_operationGaugeProduct_ne_zero hΘ hm₀))
    obtain rfl := hS.L_eq
    obtain rfl := hS.r_eq
    have := hδc.trans (min_le_right _ _)
    rw [add_zero]
    linarith
  · refine (hW.isRegularData_realLabelData_succ hS hΘ hm).mono ?_
    calc 2 * P.aStar ≤ K.B₃ * (2 * P.aStar) := le_mul_of_one_le_left ha K.one_le_B₃
      _ ≤ K.B₃ * (2 * P.aStar) + 4 * P.δ' (P.oldOrder n) := le_add_of_nonneg_right hδ
      _ ≤ _ := le_mul_of_one_le_left
        (add_nonneg (mul_nonneg K.B₃_nonneg ha) hδ) hA

end CoreLean.WilsonLoop.Label.IsSmallOld
