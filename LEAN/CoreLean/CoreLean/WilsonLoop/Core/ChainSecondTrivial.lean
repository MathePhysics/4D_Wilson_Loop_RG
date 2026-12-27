module

public import CoreLean.WilsonLoop.Core.ChainFirstTrivial
public import CoreLean.WilsonLoop.Core.ChainSecondConfig
public import CoreLean.WilsonLoop.Core.ChainSecondMaps
public import CoreLean.WilsonLoop.Core.TreatedBoxRegion

/-!
# The hypotheses of the second configuration at the trivial field

The hypotheses of `prop:second-configuration` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) on the reference field, the centres, the base, the forms
and the pair, `Label.AreSmallOld.IsSecondCentre` and `Label.AreSmallOld.IsSecondArgument`, hold at
the trivial field, together with those of `prop:first-configuration`.

## Main statements

* `isBoxFrame_one`: the trivial frame of a box.
* `MinimiserConstants.IsMinimalOrbit.minimiserHyp_secondSetting`: `thm:minimiser` for the refinement
  of the old sequence on `Y₂ ∖ 𝒲₂`.
* `Label.AreSmallOld.boxPairReferenceAt_one`: the reference data of the box at the centre `1`.
* `Label.AreSmallOld.exists_isSecondCentre_isSecondArgument_one`.

## References

* Core, `prop:second-configuration`, `eq:second-smallness`, `def:box-pair`(iv).
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks LatticeKappa LatticePaths SequenceIndex Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [NeZero N] [CompactSpace G.carrier] in
/-- **The trivial configuration has a trivial frame in every box** (Core,
`prop:second-configuration`(b)). -/
theorem isBoxFrame_one {S : Scales} {n : ℕ} {β t : ℝ} (ht : 0 ≤ t) (Λ : Finset (Site S.size)) :
    IsBoxFrame S G n β t Λ 1 1 0 where
  gauge_mem _ _ := one_mem _
  form_mem _ _ := G.zero_mem_lie
  gauge_eq _ _ := by simp [Config.gauge]
  norm_le _ _ := by simpa using ht
  unitNorm_le _ _ := by rwa [unitNorm_zero]
  gradIncrement_le _ _ _ _ _ _ _ := by
    rw [gradIncrement_zero, mul_zero]
    positivity

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ}
  {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)}
  {Y₂ : Finset (C.pi n ℓ.ord_le).Idx}

/-- **The hypotheses of `thm:minimiser` hold for the refinement of the old sequence on `Y₂ ∖ 𝒲₂`**
(Core, `lem:second-sequence`), at the numbers of the tests. -/
theorem IsMinimalOrbit.minimiserHyp_secondSetting (hK : K.IsMinimalOrbit hr hG)
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (hMc : K.R₂ * K.M₁ ≤ L ^ eMc)
    (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Cubes.IsConn Y₂) (hY : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) :
    (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.MinimiserHyp
      𝔫.cubeTest.hr
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y
          𝔫.cubeTest.hG K.a₀v K.a₁v K.B₃ := by
  have H (𝔟 : BoundaryParams C G) := Label.AreSmallOld.isHoleRefinement_secondSetting (h𝒳 := h𝒳)
    (hL := hL) (𝔟 := 𝔟) h1 hn hYc hY
  obtain rfl := h𝔫.L_eq
  have he₁ := K.eM₁_le_of_mul_le hMc
  refine 𝔫.toBoundaryParams_induction (p := fun 𝔟 ↦ (h𝒳.secondSetting 𝔟 hL
    ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.MinimiserHyp 𝔟.hr (h𝒳.secondSetting 𝔟 hL
      ((C.pi n ℓ.ord_le).unionSites Y₂)).Y 𝔟.hG K.a₀v K.a₁v K.B₃) h𝔫 fun hmT 𝔱 h₁ h₂ ↦ ?_
  exact hK.minimiserHyp (K.fits_of_le rfl hmT hMc (by norm_num) le_rfl _)
    (Label.AreSmallOld.isSupport_outerSetting (H ⟨K.cubeTestParams hr hG C eMc hmT, 𝔱, h₁, h₂⟩)
      K.M₁_pos (by omega) hMc).toSupport

end MinimiserConstants

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {c₉ B₈ : ℝ}

/-- **The reference data `V_0[1]` of the box at the centre `1` are trivial** (Core,
`def:box-pair`(iv)): the background `V^r_Λ` of the box is `1`, and so is the minimal configuration
on the component at the data `1`. -/
theorem boxPairReferenceAt_one {𝔫 : StageNumbers C G} (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.𝔱.TransportsOne) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (R : SignedPerm (Fin 4)) {ε : ℝ} (hε : 0 < ε)
    (h16 : B₈ * (C.M : ℝ) ^ 16 * (2 * ε) ≤ c₉) (h5 : (C.M : ℝ) ^ 5 * C.R n * (2 * ε) ≤ c₉)
    (ρ B₆ : ℝ) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) :
    ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
      (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ ρ B₆ ε 1) 1 = 1 := by
  have hR := (h𝒳 X hX).isFreeDataRegion
  have hF := hc.property C hS.L_eq hS.eMc_le_mT hS.eMc_le_eM₂ 𝔫.𝔱 n ℓ.ord_le (h𝒳 X hX).one_le _ _
    hR 1 1 (2 * ε) (GField.self_mem_extensions _ 1)
    (fun p _ ↦ (congrArg _ (plaqDev_one (n := C.cellNum n) p)).trans_le (by simpa using hε.le))
      h16 h5
  rw [← hS.cubeTest_eq] at hF
  have ha₀ : 0 ≤ 𝔫.cubeTest.a₀v := by
    rw [hS.cubeTest_eq]
    exact K.a₀v_pos.le
  have hs : 0 ≤ c₉ * (C.M : ℝ)⁻¹ ^ 10 := by
    have := hc.pos
    positivity
  have h₁ := hF.one_mem_freeCriticalSet ha₀ hs
  refine CubeTestParams.boxPairReference_one hR rfl hF.holomorphic
    (by change 0 ≤ 2 * ε; positivity) hF.orbit h₁ ?_
  -- the minimal configuration on the component at the data `1`
  have hb : 𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R) 1 =
        1 := CubeTestParams.boxBackground_eq_of_mem
    (hF.orbit.hasBoxBackground_of_isFreeDataRegion hR _) ⟨h₁, fun _ _ ↦ rfl⟩
  have hmin : 𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) 1 = 1 := by
    have H := (hS.minimiserHyp_freeSeq ℓ.ord_le
      (CubeGrid.isUnion_unionSites X)).toMinimiserUniquenessHyp
    rw [CubeTestParams.freeMinimiser, cubeData_one]
    exact axialMinimiser_one H.two_mul_L_le H.containsLayerBlocks H.containsΩOneBonds
      H.minimalOrbit H.a₀v_nonneg H.a₁v_nonneg h𝔱
  change ((𝔫.cubeTest.freeMinimiser 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
    (𝔫.cubeTest.boxBackground 𝔫.𝔱 n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (LatticeSymm.ofSignedPerm R)
        1)).extend _) = 1
  rw [hb, hmin, straightExt_one, SupportField.extend_one_one]

/-- **The hypotheses of `prop:second-configuration` can be met** (Core): those on the reference
field and on the pair, together with those of `prop:first-configuration`, hold for the reference
field `U = 1`, the base `W₀ = 1` with `𝐒₀ = 0` and the transformations `1`, the forms `𝔄 = 𝐇₃ = 𝐇₂ =
A' = 0`, the reference data `1` of the boxes, and every transformation `k₃`, for all numbers with
`eq:first-smallness` and `eq:second-smallness`, in the setting of `thm:minimiser`, where the trivial
configuration is a base of the background field for the two sequences, as under
`thm:background-field` (`HasSupportMovedMinimiser.isSupportBackgroundBase_one`). -/
theorem exists_isSecondCentre_isSecondArgument_one {𝔫 : StageNumbers C G}
    (hS : 𝔫.MinimiserSetting K hr hG eMc) (h𝔱 : 𝔫.𝔱.TransportsOne)
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) {ν : FlowNumbers}
    (hν₀ : ν.a₀v = K.a₀v) (hν₁ : ν.a₁v = K.a₁v) (hρ₀ : 0 ≤ ν.radius)
    {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} (h1 : 1 ≤ P.oldOrder n) (hn : P.oldOrder n < n)
    (hYc : Cubes.IsConn Y₂) (hY₂ : ∀ X ∈ 𝒳, (X ∩ Y₂).Nonempty → X ⊆ Y₂) (hYY : Y₂ ⊆ Y)
    (hbase₃ : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y)).IsSupportBackgroundBase 𝔫.cubeTest.hG
        ((C.pi n ℓ.ord_le).unionSites Y) ν.a₀v 1 1 ν.radius ν.bound)
    (hbase₂ : (h𝒳.secondSetting 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y₂)).D'.IsSupportBackgroundBase 𝔫.cubeTest.hG
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).Y
          ν.a₀v 1 1 ν.radius ν.bound)
    {ε : ℝ} (hε : 0 < ε) (h16 : B₈ * (C.M : ℝ) ^ 16 * (2 * ε) ≤ c₉)
    (h5 : (C.M : ℝ) ^ 5 * C.R n * (2 * ε) ≤ c₉) (ρ B₆ C₃ : ℝ) {t τ₀ tΛ ϑ e₃ ϑ₁ ς : ℝ} (ht : 0 ≤ t)
    (hτ₀ : 0 ≤ τ₀) (htΛ : 0 ≤ tΛ) (hϑ₁ : t + τ₀ + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε ≤ ϑ₁)
    (hς : t + τ₀ + tΛ + (ϑ + e₃) ≤ ς) :
    ∃ z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G,
      h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z ⟨1, 1, ν.radius, ν.bound⟩
        (.trivial ℓ G ν) t ∧
      h𝒳.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y₂ z ⟨1, 1, ν.radius, ν.bound⟩
        (.trivial ℓ G ν) t tΛ ∧
      h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z ⟨1, 1, ν.radius, ν.bound⟩
        (.trivial ℓ G ν) hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ ⟨1, 0, 1⟩ 0 0 ⟨1, 1, 1, fun _ ↦ 1, 0, 0, 0⟩ ∧
      ∀ k₃, h𝒳.IsSecondArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y Y₂ z ⟨1, 1, ν.radius, ν.bound⟩
        (.trivial ℓ G ν) t τ₀ tΛ ϑ e₃ ς ⟨1, 0, 1⟩ 1 0 ⟨1, 1, 1, fun _ ↦ 1, 0, 0, 0⟩ k₃ := by
  have ha₀ : 0 ≤ ν.a₀v := hν₀ ▸ K.a₀v_pos.le
  have ha₁ : 0 ≤ ν.a₁v := hν₁ ▸ K.a₁v_pos.le
  have H₃ := hS.isMinimalOrbit.minimiserHyp_firstSetting hS.toUsesMinimiserConstants
    (hS.L_eq ▸ hS.R₂_mul_M₁_le) h𝒳 hL Y
  have H₂ := hS.isMinimalOrbit.minimiserHyp_secondSetting hS.toUsesMinimiserConstants
    (hS.L_eq ▸ hS.R₂_mul_M₁_le) h𝒳 hL h1 hn hYc hY₂
  rw [← hν₀, ← hν₁] at H₃ H₂
  obtain ⟨z, hZ, hA⟩ := exists_isFirstCentre_isFirstArgument_one (P := P) (𝒳 := 𝒳) hc h𝒳 hL
    hS.toUsesMinimiserConstants hS.eMc_le_eM₂ R (Y := Y) H₃.hasCollar H₃.minimalOrbit ha₀ ha₁ hρ₀
      hbase₃ hε h16 h5 ρ B₆ C₃ ht hτ₀ hϑ₁
  have hz (X) (hX : X ∈ 𝒳) (hXY : X ⊆ Y₂) :
      z X = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ ρ B₆ ε 1 := by
    have h := hA.isBoxArgument.centre_eq X hX (hXY.trans hYY)
    rwa [show (ChainCentre.trivial ℓ G ν).base = 1 from rfl, fieldAverage_one] at h
  have hbox (X) (hX : X ∈ 𝒳) (hXY : X ⊆ Y₂) : ℓ.boxPairReferenceAt P X 𝔫 (R X)
      (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) 1 = 1 := by
    rw [hz X hX hXY]
    exact boxPairReferenceAt_one hS h𝔱 hc h𝒳 (R X) hε h16 h5 ρ B₆ hX
  have hdata : (h𝒳.secondLink 𝔫.toBoundaryParams hL (.trivial ℓ G ν)).data = 1 := by
    change DomainSeq.realLinkData _ _
      (ℓ.chainCutData P.toOperationParams 𝒳 (Data.averages _ 1) 1) 1 = 1
    rw [chainCutData, Data.averages_one, Data.piecewise_self, Data.piecewise_self,
      DomainSeq.realLinkData_one]
  have hcentre := LocalisedSetting.isReferenceCentre_one
    (𝔖 := h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂))
    (Z := ⟨1, 1, ν.radius, ν.bound⟩) rfl rfl H₂.two_mul_L_le H₂.hasCollar H₂.minimalOrbit ha₀ ha₁
      hbase₂ le_rfl rfl
  have hreg := LocalisedSetting.isReferenceCentre_one
    (𝔖 := h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂))
    (Z := h𝒳.secondLink 𝔫.toBoundaryParams hL (.trivial ℓ G ν)) hdata rfl H₂.two_mul_L_le
      H₂.hasCollar H₂.minimalOrbit ha₀ ha₁ hbase₂ le_rfl rfl
  have hflow := LocalisedSetting.isFlowArgument_one
    (𝔖 := h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂))
    (Z := ⟨1, 1, ν.radius, ν.bound⟩) rfl rfl H₂.two_mul_L_le H₂.hasCollar hbase₂ hρ₀ hτ₀ le_rfl
  refine ⟨z, hZ, ?_, hA, fun k₃ ↦ ?_⟩
  · exact {
      isReferenceField := isReferenceField_one _ _ ht
      isReferenceCentre := hcentre
      exists_isBoxFrame := fun X _ _ ↦ ⟨1, 0, isBoxFrame_one htΛ _⟩
      isRegularCentre := hreg.toIsRegularCentre
      cutReference_eq := fun X hX hXY b _ ↦ by
        change _ = ℓ.boxPairReferenceAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X)
          (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le 1).toConfig n b.1 b.2
        rw [fieldAverage_one, GField.toConfig_one, hbox X hX hXY]
        rfl }
  · exact {
      isFlowBase := hflow.isFlowBase
      unitNorm_form_le := fun _ _ ↦ by rwa [unitNorm_zero]
      form_mem := fun _ _ ↦ (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem
      cutReference_eq := fun X hX hXY b _ ↦ by
        rw [Scales.complexAverages_one, Pi.one_apply, hbox X hX hXY]
      exists_le := ⟨0, 0, fun x _ ↦ by
        rw [← LocalisedSetting.unitNormOn_plusSites, LocalisedSetting.unitNormOn_zero,
          LocalisedSetting.unitNormOn_zero, add_zero], le_rfl, fun x _ ↦ by
        rw [show AdF1 (fun x ↦ (k₃ x)⁻¹) (0 : Form1 N C.size) = 0 by funext μ x; simp [AdF1, Ad],
          LocalisedSetting.unitNormOn_zero], by simpa using hς⟩ }

end Label.AreSmallOld

end CoreLean.WilsonLoop
