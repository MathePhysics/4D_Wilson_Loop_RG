module

public import CoreLean.WilsonLoop.Core.ChainFieldsTrivial
public import CoreLean.WilsonLoop.Core.ChainFirstConfig

/-!
# The hypotheses of the first configuration at the trivial field

The hypotheses of `prop:first-configuration` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) on the reference field, the centres, the base, the forms
and the pair, `Label.AreSmallOld.IsFirstCentre` and `Label.AreSmallOld.IsFirstArgument`, hold
together at the trivial field.

## Main statements

* `Label.AreSmallOld.exists_isFirstCentre_isFirstArgument_one`.

## References

* Core, `prop:first-configuration`, `eq:first-smallness`, `prop:free-data`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo Blocks SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

namespace Label.AreSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {r : ℝ} {L eMc : ℕ} {K : MinimiserConstants G r L}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {c₉ B₈ : ℝ}

/-- The trivial centre of the first configuration, with the radius and the bound of `ν`. -/
def _root_.CoreLean.WilsonLoop.Label.ChainCentre.trivial (ℓ : Label C n) (G : GaugeGroup N)
    (ν : FlowNumbers) : ℓ.ChainCentre G :=
  ⟨1, 1, 1, fun _ ↦ 1, 1, 1, 1, 1, ν.radius, ν.bound⟩

/-- **The hypotheses of `prop:first-configuration` can be met** (Core): they hold together for the
reference field `U = 1`, the base `W₀ = 1` with `𝐒₀ = 0` and `g₀ = 1`, the forms `𝔄 = 𝐇₃ = A' = 0`,
and the centres of the boxes at the outer field `1`, for all numbers with `eq:first-smallness` and
every `ε > 0` which `prop:free-data` admits, where `thm:minimiser` holds on `Y₃` (`MinimalOrbit`)
and the trivial configuration is a base of the background field, as under `thm:background-field`
(`HasSupportMovedMinimiser.isSupportBackgroundBase_one`). -/
theorem exists_isFirstCentre_isFirstArgument_one (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}
    (h𝔫 : 𝔫.UsesMinimiserConstants K hr hG eMc) (hM₂ : eMc ≤ C.eM₂)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) {ν : FlowNumbers}
    {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y) {B₃ : ℝ}
    (H : MinimalOrbit 𝔫.cubeTest.hr
      (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y 𝔫.cubeTest.hG ν.a₀v ν.a₁v B₃)
    (ha₀ : 0 ≤ ν.a₀v) (ha₁ : 0 ≤ ν.a₁v) (hρ₀ : 0 ≤ ν.radius)
    (hbase : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL
      ((C.pi n ℓ.ord_le).unionSites Y)).IsSupportBackgroundBase 𝔫.cubeTest.hG
        (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y ν.a₀v 1 1 ν.radius ν.bound)
    {ε : ℝ} (hε : 0 < ε) (h16 : B₈ * (C.M : ℝ) ^ 16 * (2 * ε) ≤ c₉)
    (h5 : (C.M : ℝ) ^ 5 * C.R n * (2 * ε) ≤ c₉) (ρ B₆ C₃ : ℝ) {t τ₀ ϑ₁ : ℝ} (ht : 0 ≤ t)
    (hτ₀ : 0 ≤ τ₀) (hϑ₁ : t + τ₀ + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε ≤ ϑ₁) :
    ∃ z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G,
      h𝒳.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z ⟨1, 1, ν.radius, ν.bound⟩
        (.trivial ℓ G ν) t ∧
      h𝒳.IsFirstArgument hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν Y z ⟨1, 1, ν.radius, ν.bound⟩
        (.trivial ℓ G ν) hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ ⟨1, 0, 1⟩ 0 0
          ⟨1, 1, 1, fun _ ↦ 1, 0, 0, 0⟩ := by
  have hzero := (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem
  have hR : 2 * C.L ≤ 27 * C.L ^ 𝔫.cubeTest.eMc := by
    have : C.L ≤ C.L ^ 𝔫.cubeTest.eMc :=
      Nat.le_self_pow (Nat.one_le_iff_ne_zero.1 𝔫.one_le_eMc) _
    omega
  have hbox (X) (hX : X ∈ 𝒳) : ℓ.boxPairBackgroundAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
      (ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ ρ B₆ ε 1) 1 = 1 := by
    have hF := hc.property C h𝔫.L_eq h𝔫.eMc_le_mT hM₂ 𝔫.𝔱 n ℓ.ord_le (h𝒳 X hX).one_le _ _
      (h𝒳 X hX).isFreeDataRegion 1 1 (2 * ε) (GField.self_mem_extensions _ 1)
      (fun p _ ↦ (congrArg _ (plaqDev_one (n := C.cellNum n) p)).trans_le (by simpa using hε.le))
      h16 h5
    rw [← h𝔫.cubeTest_eq] at hF
    refine CubeTestParams.boxPairBackground_one (h𝒳 X hX).isFreeDataRegion rfl hF.holomorphic
      (by change 0 ≤ 2 * ε; positivity) hF.orbit (hF.one_mem_freeCriticalSet ?_ ?_)
    · rw [h𝔫.cubeTest_eq]
      exact K.a₀v_pos.le
    · have := hc.pos
      positivity
  have hdata : (h𝒳.firstLink 𝔫.toBoundaryParams hL (.trivial ℓ G ν)).data = 1 := by
    have h : Data.ofLayer (S := C.toScales) n (1 : GField G (C.cellNum n)) = 1 :=
      Pi.mulSingle_one _
    change (h𝒳.chainNewSeq hL).realLinkData _
      (ℓ.chainBoxData P.toOperationParams 𝒳 (Data.averages _ 1) 1) 1 = 1
    rw [chainBoxData, h, Data.averages_one, Data.piecewise_self, DomainSeq.realLinkData_one]
  have hcentre := LocalisedSetting.isReferenceCentre_one
    (𝔖 := h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
    (Z := ⟨1, 1, ν.radius, ν.bound⟩) rfl rfl hR hY H ha₀ ha₁ hbase le_rfl rfl
  have hreg := LocalisedSetting.isReferenceCentre_one
    (𝔖 := h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
    (Z := h𝒳.firstLink 𝔫.toBoundaryParams hL (.trivial ℓ G ν)) hdata rfl hR hY H ha₀ ha₁ hbase
      le_rfl rfl
  have hflow := LocalisedSetting.isFlowArgument_one
    (𝔖 := h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))
    (Z := ⟨1, 1, ν.radius, ν.bound⟩) rfl rfl hR hY hbase hρ₀ hτ₀ le_rfl
  refine ⟨fun X ↦ ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ ρ B₆ ε 1, ?_, ?_⟩
  · exact {
      nonneg := ht
      isReferenceField := isReferenceField_one _ _ ht
      chainStep_eq_one := fun x _ m hm ↦ by
        change (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG).chainStep _
          (SupportField.extend 1 (1 : SupportField G _)) m x = 1
        rw [SupportField.extend_one_one]
        exact (h𝒳.chainNewSeq hL).isAxialGauge_one _ _ (TransportRule.mean_transportsOne _ _) x m hm
      isReferenceCentre := hcentre
      isRegularCentre := hreg.toIsRegularCentre
      radius_le := le_rfl
      bound_eq := rfl
      boxField_eq := fun X hX _ b _ ↦ by
        change _ = ℓ.boxPairBackgroundAt P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10)
          (ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ ρ B₆ ε 1)
            (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le 1).toConfig b.1 b.2
        rw [fieldAverage_one, GField.toConfig_one, hbox X hX]
        rfl }
  · exact {
      nonneg := hτ₀
      isFlowBase := hflow.isFlowBase
      fluctuation_mem := fun _ _ ↦ hzero
      form_mem := fun _ _ ↦ hzero
      move_mem := fun _ _ ↦ hzero
      config_eq := (expMul_zero_left _ _).symm
      config_eq_move := by
        rw [expMul_zero_left]
        exact .refl _ _
      isBoxArgument := {
        plaq := fun X _ _ p _ ↦ by
          change (plaqDev (fieldAverage C.toScales hr n ℓ.ord_le 1) p : ℝ) ≤ ε
          rw [fieldAverage_one]
          exact (congrArg _ (plaqDev_one (n := C.cellNum n) p)).trans_le (by simpa using hε.le)
        norm_le := fun _ _ _ _ _ ↦ by simpa using hε.le
        centre_eq := fun X _ _ ↦ by
          change _ = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ ρ B₆ ε
            (fieldAverage C.toScales hr n ℓ.ord_le 1)
          rw [fieldAverage_one] }
      boxField_eq := fun X hX _ b _ ↦ by
        rw [Scales.complexAverages_one, Pi.one_apply, hbox X hX]
      norm_le := fun b _ ↦ by
        have hB₈ : 1 ≤ B₈ := hc.one_le
        have h₁ : 0 ≤ 32000 * B₈ * (C.M : ℝ) ^ 7 * ε := by positivity
        have h₂ : 0 ≤ ϑ₁ := by linarith only [ht, hτ₀, hϑ₁, h₁]
        simpa using h₂
      exists_le := ⟨0, le_rfl, fun x _ ↦ by
        rw [← LocalisedSetting.unitNormOn_plusSites, LocalisedSetting.unitNormOn_zero,
          LocalisedSetting.unitNormOn_zero, add_zero], by rwa [add_zero]⟩ }

end Label.AreSmallOld

end CoreLean.WilsonLoop
