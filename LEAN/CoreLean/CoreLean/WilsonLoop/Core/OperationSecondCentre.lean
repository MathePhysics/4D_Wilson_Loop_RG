module

public import CoreLean.WilsonLoop.Core.ChainCentreArgument
public import CoreLean.WilsonLoop.Core.OperationSecondPoint

/-!
# The gauge field as an argument of the first two links

Core, `prop:second-configuration` ("The regular data and the link"), `lem:third-exists`, `lem:layer-base`(i): if the gauge field of the centre of a chain is a base of both links over itself, with the form zero, then with vanishing moves and boundary fields it satisfies the hypotheses of both links.

* `Label.AreSmallOld.exists_centreArguments`: **the two arguments at the real centre**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo CubeGrid SmallFieldBlocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The gauge field of a chain is an argument of both links** (Core, `prop:second-configuration`, "The regular data and the link", `lem:third-exists`): there is `c > 0`, which depends on `G`, `r`, and `L`, such that, if the constant `t` of the reference field is at most `c`, and the gauge field `U` is a base of both links over itself with the form zero, then `U` with the vanishing move and the vanishing boundary fields satisfies the hypotheses of both links, for the same numbers of the boxes as at a pair, without sources. -/
theorem Label.AreSmallOld.exists_centreArguments {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {𝔫 : StageNumbers C G} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers}
      {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr Zr₂ : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G} {c₉ B₈ ρ B₆ C₃ t τ₀ tΛ ε ϑ₁ ϑ e₃ ς : ℝ} {A' : Form1 N C.size} {g g₂ k₃ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      𝔫.cubeTest.r = r → t ≤ c → 0 ≤ τ₀ → 0 ≤ ε → Y₂ ⊆ Y → h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t → h𝒳.IsSecondCentre hL 𝔫 R s ν Y₂ z Zr₂ Z t tΛ →
      (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).IsFlowBase 𝔫.cubeTest.hG ν (SupportField.restrict (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X Z.base) Zr τ₀ ⟨Z.base.toConfig, 0, g⟩ →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).IsFlowBase 𝔫.cubeTest.hG ν (SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y₂)).X Z.base) Zr₂ τ₀ ⟨Z.base.toConfig, 0, g₂⟩ →
      ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y Z.base A' z → 0 ≤ ϑ₁ → t + τ₀ + 32000 * B₈ * (C.M : ℝ) ^ 7 * ε ≤ ϑ₁ → 0 ≤ ς → t + τ₀ + tΛ + (ϑ + e₃) ≤ ς →
      h𝒳.IsFirstArgument hL 𝔫 R s ν Y z Zr Z hr c₉ B₈ ρ B₆ C₃ t τ₀ ε ϑ₁ ⟨Z.base.toConfig, 0, g⟩ 0 0 Z.arguments ∧
        h𝒳.IsSecondArgument hL 𝔫 R s ν Y Y₂ z Zr₂ Z t τ₀ tΛ ϑ e₃ ς ⟨Z.base.toConfig, 0, g⟩ g₂ 0 Z.arguments k₃ := by
  obtain ⟨c, hc, hav⟩ := exists_fieldAverage_eq_complexAverages (G := G) hr L
  refine ⟨c, hc, ?_⟩
  intro C hCL 𝔫 n ℓ P 𝒳 h𝒳 hL R s ν Y Y₂ z Zr Zr₂ Z c₉ B₈ ρ B₆ C₃ t τ₀ tΛ ε ϑ₁ ϑ e₃ ς A' g g₂ k₃ hr' htc hτ₀ hε hYY hZ hZ₂ hB hB₂ hbox hϑ₁ hle hς hle₂
  subst hr'
  have hzero : (0 : Matrix (Fin N) (Fin N) ℂ) ∈ G.lieC := (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem
  have hAd : AdF1 (fun x ↦ (k₃ x)⁻¹) (Z.arguments).form₂ = 0 := AdF1_zero (fun x ↦ (k₃ x)⁻¹)
  have hsrc : h𝒳.IsSourceBound hL 𝔫 ν Y Z 0 (Z.arguments).form₃ 0 := fun x _ ↦ by
    change _ + (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).unitNormOn _ _ _ 0 x ≤ 0
    rw [← LocalisedSetting.unitNormOn_plusSites, LocalisedSetting.unitNormOn_zero, LocalisedSetting.unitNormOn_zero, add_zero]
  have hreg : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) Z.base ∈ regularFields (h𝒳.chainNewSeq hL) ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) 𝔫.cubeTest.hG t :=
    restrict_mem_regularFields_of_subset (LocalisedSetting.Y_subset_X (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y))) hZ.isReferenceField.mem_regularFields
  have hM : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X), (fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base).toConfig b.1 b.2 = C.complexAverages Z.base.toConfig n b.1 b.2 :=
    hav hCL h𝒳 hL (Y := Y) (hG := 𝔫.cubeTest.hG) (t := t) (U := Z.base) hZ.nonneg htc hreg
  refine ⟨{
      nonneg := hτ₀
      isFlowBase := hB
      fluctuation_mem := fun _ _ ↦ hzero
      form_mem := fun _ _ ↦ hzero
      move_mem := fun _ _ ↦ hzero
      config_eq := (expMul_zero_left (C.spacing 0 : ℂ) Z.base.toConfig).symm
      config_eq_move := fun b _ ↦ (congrFun (congrFun (expMul_zero_left (C.spacing 0 : ℂ) Z.base.toConfig) b.1) b.2).symm
      isBoxArgument := ⟨hbox.plaq, fun X _ _ b _ ↦ by simpa using hε, hbox.centre_eq⟩
      boxField_eq := fun X hX hXY b hb ↦ (hZ.boxField_eq X hX hXY b hb).trans (CubeTestParams.boxPairBackground_apply_congr (fun d hd ↦ hM X hX hXY d (mem_sdiff.1 hd).1) ((h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin ℓ.ord_le le_rfl hb))
      exists_le := ⟨0, le_rfl, hsrc, by linarith only [hle]⟩
      norm_le := fun b _ ↦ ?_ }, {
      isFlowBase := hB₂
      unitNorm_form_le := fun x _ ↦ (unitNorm_zero (N := N)).le.trans hτ₀
      form_mem := fun _ _ ↦ hzero
      cutReference_eq := fun X hX hXY b hb ↦ (hZ₂.cutReference_eq X hX hXY b hb).trans (CubeTestParams.boxPairReference_apply_congr ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)) (fun d hd ↦ hM X hX (hXY.trans hYY) d (mem_sdiff.1 hd).1)
        ((h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin ℓ.ord_le le_rfl hb))
      exists_le := ⟨0, 0, hsrc, le_rfl, le_rfl, fun x _ ↦ ?_, by linarith only [hle₂]⟩
      norm_le := fun b _ ↦ ?_ }⟩
  · change C.spacing 0 * (‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ + ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ + ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖) ≤ ϑ₁
    rw [norm_zero, add_zero, add_zero, mul_zero]
    exact hϑ₁
  · rw [hAd, LocalisedSetting.unitNormOn_zero]
  · rw [hAd]
    change C.spacing 0 * (‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ + ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ + ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖ + ‖(0 : Matrix (Fin N) (Fin N) ℂ)‖) ≤ ς
    rw [norm_zero, add_zero, add_zero, add_zero, mul_zero]
    exact hς

end CoreLean.WilsonLoop
