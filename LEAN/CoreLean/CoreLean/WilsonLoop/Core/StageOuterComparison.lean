module

public import CoreLean.WilsonLoop.Core.StageOuterAverages
public import CoreLean.WilsonLoop.Core.StageOuterNear
public import CoreLean.WilsonLoop.Core.StageSurfaceConfig

/-!
# The last stage of a component and the second configuration outside the old regions

Core, `prop:third-configuration`, `def:label-data`(ii): at a pair, the configuration `c^{(N)}_X` of the last stage of a component `X` is on `(X ∩ W') ∖ 𝒲₂` a smooth move of a transform of the second configuration `c₂` of the chain.  The size at a site is the weighted supremum of the differences of the averages, for
which there are bounds on each kind of bonds: on `𝐁₀` the sizes of `V₀ - 1` and `B'`, next to `𝒲₂` the sizes of the two moves, and next to the complement of `X` a fixed small number.

* `MinimiserConstants.IsMinimalOrbit.exists_stageConfig_outer`: **the comparison at a pair**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator CoreLean.WilsonLoop.Label

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks CubeGrid LatticeKappa Label RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers}

/-- The transform of data by `1` is the data. -/
theorem Data.toComplex_gauge_one {S : Scales} (V : Data G S) {i : ℕ} (hi : i ≤ S.k) : (V.gauge fun _ ↦ 1).toComplex i = V.toComplex i := by
  rw [Data.toComplex_gauge, ComplexData.gauge_apply_of_le _ _ hi]
  funext μ y
  simp only [Config.gauge, OneMemClass.coe_one, one_mul, inv_one, mul_one]

/-- **The last stage of a component against the second configuration outside `𝒲₂`** (Core, `prop:third-configuration`, `def:label-data`(ii)): there are constants, depending on the numbers of `thm:minimiser`, `thm:background-field`, `prop:comparison` and on `c_g` only, with the following property.  Let the regular data of the last
stage, of the second link and of their common refinement be regular with a constant `ε ≤ c`, with averages within `η'` of each other, and let the data of both configurations be moves of the regular data by at most `η`.  Let the data of the last stage be `𝖵^{(N)}_X[𝐔]`, with `V₀` within `ϑ` of `1` and `B'` at most `δ_b` on `𝐁₀`, and let them be a move of the data of the centre by at most `b₀` on the bonds with the first end in `W_h^{∼3}`.
Let the sources of the second link be at most `q` and the size of its frame at most `m` next to `𝒲₂`, and let `s ≤ m` be the size of the move of `1` which the last stage is there.  Then there is `g`, within `K₀(s + q)` of `1` and equal to `1` beyond `5M_c a_h` of `𝒲₂`, such that `c^{(N)}_X` is on `(X₀ ∩ W') ∖ 𝒲₂`, for a part `X₀` of `X` which contains the box with its distance, a smooth move of `c₂^{g ∘ c'}` of
the size `C₀κ(x)` for every function `κ` for which `κ(x)e^{δd'(x,b)}` dominates the bounds of the bonds `b`. -/
theorem MinimiserConstants.IsMinimalOrbit.exists_stageConfig_outer [ConnectedSpace G.carrier] (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) {Q : ComparisonConstants} (hQ : Q.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ δ C₀ A κ₀ A₁ Ce c₀ ϱ : ℝ, 0 < δ ∧ 0 ≤ C₀ ∧ 1 ≤ A ∧ 0 < κ₀ ∧ 0 ≤ A₁ ∧ 0 ≤ Ce ∧ 0 < c₀ ∧ ∀ cg : ℝ, ∃ K₀ c : ℝ, 0 ≤ K₀ ∧ 0 < c ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → ∀ ⦃C' : CubeSystem⦄ (hL : 28 ≤ C'.L) ⦃𝔫 : StageNumbers C' G⦄, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports → 𝔫.cubeTest.a₀v ≤ averageRadius hr hG L →
      ∀ ⦃n : ℕ⦄ ⦃ℓ : Label C' n⦄ ⦃P : ROperationParams⦄ ⦃𝒳 : Finset (Finset (C'.pi n ℓ.ord_le).Idx)⦄ (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) ⦃X X₀ Y Y₂ : Finset (C'.pi n ℓ.ord_le).Idx⦄ (hX : X ∈ 𝒳), X₀ ⊆ X → (∀ z ∈ ℓ.treatedBox P.toOperationParams X, ∀ w ∉ (C'.pi n ℓ.ord_le).unionSites X₀, 3 * (C'.M * C'.R n * C'.L ^ n) ≤ dinf z w) → X ⊆ Y₂ → Cubes.IsUnionOfComponents 𝒳 Y₂ →
      -- the real centres
      ∀ ⦃Z : ℓ.ChainCentre G⦄ ⦃Zc : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG⦄ ⦃ε : ℝ⦄, 0 ≤ ε → ε ≤ c₀ → (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd ε Zc →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites Y₂)) ((C'.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites Y₂)).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG ((C'.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Kd ε (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data (h𝒳.secondLink 𝔫.toBoundaryParams hL Z) →
      ∀ ⦃V' : Data G C'.toScales⦄, letI D' := h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites X₀); letI W' := (C'.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport)
      IsRegularData 𝔫.cubeTest.hr D' W' V' ε → ∀ ⦃η η' : ℝ⦄, 0 ≤ η → η ≤ c → 0 ≤ η' → A * (η + η') ≤ ε → A * (η + η') ≤ c →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn (D'.layerBonds i hi ∩ C'.bondsWithin i hi W') (V'.toComplex i) η' (C'.complexAverages (Zc.field P.depth).toConfig i)) →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn (D'.layerBonds i hi ∩ C'.bondsWithin i hi W') (V'.toComplex i) η' (C'.complexAverages Z.field₂.toConfig i)) →
      -- the field of the label near the old region and the last test
      ∀ ⦃F : Data G C'.toScales⦄, (∀ i (hi : i ≤ C'.k), ∀ b ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, b ∈ C'.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → Zc.data i b.1 b.2 = F i b.1 b.2) → P.aStar ≤ c → ℓ.IsBoxHalfRegular P X 𝔫 F →
      ∀ ⦃ϖ : ℝ⦄, 0 ≤ ϖ → ϖ ≤ c → (∀ (hh : P.oldOrder n ≤ C'.k) (b : Fin 4 × Site (C'.cellNum (P.oldOrder n))), C'.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 → ‖((Zc.data (P.oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ ϖ) →
      -- the data of the last stage at the pair
      ∀ ⦃A' : ℓ.ChainArguments N⦄ ⦃V₀ F' : ComplexData N C'.toScales⦄ ⦃B' : ∀ i, Fin 4 × Site (C'.cellNum i) → Matrix (Fin N) (Fin N) ℂ⦄ ⦃Bc : StageForms N C' n P.toOperationParams⦄, (h𝒳 X hX).IsLabelDataDefined hL 𝔫 Zc ((h𝒳 X hX).lastStageData hL 𝔫 (C'.complexAverages A'.config n) V₀ B' F') Bc →
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Zc.data.toComplex i) η (((h𝒳 X hX).lastStageData hL 𝔫 (C'.complexAverages A'.config n) V₀ B' F') i)) →
      ∀ ⦃b₀ : ℝ⦄, 0 ≤ b₀ → b₀ ≤ c → (∀ i (hi : i ≤ C'.k), ∀ b ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, (C'.cells i hi).centre b.2 ∈ ℓ.oldNbhd X (P.oldOrder n) 3 → G.IsMoveOn {b} (Zc.data.toComplex i) b₀ (((h𝒳 X hX).lastStageData hL 𝔫 (C'.complexAverages A'.config n) V₀ B' F') i)) →
      (∀ i (hi : i ≤ C'.k), ∀ b ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, b ∈ C'.bondsMeeting i hi (ℓ.oldNbhd X (P.oldOrder n) 1) → ((h𝒳 X hX).lastStageData hL 𝔫 (C'.complexAverages A'.config n) V₀ B' F') i b.1 b.2 = Zc.data.toComplex i b.1 b.2) →
      ∀ ⦃ϑ δb : ∀ i, Fin 4 × Site (C'.cellNum i) → ℝ⦄, (∀ i (hi : i ≤ C'.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi, (i < n → G.IsMoveOn {b} 1 (ϑ i b) (V₀ i)) ∧ (i = n → A'.cutReference i b.1 b.2 = V₀ i b.1 b.2) ∧ 0 ≤ ϑ i b ∧ B' i b ∈ G.lieC ∧ ‖B' i b‖ ≤ δb i b ∧ ϑ i b + δb i b ≤ 1 / 160) →
      -- the second link at the pair
      (∀ i (hi : i ≤ C'.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites Y₂)).layerBonds i hi ∩ C'.bondsWithin i hi ((C'.pi n ℓ.ord_le).unionSites Y₂ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport))) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) η (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P.toOperationParams 𝒳 A'.cutReference A'.config) A'.form₂ (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C'.pi n ℓ.ord_le).unionSites Y) Z A') i)) →
      ∀ ⦃ν : FlowNumbers⦄ ⦃Zr₂ : MinimiserCentre G C'.toScales⦄ ⦃χ₂ θ : Site C'.size → ℝ⦄ ⦃J : LinkArgument N C'.toScales⦄ ⦃B : FlowBase N C'.toScales⦄ ⦃𝔄 A₀ 𝒜 y₂ : Form1 N C'.size⦄ ⦃E : LayerValues (Matrix (Fin N) (Fin N) ℂ) C'.toScales⦄ ⦃Cfl Cl e ϑcol ϑf ϑl β Kf t τ₀ ς s₂ sh q m : ℝ⦄ ⦃Cβ : ℝ → ℝ⦄
        ⦃υ g₂ h k₂ v : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ⦄, ν.a₀v = 𝔫.cubeTest.a₀v →
      h𝒳.IsSecondConfig hL 𝔫 ν Y Y₂ Z ℓ.linkSupport Cfl Cl e 𝔄 A' J y₂ k₂ → J.config = B.config → h𝒳.IsSecondPairFrame hL 𝔫 Y₂ Z.base v A₀ θ y₂ B β Kf t τ₀ ς s₂ sh →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites Y₂)).IsChainLink n ((C'.pi n ℓ.ord_le).unionSites Y₂) 𝔫.cubeTest.hr 𝔫.cubeTest.hG ν ϑcol ϑf ϑl Cl (SupportField.restrict _ Z.base) Zr₂ χ₂ τ₀ ϑl J 𝒜 E υ →
      (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites Y₂)).IsCollarFlow 𝔫.cubeTest.hG ν Cfl cg Cβ (SupportField.restrict _ Z.base) Zr₂ t τ₀ ⟨J.toFlowBase, 𝒜, E⟩ y₂ g₂ → (∀ x, v x ∈ G.carrier) → (∀ x ∈ ℓ.chainReducedRegion P.toOperationParams 𝒳, h x = v x) →
      (∀ x, k₂ x = h (SmallFieldBlocks.bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) * υ (SmallFieldBlocks.bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x) * (g₂ x)⁻¹) →
      (A₁ * (b₀ + ϖ + Real.exp (-(κ₀ * (C'.L * C'.M * C'.R (P.oldOrder n + 1)))) * (Ce * ε + ϖ + P.aStar))) ≤ m → Kf * (sh + ς * (C'.spacing (P.oldOrder n) / C'.spacing n)) ≤ m → m ≤ c → 0 ≤ q → (A₁ * (b₀ + ϖ + Real.exp (-(κ₀ * (C'.L * C'.M * C'.R (P.oldOrder n + 1)))) * (Ce * ε + ϖ + P.aStar))) + q ≤ c → K₀ * ((A₁ * (b₀ + ϖ + Real.exp (-(κ₀ * (C'.L * C'.M * C'.R (P.oldOrder n + 1)))) * (Ce * ε + ϖ + P.aStar))) + q) ≤ η →
      (∀ x ∈ (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites Y₂)).Y, SmallFieldBlocks.bc (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites Y₂)).D'.toDomSeq x ∈ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (5 * (C'.L ^ 𝔫.toBoundaryParams.eMc * C'.L ^ P.oldOrder n)) →
        (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites Y₂)).weightedUnitNorm ν.rate ((SupportField.restrict (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites Y₂)).X Z.base).extend 1).toConfig 𝒜 x + (h𝒳.secondSetting 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites Y₂)).dataNorm ν.rate E x ≤ q) →
      -- the comparison
      ∃ g : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, (∀ x, ∃ l ∈ G.lieC, ‖l‖ ≤ K₀ * ((A₁ * (b₀ + ϖ + Real.exp (-(κ₀ * (C'.L * C'.M * C'.R (P.oldOrder n + 1)))) * (Ce * ε + ϖ + P.aStar))) + q) ∧ g x = expU (Complex.I • l)) ∧ (∀ x ∉ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (5 * (C'.L ^ 𝔫.toBoundaryParams.eMc * C'.L ^ P.oldOrder n)), g x = 1) ∧
        ∀ ⦃κ : Site C'.size → ℝ⦄, (∀ x ∈ W', 0 ≤ κ x) →
        (∀ x ∈ W', ∀ i (hi : i ≤ C'.k), ∀ b ∈ D'.layerBonds i hi ∩ C'.bondsWithin i hi W', letI w := κ x * Real.exp (δ * D'.siteDist (SmallFieldBlocks.bc D'.toDomSeq x) ((C'.cells i hi).centre b.2))
          (b ∈ (h𝒳 X hX).boxBonds hL i hi → i < n → 5 * (ϑ i b + δb i b) + (if i = P.oldOrder n ∧ b ∈ C'.bondsMeeting i hi (siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (5 * (C'.L ^ 𝔫.toBoundaryParams.eMc * C'.L ^ P.oldOrder n))) then 6 * (K₀ * ((A₁ * (b₀ + ϖ + Real.exp (-(κ₀ * (C'.L * C'.M * C'.R (P.oldOrder n + 1)))) * (Ce * ε + ϖ + P.aStar))) + q)) else 0) ≤ w) ∧
          (b ∈ (h𝒳 X hX).boxBonds hL i hi → i = n → δb i b ≤ w) ∧ (i < P.oldOrder n → b ∈ C'.bondsWithin i hi (siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (5 * (C'.L ^ 𝔫.toBoundaryParams.eMc * C'.L ^ P.oldOrder n))) → K₀ * (C'.spacing i / C'.spacing (P.oldOrder n) * m) ≤ w) ∧ ((∃ y ∉ (C'.pi n ℓ.ord_le).unionSites X₀, 2 * dinf ((C'.cells i hi).centre b.2) y < C'.M * C'.R n * C'.L ^ n ∨ 2 * dinf ((C'.cells i hi).centre (b.2 + unit _ b.1)) y < C'.M * C'.R n * C'.L ^ n) → 3 * (A * (η + η')) ≤ w)) →
        ∃ (𝔡 : Form1 N C'.size) (k : Site C'.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), D'.IsSmoothLayerMove G W' ((h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C'.pi n ℓ.ord_le).unionSites Y₂) ((C'.pi n ℓ.ord_le).unionSites Y) Z A').gauge (D'.cellGauge g)) (fun x ↦ C₀ * κ x) 𝔡 k ((h𝒳 X hX).pairLabelConfig hL 𝔫 Zc ((h𝒳 X hX).lastStageData hL 𝔫 (C'.complexAverages A'.config n) V₀ B' F') Bc P.depth) := by
  obtain ⟨δ, C₀, A₂, c₁, ϱ₁, hδ, hC₀, hA₂, hc₁, Hrel⟩ := hK.exists_relative_stageConfig hS
  obtain ⟨c₂, A₃, ϱ₂, hc₂, hA₃, Hcr⟩ := hS.exists_crude_stageConfig hK
  obtain ⟨c₃, hc₃, Hav₁⟩ := hK.exists_averages_stageConfig_eq
  obtain ⟨c₄, hc₄, Hav₂⟩ := hK.exists_averages_config_eq
  obtain ⟨κ₀, A₁, Ce, ϱ₃, c₅, hκ₀, hA₁, hCe, hc₅, Hone⟩ := hK.exists_isSmallMoveOfOne_stageConfig hS hQ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  have hCd : 0 < Kd.Cd := zero_lt_one.trans_le Kd.one_le_Cd
  have hB₆ := Kd.B₆_nonneg
  obtain ⟨cr, hcr⟩ : ∃ cr, cr = min c₃ c₄ := ⟨_, rfl⟩
  have hcr₀ : 0 < cr := hcr ▸ lt_min hc₃ hc₄
  refine ⟨δ, C₀, max A₂ A₃, κ₀, A₁, Ce, min (min (min c₁ c₂) c₅) (min (cr / Kd.Cd) (cr / (Kd.B₆ * Kd.Cd + 1))), max ϱ₁ (max ϱ₂ ϱ₃), hδ, hC₀, hA₂.trans (le_max_left _ _), hκ₀, hA₁, hCe, by positivity, fun cg ↦ ?_⟩
  obtain ⟨c₆, K₀, hc₆, hK₀, Hnear⟩ := Label.AreSmallOld.exists_near_secondConfig (G := G) hG L cg
  refine ⟨K₀, min (min (min c₁ c₂) (min cr c₅)) (min (min c₆ (1 / 256)) (min (min (cr / Kd.Cd) (cr / (Kd.B₆ * Kd.Cd + 1))) (1 / (256 * (K₀ + 1))))), hK₀, by positivity, ?_⟩
  intro eMc hMc hϱ C' hL 𝔫 h𝔫 h𝔱 ha₀ n ℓ P 𝒳 h𝒳 X X₀ Y Y₂ hX hX₀ hΛ hXY hY Z Zc ε hε hεc hZc hV₂ hZ₂ V' hV' η η' hη hηc hη' hAη hAηc hη₁ hη₂ F hF haS hbox ϖ hϖ hϖc hdat A' V₀ F' B' Bc hdef hmove b₀ hb₀ hb₀c hmove₀ hnear ϑ δb hB₀ hm₂ ν Zr₂ χ₂ θ J B 𝔄 A₀ 𝒜 y₂ E Cfl Cl e ϑcol ϑf ϑl β Kf t τ₀ ς s₂ sh q m Cβ
    υ g₂ h k₂ v hν hsec hJ hfr hlink hflow hv hh hk hsm hfm hmc hq hsq hKη hsrc
  simp only [le_min_iff] at hεc hb₀c hηc hAηc haS hϖc hmc hsq
  obtain ⟨⟨⟨hε₁, hε₂⟩, hε₅⟩, hε₆, hε₇⟩ := hεc
  obtain ⟨s, hs⟩ : ∃ s, s = (A₁ * (b₀ + ϖ + Real.exp (-(κ₀ * (C'.L * C'.M * C'.R (P.oldOrder n + 1)))) * (Ce * ε + ϖ + P.aStar))) := ⟨_, rfl⟩
  rw [← hs] at hsm hsq hKη ⊢
  have hs₀ : 0 ≤ s := by
    have haS₀ := P.aStar_pos.le
    rw [hs]
    positivity
  have hm : 0 ≤ m := hs₀.trans hsm
  have hsum : 0 ≤ η + η' := add_nonneg hη hη'
  have hA₂η : A₂ * (η + η') ≤ ε := (mul_le_mul_of_nonneg_right (le_max_left _ _) hsum).trans hAη
  have hA₃η := mul_le_mul_of_nonneg_right (le_max_right A₂ A₃) hsum
  have hXs := unionSites_mono (hX₀.trans hXY)
  have hdep : P.oldOrder n + P.depth = n := Nat.sub_add_cancel (h𝒳 X hX).isActive.depth_lt.le
  -- the radii of the centres
  have hrad : Kd.Cd * ε ≤ cr := by rwa [le_div_iff₀ hCd, mul_comm] at hε₆
  have hrad' : Kd.B₆ * (Kd.Cd * ε) ≤ cr := by
    rw [le_div_iff₀ (by positivity)] at hε₇
    linarith only [hε₇, hε]
  have hr₂ : Z.radius = Kd.Cd * ε := hZ₂.radius_eq
  have hb₂ : Z.bound = Kd.B₆ := hZ₂.bound_eq
  have hcr₃ : cr ≤ c₃ := hcr ▸ min_le_left _ _
  have hcr₄ : cr ≤ c₄ := hcr ▸ min_le_right _ _
  have hW : (h𝒳 X hX).pairLabelData hL 𝔫 Zc ((h𝒳 X hX).lastStageData hL 𝔫 (C'.complexAverages A'.config n) V₀ B' F') Bc P.depth = ((h𝒳 X hX).lastStageData hL 𝔫 (C'.complexAverages A'.config n) V₀ B' F') := (h𝒳 X hX).pairLabelData_of_not_lt hL 𝔫 Zc (by omega)
  have hdata : (h𝒳 X hX).realLabelData hL 𝔫 Zc.data Zc.coord P.depth = Zc.data := (h𝒳 X hX).realLabelData_of_not_lt hL 𝔫 (by omega)
  have hm₁ (i) (hi : i ≤ C'.k) : G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds i hi ∩ C'.bondsWithin i hi (ℓ.componentSupport X)) (((h𝒳 X hX).realLabelData hL 𝔫 Zc.data Zc.coord P.depth).toComplex i) η ((h𝒳 X hX).pairLabelData hL 𝔫 Zc ((h𝒳 X hX).lastStageData hL 𝔫 (C'.complexAverages A'.config n) V₀ B' F') Bc P.depth i) := by
    rw [hW, hdata]
    exact (hmove i hi).mono inter_subset_left le_rfl
  -- the averages are the data
  have e₁ := Hav₁ hL h𝔫 ha₀ (h𝒳 X hX) (Z := Zc) (hB₆.trans_eq hZc.bound_eq.symm) (hZc.radius_eq.trans_le (hrad.trans hcr₃)) (by rw [hZc.bound_eq, hZc.radius_eq]; exact hrad'.trans hcr₃) hdef
  have e₂ := (Hav₂ hMc hL h𝔫 ha₀ h𝒳 ⟨_, 𝔫.toBoundaryParams.isUnion_grid_of_isUnion_pi (isUnion_unionSites Y₂)⟩ (isUnion_unionSites Y₂) (Y₃ := (C'.pi n ℓ.ord_le).unionSites Y) (Z := Z) (hB₆.trans_eq hb₂.symm) (hr₂.trans_le (hrad.trans hcr₄)) (by rw [hb₂, hr₂]; exact hrad'.trans hcr₄) (A := A')).1 (hν ▸ hsec.isDefined)
  -- the last stage next to the surface
  obtain ⟨T₁, κ₁, hsurf⟩ := Hone hMc ((le_max_right _ _).trans ((le_max_right _ _).trans hϱ)) hL h𝔫 h𝔱 (h𝒳 X hX) hε hε₅ hZc hF haS.1.2.2 hbox hϖ hϖc.1.2.2 hdat hdef hb₀ hb₀c.1.2.2 hmove₀ hnear
    (T := ((C'.pi n ℓ.ord_le).unionSites X ∩ siteNbhd (ℓ.chainNbhd P.toOperationParams 𝒳 2) (9 * C'.L ^ 𝔫.toBoundaryParams.eMc * C'.L ^ P.oldOrder n)) \ ℓ.chainNbhd P.toOperationParams 𝒳 2) fun x hx ↦ by
      obtain ⟨hx₁, hxO⟩ := mem_sdiff.1 hx
      obtain ⟨hxX, hxn⟩ := mem_inter.1 hx₁
      have hxO' : x ∉ ℓ.oldNbhd X (P.oldOrder n) 2 := fun h ↦ hxO (mem_chainNbhd.2 ⟨X, hX, h⟩)
      refine (h𝒳 X hX).siteNbhd_subset_thirdSurfaceSites hL 𝔫.eMc_add_two_le hxO' ?_
      exact h𝒳.mem_siteNbhd_oldNbhd hL 𝔫.eMc_add_two_le hX hxX hxn
  rw [← hs] at hsurf
  obtain ⟨S₁, S₂⟩ := Hnear h𝔫.L_eq hX hXY hY hsec hJ hfr hlink hflow hv hh hk hsurf hsm hfm hm hmc.2.1.1 hq hsq.2.1.1 hsrc
  have hWO : (C'.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P.toOperationParams 𝒳 ∩ ℓ.linkSupport) ⊆ (C'.pi n ℓ.ord_le).unionSites X \ ℓ.chainNbhd P.toOperationParams 𝒳 2 := fun x hx ↦
    mem_sdiff.2 ⟨unionSites_mono hX₀ (mem_inter.1 hx).1, mem_compl.1 (mem_inter.1 (mem_inter.1 hx).2).1⟩
  -- next to the complement of `X`
  have hcrude := Hcr hMc ((le_max_left _ _).trans ((le_max_right _ _).trans hϱ)) hL h𝔫 h𝔱 h𝒳 hX hX₀ (isUnion_unionSites Y₂) hXs hε hε₂ hZc hV₂ hZ₂ hV' hη hη' (hA₃η.trans hAη) (by linarith only [hA₃η, hAηc.2.1.2]) hη₁ hη₂ hdef hm₁ hm₂
  have hl₀ : 0 ≤ K₀ * (s + q) := by positivity
  have hK₁ : 0 < 256 * (K₀ + 1) := by positivity
  have hsmall {x : ℝ} (hx : 0 ≤ x) (h : x ≤ 1 / (256 * (K₀ + 1))) : K₀ * x ≤ 1 / 256 := by
    rw [le_div_iff₀ hK₁] at h
    linarith only [h, hx]
  have hl₁ := hsmall (add_nonneg hs₀ hq) hsq.2.2.2
  -- the rows
  obtain ⟨g, Yr, hg, hg₁, hrow⟩ := h𝒳.exists_rows_stageConfig (𝔫 := 𝔫) (hL := hL) hG hX hX₀ hΛ hXs (W₀ := A'.cutReference) (V₀ := V₀) (F := F') (U := A'.config) (U₂ := h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C'.pi n ℓ.ord_le).unionSites Y) Z A') (H₂ := A'.form₂) (B' := B') (ϑ := ϑ) (δ := δb)
    (gs := fun z ↦ κ₁ z * (k₂ z * (ℓ.secondFrameGauge P 𝒳 Y₂ v z)⁻¹)⁻¹) (l₀ := K₀ * (s + q)) (t := 3 * (A₃ * (η + η'))) (σ := fun i ↦ K₀ * (C'.spacing i / C'.spacing (P.oldOrder n) * m)) (M₁ := C'.complexAverages ((h𝒳 X hX).pairLabelConfig hL 𝔫 Zc ((h𝒳 X hX).lastStageData hL 𝔫 (C'.complexAverages A'.config n) V₀ B' F') Bc P.depth)) (M₂ := C'.complexAverages (h𝒳.secondConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C'.pi n ℓ.ord_le).unionSites Y₂) ((C'.pi n ℓ.ord_le).unionSites Y) Z A'))
    (fun i hi b hb hbW ↦ e₁ i hi b hb (Scales.bondsWithin_mono (inter_subset_inter (unionSites_mono hX₀) (inter_subset_right.trans ℓ.linkSupport_subset_supportPlus)) hbW)) (fun i hi b hb hbW ↦ e₂ i hi b hb (Scales.bondsWithin_mono (inter_subset_inter_right hXs) hbW))
    (fun i hi b hb ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hB₀ i hi b hb
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆.trans (by norm_num)⟩) hl₀ (hl₁.trans (by norm_num)) (fun z hz ↦ S₁ z (hWO hz))
    (fun i hi hih b hb ↦ S₂ i hi hih b (Scales.bondsWithin_mono hWO (mem_inter.1 hb).2)) fun i hi b hb _ ↦ hcrude i hi b hb
  refine ⟨g, hg, hg₁, fun κ hκ hdom ↦ ?_⟩
  -- the size of the rows
  have hrat {i} (hih : i < P.oldOrder n) : C'.spacing i / C'.spacing (P.oldOrder n) * m ≤ m := mul_le_of_le_one_left hm ((div_le_one (C'.spacing_pos _)).2 (C'.toScales.spacing_monotone hih.le))
  have hm₁' := hsmall hm hmc.2.2.2
  have hh₀ : (fun x ↦ g x * (((fun _ ↦ 1 : Site C'.size → G.carrier) x : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ)) = g := funext fun x ↦ by rw [OneMemClass.coe_one, mul_one]
  have key := Hrel hMc ((le_max_left _ _).trans hϱ) hL h𝔫 h𝔱 h𝒳 hX hX₀ (Y₃ := (C'.pi n ℓ.ord_le).unionSites Y) (isUnion_unionSites Y₂) hXs hε hε₁ hZc hV₂ hZ₂ (h₀ := fun _ ↦ 1) hV' hη hη' hA₂η
    (fun i hi ↦ by
      have e : (V'.gauge ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C'.pi n ℓ.ord_le).unionSites X₀)).cellGauge fun _ ↦ (1 : G.carrier))).toComplex i = V'.toComplex i := V'.toComplex_gauge_one hi
      rw [e]
      exact hη₁ i hi) hη₂ hdef hm₁ hm₂ (g := g) (fun x ↦ (hg x).imp fun l h ↦ ⟨h.1, h.2.1.trans hKη, h.2.2⟩) (Y := Yr) (κ := κ) hκ
  rw [hh₀] at key
  refine (key (fun i hi b hb ↦ ⟨?_, (hrow i hi b hb).2.1⟩) fun x hx i hi b hb ↦ ?_).imp fun _ h ↦ h.imp fun _ h ↦ h.toIsSmoothLayerMove
  · rcases (hrow i hi b hb).2.2 with ⟨hB, -, hn⟩ | ⟨hB, -, hn⟩ | ⟨-, h0⟩ | ⟨hih, -, hn⟩ | ⟨-, hn⟩
    · obtain ⟨-, -, -, -, -, h₆⟩ := hB₀ i hi b hB
      refine hn.trans ?_
      split_ifs <;> linarith only [h₆, hl₁]
    · obtain ⟨-, -, h₃, -, -, h₆⟩ := hB₀ i hi b hB
      linarith only [hn, h₃, h₆]
    · rw [h0, norm_zero]
      norm_num
    · have := mul_le_mul_of_nonneg_left (hrat hih) hK₀
      linarith only [hn, this, hm₁']
    · linarith only [hn, hA₃η, hAηc.2.1.2]
  · obtain ⟨d₁, d₂, d₃, d₄⟩ := hdom x hx i hi b hb
    rcases (hrow i hi b hb).2.2 with ⟨hB, hin, hn⟩ | ⟨hB, hin, hn⟩ | ⟨-, h0⟩ | ⟨hih, hbn, hn⟩ | ⟨hout, hn⟩
    · exact hn.trans (d₁ hB hin)
    · exact hn.trans (d₂ hB hin)
    · rw [h0, norm_zero]
      exact mul_nonneg (hκ x hx) (Real.exp_pos _).le
    · exact hn.trans (d₃ hih hbn)
    · exact hn.trans ((mul_le_mul_of_nonneg_left hA₃η (by norm_num)).trans (d₄ hout))

end CoreLean.WilsonLoop

end
