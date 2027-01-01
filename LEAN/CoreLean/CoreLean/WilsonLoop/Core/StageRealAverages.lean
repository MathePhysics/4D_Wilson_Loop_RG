module

public import CoreLean.WilsonLoop.Core.ChainSecondCentre
public import CoreLean.WilsonLoop.Core.DomainPlaquettes
public import CoreLean.WilsonLoop.Core.LinkCharts
public import CoreLean.WilsonLoop.Core.StageOuterAverages
public import CoreLean.WilsonLoop.Core.StageSecondAverages

/-!
# The averages of the last stage as real data of the outer sequence

Core, `lem:third-exists` ("The averages of `c₁^r`").

* `Label.AreSmallOld.exists_realAverages_lastStage`: at small data the averages of the last stage are regular data of the outer sequence localised to the component, and the averages of the second configuration are a small move of them.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Finset SupportField Lattices Blocks
open scoped Matrix.Norms.L2Operator

/-- **The hypotheses of `thm:minimiser` hold for the outer part of the cut sequence on a domain**, on the support `Y ∩ (𝒴 ∩ W')` of the second link at a pair (Core, `prop:chain-domains`(i), `def:chain-pair`). -/
theorem _root_.CoreLean.WilsonLoop.BoundaryParams.IsOfMinimiser.minimiserHyp_outerSeqOn_linkSupport {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔟 : BoundaryParams C G} {K : MinimiserConstants G 𝔟.r C.L} (h : 𝔟.IsOfMinimiser K) (hK : K.IsMinimalOrbit 𝔟.hr 𝔟.hG) (h𝒳 : ℓ.AreSmallOld P 𝒳) (hL : 28 ≤ C.L) {Y : Finset (Site C.size)}
    (hY : (C.pi n ℓ.ord_le).IsUnion Y) : (h𝒳.outerSeqOn 𝔟 hL Y).MinimiserHyp 𝔟.hr (Y ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔟.hG 𝔟.a₀v 𝔟.a₁v K.B₃ := by
  obtain ⟨W, hW⟩ := h.exists_support_toDomainSeq_eq_linkSupport ℓ
  rw [← hW]
  exact h.minimiserHyp_localisedSeq_inter hK (h𝒳.chainOuterInterSupport hL 𝔟.M₁_le 𝔟.eMc_add_two_le (h.M₁_eq.symm ▸ K.M₁_pos) h.eM₁_le_eM h.R₂_mul_M₁_le W) le_rfl ℓ.ord_le (𝔟.isUnion_grid_of_isUnion_pi hY)

/-- **The averages of the last stage are regular data for the outer sequence** (Core, the proof of `lem:third-exists`): there is `β > 0`, depending on the numbers of the minimisers and on `ϑ`, with the following property. Let `Zc` be the centre of a component `X` with data regular with the constant `2β`, and `Z` that of the chain, whose second configuration has plaquettes of at most `β(a₀/a_j)²`. At one configuration `𝐔` let the data of the last stage be a move of those of `Zc` by at most `β`, and those of the second link a move of its data at the centre by at most `β`; let the reference fields and the fields of the box be small. Then the averages of the last stage at the centre are regular with the constant `ϑ` for the outer sequence localised to a part `X₀` of `X`, which contains the box with its distance and lies in the last domain of the localisation to `X`, and those of the second configuration at the centre are a move of them by at most `ϑ`. -/
theorem exists_realAverages_lastStage {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {ϑ : ℝ} (hϑ : 0 < ϑ) :
    ∃ β : ℝ, 0 < β ∧ ∀ {eMc : ℕ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {X X₀ : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳), X₀ ⊆ X → (∀ z ∈ ℓ.treatedBox P X, ∀ w ∉ (C.pi n ℓ.ord_le).unionSites X₀, 3 * (C.M * C.R n * C.L ^ n) ≤ dinf z w) → ∀ (hL : 28 ≤ C.L) {Y₂ : Finset (Site C.size)}, (C.pi n ℓ.ord_le).IsUnion Y₂ → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₂ →
      (∀ m ≤ n, (C.pi n ℓ.ord_le).unionSites X₀ ⊆ minimalDomain C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ ((C.pi n ℓ.ord_le).unionSites X) m) →
      ∀ {Kd : BackgroundFieldNumbers} {ε : ℝ} {Zc : ℓ.RealCentre P X 𝔫.cubeTest.hG} {Z : ℓ.ChainCentre G}, (h𝒳 X hX).IsRegularCentre hL 𝔫 Kd ε Zc →
      IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) Zc.data (2 * β) →
      0 ≤ ε → ε ≤ K.a₁v → IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data ε →
      restrict (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) Z.field₂ = axialMinimiser 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.hG (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).HasSmallPlaquettesOn (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) Z.field₂ β →
      ∀ {U U₂ : Config N C.size} {H₂ : Form1 N C.size} {W₀ V₀ F : ComplexData N C.toScales} {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ},
      (∀ i (hi : i ≤ C.k), G.IsMoveOn (((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Zc.data.toComplex i) β ((h𝒳 X hX).lastStageData hL 𝔫 (C.complexAverages U n) V₀ B' F i)) →
      (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi ∩ C.bondsWithin i hi (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) ((h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data.toComplex i) β
        (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 W₀ U) H₂ U₂ i)) →
      (∀ b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P X), W₀ n b.1 b.2 = V₀ n b.1 b.2) → (∀ i (hi : i ≤ C.k), i < n → ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi, G.IsMoveOn {b} 1 β (V₀ i)) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳 X hX).boxBonds hL i hi, B' i b ∈ G.lie ∧ ‖B' i b‖ ≤ β) →
      (∀ (hh : P.oldOrder n ≤ C.k) (b : Fin 4 × Site (C.cellNum (P.oldOrder n))), C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 → ‖((Zc.data (P.oldOrder n) b.1 b.2 : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ 4 * β) →
      ∃ V' : Data G C.toScales, IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)) ((C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V' ϑ ∧
        (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi ∩ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) ϑ (C.complexAverages (Zc.field P.depth).toConfig i)) ∧
        (∀ i (hi : i ≤ C.k), G.IsMoveOn ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi ∩ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) (V'.toComplex i) ϑ (C.complexAverages Z.field₂.toConfig i)) := by
  obtain ⟨Cs, hCs, cs, hcs, Hdev⟩ := exists_bondDeviation_averages_lastStage_le (G := G) hr hG L
  obtain ⟨ca, hca, Hagree⟩ := DomainSeq.exists_averagesAgree_of_mem_regularFields (G := G) hr L
  obtain ⟨r₀, hr₀, hexp⟩ := G.exists_lieC_eq_expU_of_near
  have hreg : 0 < regAvgSmallConst G r L := regAvgSmallConst_pos G hr.pos (by have := K.one_lt_L; omega)
  have hB₃ : 0 ≤ K.B₃ := K.B₃_nonneg
  -- one number for all the smallness conditions
  obtain ⟨β, hβ₀, hβ₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ : ∃ β : ℝ, 0 < β ∧ β ≤ 1 / 256 ∧ 2 * ((L : ℝ) ^ 2 + 1) * β ≤ K.a₁v ∧ K.B₃ * (2 * ((L : ℝ) ^ 2 + 1) * β) ≤ cs ∧
      K.B₃ * (2 * ((L : ℝ) ^ 2 + 1) * β) ≤ ca ∧ (L : ℝ) ^ 2 * β ≤ regAvgSmallConst G r L ∧ (L : ℝ) ^ 2 * (K.B₃ * (2 * ((L : ℝ) ^ 2 + 1) * β)) ≤ regAvgSmallConst G r L ∧
      2 * ((L : ℝ) ^ 2 * (K.B₃ * (2 * ((L : ℝ) ^ 2 + 1) * β))) ≤ ϑ ∧ Cs * (K.B₃ * (2 * ((L : ℝ) ^ 2 + 1) * β)) + 2 * (36 * β) ≤ min r₀ (ϑ / 2) := by
    have key (c m : ℝ) (hc : 0 ≤ c) (hm : 0 < m) {t : ℝ} (ht : t ≤ m / (c + 1)) (ht₀ : 0 ≤ t) : c * t ≤ m := by
      have h₁ := (le_div_iff₀ (by linarith only [hc])).1 ht
      linarith only [h₁, ht₀]
    obtain ⟨q, hq₀, hq⟩ : ∃ q : ℝ, 0 ≤ q ∧ q = 2 * ((L : ℝ) ^ 2 + 1) := ⟨_, by positivity, rfl⟩
    have hL₀ : (0 : ℝ) ≤ (L : ℝ) ^ 2 := by positivity
    have hBq : 0 ≤ K.B₃ * q := mul_nonneg hB₃ hq₀
    have hCs₀ : 0 ≤ Cs := zero_le_one.trans hCs
    have hm : 0 < min r₀ (ϑ / 2) := lt_min hr₀ (half_pos hϑ)
    have ha₁ := K.a₁v_pos
    obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = min (min (1 / 256) (min (K.a₁v / (q + 1)) (min (cs / (K.B₃ * q + 1)) (ca / (K.B₃ * q + 1)))))
        (min (min (regAvgSmallConst G r L / ((L : ℝ) ^ 2 + 1)) (regAvgSmallConst G r L / ((L : ℝ) ^ 2 * (K.B₃ * q) + 1))) (min (ϑ / (2 * ((L : ℝ) ^ 2 * (K.B₃ * q)) + 1)) (min r₀ (ϑ / 2) / (Cs * (K.B₃ * q) + 72 + 1)))) := ⟨_, rfl⟩
    have hβ₀ : 0 < β := by
      rw [hβ]
      positivity
    have h := hβ.le
    simp only [le_min_iff] at h
    obtain ⟨⟨h₁, h₂, h₃, h₄⟩, ⟨h₅, h₆⟩, h₇, h₈⟩ := h
    have hβn := hβ₀.le
    refine ⟨β, hβ₀, h₁, ?_⟩
    rw [← hq]
    refine ⟨key _ _ hq₀ ha₁ h₂ hβn, ?_, ?_, key _ _ hL₀ hreg h₅ hβn, ?_, ?_, ?_⟩
    · exact (mul_assoc _ _ _).symm.trans_le (key _ _ hBq hcs h₃ hβn)
    · exact (mul_assoc _ _ _).symm.trans_le (key _ _ hBq hca h₄ hβn)
    · exact (show (L : ℝ) ^ 2 * (K.B₃ * (q * β)) = (L : ℝ) ^ 2 * (K.B₃ * q) * β by ring).trans_le (key _ _ (mul_nonneg hL₀ hBq) hreg h₆ hβn)
    · exact (show 2 * ((L : ℝ) ^ 2 * (K.B₃ * (q * β))) = 2 * ((L : ℝ) ^ 2 * (K.B₃ * q)) * β by ring).trans_le (key _ _ (mul_nonneg zero_le_two (mul_nonneg hL₀ hBq)) hϑ h₇ hβn)
    · exact (show Cs * (K.B₃ * (q * β)) + 2 * (36 * β) = (Cs * (K.B₃ * q) + 72) * β by ring).trans_le (key _ _ (add_nonneg (mul_nonneg hCs₀ hBq) (by norm_num)) hm h₈ hβn)
  refine ⟨β, hβ₀, ?_⟩
  intro eMc hMc C 𝔫 h𝔫 h𝔱 n ℓ P 𝒳 h𝒳 X X₀ hX hX₀ hΛ hL Y₂ hY₂ hXY hmin Kd ε Zc Z hZc hW hε hεa hV hF hplaq U U₂ H₂ W₀ V₀ F B' hlast hchart hWV hV₀ hB' hone
  obtain rfl := h𝔫.L_eq
  obtain rfl := h𝔫.r_eq
  obtain rfl := h𝔫.eMc_eq
  have hX' := h𝒳 X hX
  have hXX : (C.pi n ℓ.ord_le).unionSites X₀ ⊆ (C.pi n ℓ.ord_le).unionSites X := CubeGrid.unionSites_mono hX₀
  have hβn := hβ₀.le
  obtain ⟨a, haa⟩ : ∃ a, a = 2 * ((C.L : ℝ) ^ 2 + 1) * β := ⟨_, rfl⟩
  rw [← haa] at h₁ h₂ h₃ h₅ h₆ h₇
  have hL₀ : (0 : ℝ) ≤ (C.L : ℝ) ^ 2 * β := by positivity
  have ha₀ : 0 ≤ a := by rw [haa]; positivity
  have ha₂ : 2 * β ≤ a := by linarith only [haa, hL₀]
  have ha₃ : 2 * ((C.L : ℝ) ^ 2 * β) ≤ a := by linarith only [haa, hβn]
  have h𝔟 : 𝔫.toBoundaryParams.IsOfMinimiser K := ⟨h𝔫.cubeTest_eq, hMc⟩
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX'.isActive.depth_lt.le
  have HU := h𝔫.minimiserHyp_stageLocalSeq hX' hL P.depth
  have HV := h𝔟.minimiserHyp_outerSeqOn_linkSupport hK h𝒳 hL hY₂
  have HX := h𝔟.minimiserHyp_outerSeqOn_linkSupport hK h𝒳 hL (CubeGrid.isUnion_unionSites X₀)
  have haK : a ≤ 𝔫.cubeTest.a₁v := h𝔫.a₁v_eq ▸ h₁
  obtain ⟨V, hVV⟩ : ∃ V : Data G C.toScales, V = (h𝒳.secondLink 𝔫.toBoundaryParams hL Z).data := ⟨_, rfl⟩
  rw [← hVV] at hV hF
  -- the two minimal configurations
  have hdata : hX'.realLabelData hL 𝔫 Zc.data Zc.coord P.depth = Zc.data := hX'.realLabelData_of_not_lt hL 𝔫 (by omega)
  have hUr : restrict (ℓ.componentSupport X) (Zc.field P.depth) = axialMinimiser 𝔫.cubeTest.hr (hX'.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) 𝔫.cubeTest.hG (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v Zc.data := by
    have h := (hZc.restrict_field P.depth hdepth.le).trans (h𝔫.localMinimiser_eq_axialMinimiser h𝔱 hX' hL P.depth _)
    rwa [hdata] at h
  have hWa := hW.mono ha₂
  have hS₂ : (C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) ⊆ ℓ.componentSupport X := fun x hx ↦ mem_inter.2 ⟨hXX (mem_inter.1 hx).1, ℓ.linkSupport_subset_supportPlus (mem_inter.1 (mem_inter.1 hx).2).2⟩
  have hW₂ : (C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) ⊆ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := inter_subset_inter_right (hXX.trans hXY)
  have hUm : restrict (ℓ.componentSupport X) (Zc.field P.depth) ∈ constraintSet 𝔫.cubeTest.hr (hX'.stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) 𝔫.cubeTest.hG (K.B₃ * a) Zc.data := by
    rw [hUr]
    exact HU.toMinimiserUniquenessHyp.axialMinimiser_mem_constraintSet _ ha₀ haK hWa
  have hFm : restrict (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) Z.field₂ ∈ constraintSet 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.hG (K.B₃ * ε) V := by
    rw [hF]
    exact HV.toMinimiserUniquenessHyp.axialMinimiser_mem_constraintSet _ hε (h𝔫.a₁v_eq ▸ hεa) hV
  -- the data of the second link are the averages of the second configuration, hence regular with `a`
  have hFV : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi, (C.cells i hi).centre b.2 ∈ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) → (C.cells i hi).centre (b.2 + unit _ b.1) ∈ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) →
      V i b.1 b.2 = Data.averages 𝔫.cubeTest.hr Z.field₂ i b.1 b.2 := fun i hi b hb h₁ h₂ ↦ by
    rw [Data.averages_apply_congr_of_restrict_eq (restrict_extend V.background (restrict (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) Z.field₂)).symm hi (HV.containsLayerBlocks i hi b hb h₁ h₂), Data.averages_apply_of_le _ _ hi]
    exact (hFm.2 i hi b hb h₁ h₂).symm
  have hVa : IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V a := by
    obtain ⟨S₂, hS₂'⟩ := h𝔟.exists_support_outerSeqOn_linkSupport h𝒳 hL hY₂
    have hun : (C.toScales.grid 1 (C.one_le_mT.trans le_self_add)).IsUnion (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) := hS₂' ▸ S₂.isUnion_grid_one (by have := K.two_le_eM₁; omega)
    refine (DomainSeq.isRegularData_congr_of_layerBonds HV.two_mul_L_le HV.hasCollar.Ω_one_subset hun hFV).2 ?_
    exact (DomainSeq.HasSmallPlaquettesOn.isRegularData_averages hplaq 𝔫.cubeTest.hr HV.two_mul_L_le (fun _ ↦ subset_rfl) subset_rfl HV.hasCollar hβn h₄).mono ha₃
  -- the averages of the two configurations are the holomorphic ones
  have hΩ₂ (i) : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).Ω i ⊆ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω i := DomainSeq.localisedSeq_Ω_mono (hle := le_rfl) (hR := le_rfl) (fun _ ↦ subset_rfl) (hXX.trans hXY) i
  have hcells {i : ℕ} (hi : i ≤ C.k) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi)
      (hbW : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport))) : C.bondCells hi b ⊆ (C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) :=
    HX.containsLayerBlocks i hi b hb (Scales.mem_bondsWithin.1 hbW).1 (Scales.mem_bondsWithin.1 hbW).2
  have hagU : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).AveragesAgree 𝔫.cubeTest.hr ((C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) (Zc.field P.depth) :=
    Hagree rfl (hX'.stageLocalSeq hL 𝔫 P.depth) HU.two_mul_L_le (mul_nonneg hB₃ ha₀) h₃ hUm.1 fun i hi b hb hbW ↦
      ⟨Scales.bondsMeeting_mono (h𝒳.outerSeqOn_Ω_subset_stageLocalSeq hX hX₀ hL 𝔫 i) (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1), (hcells hi hb hbW).trans hS₂⟩
  have hFa : restrict (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) Z.field₂ ∈ regularFields (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.hG (K.B₃ * a) := by
    rw [hF]
    exact (HV.toMinimiserUniquenessHyp.axialMinimiser_mem_constraintSet _ ha₀ haK hVa).1
  have hagF : (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).AveragesAgree 𝔫.cubeTest.hr ((C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) Z.field₂ :=
    Hagree rfl (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) HV.two_mul_L_le (mul_nonneg hB₃ ha₀) h₃ hFa fun i hi b hb hbW ↦
      ⟨Scales.bondsMeeting_mono (hΩ₂ i) (Scales.mem_bondsMeeting.2 ((DomainSeq.mem_layerBonds _).1 hb).1), (hcells hi hb hbW).trans hW₂⟩
  refine ⟨Data.averages 𝔫.cubeTest.hr (Zc.field P.depth), ?_, fun i hi b hb ↦ ?_, fun i hi b hb ↦ ?_⟩
  · exact ((DomainSeq.HasSmallPlaquettesOn.of_restrict_mem_regularFields (mul_nonneg hB₃ ha₀) hUm.1).isRegularData_averages 𝔫.cubeTest.hr HX.two_mul_L_le (h𝒳.outerSeqOn_Ω_subset_stageLocalSeq hX hX₀ hL 𝔫) hS₂ HX.hasCollar (mul_nonneg hB₃ ha₀) h₅).mono h₆
  · obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
    refine ⟨0, (G.lieCSubmodule 𝔫.cubeTest.hG).zero_mem, by rw [norm_zero]; exact hϑ.le, ?_⟩
    rw [Scales.complexAverages_toConfig_apply (hagU i hi b hb₁ hb₂)]
    simp
  have hlt : P.oldOrder n < n := hX'.oldOrder_lt
  have hh : P.oldOrder n ≤ C.k := hlt.le.trans ℓ.ord_le
  -- moves with a common target
  have hcom {i : ℕ} {b : Fin 4 × Site (C.cellNum i)} {A B : GField G (C.cellNum i)} {T : Config N (C.cellNum i)} (h₁ : G.IsMoveOn {b} A.toConfig (6 * β) T) (h₂ : G.IsMoveOn {b} B.toConfig (6 * β) T) : bondDeviation A B b ≤ ENNReal.ofReal (36 * β) := by
    have hsymm {A : GField G (C.cellNum i)} (h : G.IsMoveOn {b} A.toConfig (6 * β) T) : G.IsMoveOn {b} T (6 * β) A.toConfig := fun c hc ↦ by
      obtain ⟨Y, hY, hYn, e⟩ := h c hc
      refine ⟨-Y, (G.lieCSubmodule 𝔫.cubeTest.hG).neg_mem hY, by rwa [norm_neg], ?_⟩
      rw [e, smul_neg, ← expU_inv, inv_mul_cancel_left]
    have h := (hsymm h₁).of_common 𝔫.cubeTest.hG (hsymm h₂) (by linarith only [hβ₁])
    exact (h.bondDeviation_le (by linarith only [hβ₁]) (mem_singleton_self b)).trans_eq (by congr 1; ring)
  have hcongr {i : ℕ} {b : Fin 4 × Site (C.cellNum i)} {A T T' : Config N (C.cellNum i)} {t : ℝ} (h : G.IsMoveOn {b} A t T) (e : T b.1 b.2 = T' b.1 b.2) : G.IsMoveOn {b} A t T' := fun c hc ↦ by
    obtain rfl := mem_singleton.1 hc
    obtain ⟨Y, hY, hYn, e'⟩ := h c hc
    exact ⟨Y, hY, hYn, e.symm.trans e'⟩
  have hΩo : outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω (n + 1) = ∅ := h𝒳.chainOuterSeq_Ω_succ (hL := hL) 𝔫.toBoundaryParams.M₁_le 𝔫.toBoundaryParams.eMc_add_two_le
  have hΩn (x : Site C.size) (hx : x ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω (n + 1)) : False := by
    have h := DomainSeq.localisedSeq_Ω_subset _ hx
    rw [hΩo] at h
    exact notMem_empty x h
  -- the bonds of the lattice `T^{(n)}` in `X` outside the box
  have hcoarse {c : Fin 4 × Site (C.cellNum n)} (hc₁ : (C.cells n ℓ.ord_le).centre c.2 ∈ (C.pi n ℓ.ord_le).unionSites X₀ \ ℓ.treatedBox P X) (hc₂ : (C.cells n ℓ.ord_le).centre (c.2 + unit _ c.1) ∈ (C.pi n ℓ.ord_le).unionSites X₀ \ ℓ.treatedBox P X) :
      G.IsMoveOn {c} (V n).toConfig β (C.complexAverages U n) := by
    have hbox {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X₀ \ ℓ.treatedBox P X) : x ∉ ℓ.treatedBoxRegion P 𝒳 := fun h ↦ (mem_sdiff.1 hx).2 (h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, hXX (mem_sdiff.1 hx).1⟩)
    have hmem {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X₀ \ ℓ.treatedBox P X) : x ∈ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) ∧ x ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω n := by
      obtain ⟨hxX₀, hxΛ⟩ := mem_sdiff.1 hx
      have hxX := hXX hxX₀
      have h := h𝒳.unionSites_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨hxX, fun h ↦ hxΛ (h𝒳.chainNbhd_two_inter_unionSites_subset_treatedBox hX (mem_inter.2 ⟨h, hxX⟩))⟩)
      have hold : x ∈ ℓ.chainOldΩ P 𝒳 n := h𝒳.treatedRegion_sdiff_subset_chainOldΩ (mem_sdiff.2 ⟨unionSites_subset_treatedRegion hX hxX, hbox hx⟩)
      have hO : x ∈ ℓ.chainOuterRegion P 𝒳 := (mem_inter.1 (mem_inter.1 h).2).1
      have hW : x ∈ ℓ.linkSupport := h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨(mem_inter.1 h).1, mem_compl.1 hO⟩)
      refine ⟨mem_inter.2 ⟨hXY hxX, mem_inter.2 ⟨hO, hW⟩⟩, mem_inter.2 ⟨(h𝒳.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL 𝔫.M₁_le 𝔫.eMc_add_two_le (mem_inter.1 (mem_inter.1 h).2).1 n).2 ?_, (minimalΩ_of_le le_rfl).ge (minimalDomain_mono hXY n (hmin n le_rfl hxX₀))⟩⟩
      rwa [chainCutSeq_Ω, chainCutΩ_of_gt hlt]
    have hcl : c ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds n ℓ.ord_le := (DomainSeq.mem_layerBonds _).2 ⟨.inl (hmem hc₁).2, hΩn _, hΩn _⟩
    have hout : c ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds n ℓ.ord_le := (DomainSeq.mem_layerBonds _).2 ⟨.inl (DomainSeq.localisedSeq_Ω_subset n (hmem hc₁).2),
      fun h ↦ notMem_empty _ (hΩo ▸ h), fun h ↦ notMem_empty _ (hΩo ▸ h)⟩
    have h := (hchart n ℓ.ord_le).mono (singleton_subset_iff.2 (mem_inter.2 ⟨hcl, Scales.mem_bondsWithin.2 ⟨(hmem hc₁).1, (hmem hc₂).1⟩⟩)) le_rfl
    rw [← hVV] at h
    refine hcongr h ?_
    rw [DomainSeq.linkData_of_mem ℓ.ord_le hout, pairCutData, ComplexData.piecewise_apply_of_notMem ℓ.ord_le fun h ↦ (Scales.mem_bondsMeeting.1 (mem_chainBoxBonds.1 h).2).elim (hbox hc₁) (hbox hc₂), ComplexData.piecewise_apply_of_notMem ℓ.ord_le fun h ↦ (mem_chainCutTrivialBonds.1 h).1.false]
  have hδ : ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi, b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) →
      bondDeviation (Data.averages 𝔫.cubeTest.hr (Zc.field P.depth) i) (Data.averages 𝔫.cubeTest.hr Z.field₂ i) b ≤ ENNReal.ofReal (Cs * (K.B₃ * a) + 2 * (36 * β)) := by
    refine Hdev h𝔫 h𝔱 h𝒳 hX hX₀ hΛ hL hXY hmin HV.toMinimiserUniquenessHyp (W := Zc.data) (V := V) (Vn := V n) ha₀ h₁ h₂ (by linarith only [hβn]) hWa hVa (fun c hc ↦ ?_) (fun c hc ↦ ?_) (fun hh b hb ↦ ?_) (fun i hi b hb hbY ↦ ?_) (fun i hi b hb hbs hbW ↦ ?_) hUr hF
    · -- the bonds of the scale `n` outside the box: both data are the average of the pair
      obtain ⟨hc₁, hc₂⟩ := Scales.mem_bondsWithin.1 hc
      have hst {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X₀ \ ℓ.treatedBox P X) : x ∈ (hX'.stageLocalSeq hL 𝔫 P.depth).Ω n ∧ x ∉ (hX'.stageLocalSeq hL 𝔫 P.depth).Ω (n + 1) := by
        obtain ⟨hxX₀, hxΛ⟩ := mem_sdiff.1 hx
        have hxX := hXX hxX₀
        have hold : x ∈ ℓ.chainOldΩ P 𝒳 n := h𝒳.treatedRegion_sdiff_subset_chainOldΩ (mem_sdiff.2 ⟨unionSites_subset_treatedRegion hX hxX, fun h ↦ hxΛ (h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, hxX⟩)⟩)
        refine ⟨mem_inter.2 ⟨(h𝒳.mem_stageSeq_Ω_iff hX hL hxX).2 hold, (minimalΩ_of_le le_rfl).ge (hmin n le_rfl hxX₀)⟩, fun h ↦ ?_⟩
        have h' : x ∈ minimalΩ C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X) n (n + 1) := (mem_inter.1 h).2
        rw [minimalΩ_of_lt n.lt_succ_self] at h'
        exact notMem_empty x h'
      have hcl : c ∈ (hX'.stageLocalSeq hL 𝔫 P.depth).layerBonds n ℓ.ord_le := (DomainSeq.mem_layerBonds _).2 ⟨.inl (hst hc₁).1, (hst hc₁).2, (hst hc₂).2⟩
      have hsd : c ∈ hX'.stageDataBonds hL 𝔫 P.depth n ℓ.ord_le := mem_inter.2 ⟨hcl, Scales.bondsWithin_mono (sdiff_subset.trans hXX) hc⟩
      have hbB : c ∉ hX'.boxBonds hL n ℓ.ord_le := fun h ↦ (Scales.mem_bondsMeeting.1 ((hX'.mem_boxBonds hL).1 h).2.1).elim (fun h ↦ (mem_sdiff.1 hc₁).2 (mem_sdiff.1 h).1) fun h ↦ (mem_sdiff.1 hc₂).2 (mem_sdiff.1 h).1
      have hbO : c ∉ C.bondsMeeting n ℓ.ord_le (ℓ.oldNbhd X (P.oldOrder n) 1) := fun h ↦ (Scales.mem_bondsMeeting.1 h).elim
        (fun h ↦ (mem_sdiff.1 hc₁).2 (hX'.oldNbhd_oldOrder_three_subset_treatedBox (oldNbhd_mono (by norm_num) h))) fun h ↦ (mem_sdiff.1 hc₂).2 (hX'.oldNbhd_oldOrder_three_subset_treatedBox (oldNbhd_mono (by norm_num) h))
      have hm := hcongr ((hlast n ℓ.ord_le).mono (singleton_subset_iff.2 hcl) (show β ≤ 6 * β by linarith only [hβn])) ((hX'.lastStageData_apply_of_notMem hL 𝔫 hsd hbB hbO).trans (by rw [Scales.complexStraightData_self]))
      exact hcom hm ((hcoarse hc₁ hc₂).mono subset_rfl (by linarith only [hβn]))
    · rw [bondDeviation_self]
      exact zero_le
    · -- the bonds next to `𝒲₂`
      have hun : (C.cells (P.oldOrder n) hh).IsUnion (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) :=
        (h𝒳.isUnion_chainCollar (e := P.oldOrder n) (by omega) _).inter ((CubeGrid.isUnion_unionSites X).of_dvd ((Scales.cells_side_dvd_cells hh ℓ.ord_le hlt.le).trans (C.cells_side_dvd_pi ℓ.ord_le)))
      have hsub : C.bondCells hh b ⊆ ℓ.oldNbhd X (P.oldOrder n) 3 \ ℓ.oldNbhd X (P.oldOrder n) 1 := (Scales.bondCells_subset C.toScales hh hun (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1 hb).2).trans fun x hx ↦ by
        obtain ⟨hx₁, hxX⟩ := mem_inter.1 hx
        obtain ⟨hx₃, hx₁⟩ := mem_chainCollar.1 hx₁
        exact mem_sdiff.2 ⟨(h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hxX).1 hx₃, fun h ↦ hx₁ ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hxX).2 h)⟩
      have h := hone hh b hsub
      rw [bondDeviation_eq_ofReal]
      refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (h.trans (by linarith only [hβn])))
      congr 3
      exact mul_inv_eq_of_eq_mul (mul_one _).symm
    · -- the data of the second link are `1` there
      have hbn : b ∈ C.bondsWithin i hi (minimalDomain C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ Y₂ n) := by
        refine Scales.bondsWithin_mono (fun x hx ↦ ?_) hbY
        obtain ⟨hx₁, hxX⟩ := mem_inter.1 hx
        have hbox : x ∈ ℓ.treatedBox P X := hX'.oldNbhd_oldOrder_three_subset_treatedBox ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hxX).1 (mem_chainCollar.1 hx₁).1)
        have hdeep : ∀ w ∈ ((C.pi n ℓ.ord_le).unionSites X)ᶜ, C.M * C.R n * C.L ^ n ≤ 2 * dinf x w := fun w hw ↦ by
          have h₁ := hX'.distGE_treatedBox_compl x hbox w hw
          omega
        exact minimalDomain_mono hXY n (C.mem_minimalDomain_of_le_two_mul_dinf hL 𝔫.M₁_le 𝔫.eMc_add_two_le ℓ.ord_le hdeep le_rfl)
      have hbo : b ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].layerBonds i hi := DomainSeq.mem_layerBonds_of_localisedSeq hΩo hb hbn
      have hcut (x : Site C.size) (hx : x ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i) : x ∈ ℓ.chainCutΩ P 𝒳 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ i := by
        have h := h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔫.M₁_le 𝔫.eMc_add_two_le i hx
        rwa [chainCutSeq_Ω] at h
      rw [hVV]
      refine (Data.piecewise_apply_of_mem hi hbo).trans ?_
      exact h𝒳.chainCutData_eq_one hL hi (((DomainSeq.mem_layerBonds _).1 hbo).1.imp (hcut _) (hcut _)) (Scales.bondsWithin_mono inter_subset_left hbY)
    · -- the bonds which keep their layer
      obtain ⟨-, hbo, hst⟩ := mem_layerBonds_outerSeq_of_stageSeq hX hX₀ hb hbs (Scales.bondsWithin_mono (inter_subset_left.trans hXX) hbW)
      have hW' := (hlast i hi).mono (singleton_subset_iff.2 hst) (show β ≤ 6 * β by linarith only [hβn])
      have hV' : G.IsMoveOn {b} (V i).toConfig β (outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].linkData (ℓ.pairCutData P 𝒳 W₀ U) H₂ U₂ i) := by
        have h := (hchart i hi).mono (singleton_subset_iff.2 (mem_inter.2 ⟨hbo Y₂ (hXX.trans hXY), Scales.bondsWithin_mono hW₂ hbW⟩)) le_rfl
        rwa [← hVV] at h
      refine hcom hW' ?_
      have hbW' : b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X ∩ ℓ.chainOuterRegion P 𝒳) := Scales.bondsWithin_mono (inter_subset_inter hXX inter_subset_left) hbW
      rcases lastStageData_of_mem_layerBonds (𝔫 := 𝔫) hX hX₀ hb hbs hbW' (W₀ := W₀) (V₀ := V₀) (F := F) (U := U) (U₂ := U₂) (H₂ := H₂) (B' := B') with ⟨hbB, hL', h⟩ | ⟨-, -, hL', h⟩
      · -- the bonds of the box
        have hB : G.IsMoveOn {b} (V₀ i) β (hX'.lastStageData hL 𝔫 (C.complexAverages U n) V₀ B' F i) := fun c hc ↦ by
          obtain rfl := mem_singleton.1 hc
          exact ⟨B' i c, G.lie_subset_lieC (hB' i hi c hbB).1, (hB' i hi c hbB).2, hL'⟩
        rcases h with ⟨hin, h⟩ | ⟨rfl, h⟩
        · have h₁ := (hcongr (T' := 1) hV' h).trans 𝔫.cubeTest.hG (hV₀ i hi hin b hbB) (by linarith only [hβ₁])
          exact (h₁.trans 𝔫.cubeTest.hG hB (by linarith only [hβ₁])).mono subset_rfl (by linarith only [hβn])
        · have hbΛ : b ∈ C.bondsMeeting i ℓ.ord_le (ℓ.treatedBox P X) := Scales.bondsMeeting_mono sdiff_subset ((hX'.mem_boxBonds hL).1 hbB).2.1
          exact ((hcongr hV' (h.trans (hWV b hbΛ))).trans 𝔫.cubeTest.hG hB (by linarith only [hβ₁])).mono subset_rfl (by linarith only [hβn])
      · exact (hcongr hV' (h.trans hL'.symm)).mono subset_rfl (by linarith only [hβn])
  obtain ⟨hb₁, hb₂⟩ := mem_inter.1 hb
  have h := hδ i hi b hb₁ hb₂
  have hs₀ : 0 ≤ Cs * (K.B₃ * a) + 2 * (36 * β) := add_nonneg (mul_nonneg (zero_le_one.trans hCs) (mul_nonneg hB₃ ha₀)) (by linarith only [hβn])
  obtain ⟨h₈, h₉⟩ := le_min_iff.1 h₇
  rw [bondDeviation_comm, bondDeviation_eq_ofReal, ENNReal.ofReal_le_ofReal_iff hs₀] at h
  obtain ⟨l, hl, hln, e⟩ := hexp hs₀ h₈ (Subgroup.mem_sup_right (Data.averages 𝔫.cubeTest.hr Z.field₂ i b.1 b.2 * (Data.averages 𝔫.cubeTest.hr (Zc.field P.depth) i b.1 b.2)⁻¹).2) h
  refine ⟨l, hl, hln.trans (by linarith only [h₉]), ?_⟩
  rw [Scales.complexAverages_toConfig_apply (hagF i hi b hb₁ hb₂), ← e]
  exact (inv_mul_cancel_right _ _).symm

end CoreLean.WilsonLoop.Label.AreSmallOld

end
