module

public import CoreLean.WilsonLoop.Core.GluedSidesNear
public import CoreLean.WilsonLoop.Core.StageOuterBox
public import CoreLean.WilsonLoop.Core.StageOuterMove

/-!
# The averages of the last stage and of the second configuration at the real centre

Core, `lem:third-exists` ("The averages of `c₁^r`"), `cor:axial-straight`.

* `Label.AreSmallOld.exists_bondDeviation_averages_lastStage_le`: in a component `X` far from the complement of `Y₂` the averages of the last stage and of the second configuration are close to each other on the bonds of the layers of the outer sequence localised to `X`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.Label.AreSmallOld

open Finset SupportField

/-- **The averages of the last stage and of the second configuration** (Core, the proof of `lem:third-exists`): let `U` be a minimal configuration of the last stage of `X` for regular data `W`, and `F` one of the outer sequence localised to `Y₂` for regular data `V`, where `X` lies in the last domain of the localisation to `Y₂`. Let the two
data be within `δ` of each other on the bonds which keep their layer; next to `𝒲₂` let `W` be within `δ` of `1` and `V` be `1`; and let there be a field `Vn` of the scale `n` which is within `δ` of `V` in `X ∖ Λ_X`, such that `W` is on the outer bonds of the localisation to `X` within `δ` of the averages of the straight extension of `Vn`. Then the
averages of `U` and `F` are within `C_s B₃ a + 2δ` of each other on the bonds of the layers of the outer sequence localised to `X`. -/
theorem exists_bondDeviation_averages_lastStage_le {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hL : 28 ≤ C.L) {Y₂ : Finset (Site C.size)}, (C.pi n ℓ.ord_le).unionSites X ⊆ Y₂ →
      (∀ m ≤ n, (C.pi n ℓ.ord_le).unionSites X ⊆ minimalDomain C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ Y₂ m) →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).MinimiserUniquenessHyp 𝔫.cubeTest.hr (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v K.B₃ →
      ∀ {W V : Data G C.toScales} {Vn : GField G (C.cellNum n)} {a δ : ℝ}, 0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ cs → 0 ≤ δ →
      IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) W a →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V a →
      -- the outer bonds of the localisation to `X`
      (∀ i (hi : i ≤ C.k), ∀ b ∈ ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth).layerBonds i hi, b ∉ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds i hi → b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X) →
        bondDeviation (W i) (Data.averages 𝔫.cubeTest.hr (straightExt C.toScales n ℓ.ord_le Vn) i) b ≤ ENNReal.ofReal δ) →
      (∀ c ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X), bondDeviation (V n) Vn c ≤ ENNReal.ofReal δ) →
      -- the bonds next to `𝒲₂`
      (∀ hh, ∀ b ∈ C.bondsWithin (P.oldOrder n) hh (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X), bondDeviation (W (P.oldOrder n)) 1 b ≤ ENNReal.ofReal δ) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) → V i b.1 b.2 = 1) →
      -- the bonds which keep their layer
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi, b ∈ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds i hi →
        b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) → bondDeviation (W i) (V i) b ≤ ENNReal.ofReal δ) →
      ∀ {U F : GField G C.size}, restrict (ℓ.componentSupport X) U = axialMinimiser 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) 𝔫.cubeTest.hG (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v W →
      restrict (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) F = axialMinimiser 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.hG (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v V →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X)).layerBonds i hi, b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) →
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr F i) b ≤ ENNReal.ofReal (Cs * (K.B₃ * a) + 2 * δ) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_averages_straightExt_le_of_bondDeviation_le hr hG
  refine ⟨Cs, hCs, cs, hcs, ?_⟩
  intro K eMc C 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 X hX hL Y₂ hXY hmin HC W V Vn a δ ha haK hac hδ hW hV hout hVn hone hV₁ hdata U F hU hF j hj b hb hbW
  have hX' : ℓ.IsSmallOld P X := h𝒳 X hX
  have hlt : P.oldOrder n < n := hX'.oldOrder_lt
  have hh : P.oldOrder n ≤ C.k := hlt.le.trans ℓ.ord_le
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hCα : 0 ≤ Cs * (K.B₃ * a) := mul_nonneg (zero_le_one.trans hCs) hα
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
  have hb₁X := (mem_inter.1 h₁).1
  have hb₂X := (mem_inter.1 h₂).1
  have hW₂ : (C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) ⊆ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := inter_subset_inter_right hXY
  have hS₂ : (C.pi n ℓ.ord_le).unionSites X ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) ⊆ ℓ.componentSupport X := fun x hx ↦
    hX'.mem_componentSupport_of_notMem_oldNbhd (k := 2) (mem_inter.1 hx).1 fun h ↦ mem_compl.1 (mem_inter.1 (mem_inter.1 hx).2).1 (mem_chainNbhd.2 ⟨X, hX, h⟩)
  -- the domains of the two sequences
  have hsub : ∀ i, (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω i ⊆ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i := fun i x hx ↦ by
    have := h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔫.M₁_le 𝔫.eMc_add_two_le i (DomainSeq.localisedSeq_Ω_subset i hx)
    rwa [chainCutSeq_Ω] at this
  have hmem : ∀ i, ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) → x ∈ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i → x ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω i := fun i x hxX hxY hx ↦ by
    refine mem_inter.2 ⟨(h𝒳.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL 𝔫.M₁_le 𝔫.eMc_add_two_le (mem_inter.1 (mem_inter.1 hxY).2).1 i).2 (by rwa [chainCutSeq_Ω]), ?_⟩
    rcases le_or_gt i n with hin | hin
    · exact (minimalΩ_of_le hin).ge (hmin i hin hxX)
    · have := chainCutΩ_subset_chainOldΩ i hx
      rw [chainOldΩ_of_gt hin] at this
      exact absurd this (notMem_empty x)
  have hloc (i : ℕ) (x : Site C.size) (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X) : x ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X)).Ω i ↔
      x ∈ ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X) 𝔫.cubeTest.heMc le_rfl le_rfl n ℓ.ord_le).Ω i := by
    constructor
    · intro h
      exact mem_inter.2 ⟨DomainSeq.localisedSeq_Ω_mono (hle := le_rfl) (hR := le_rfl) (fun _ ↦ subset_rfl) hXY i h, (mem_inter.1 h).2⟩
    · intro h
      exact mem_inter.2 ⟨(mem_inter.1 (mem_inter.1 h).1).1, (mem_inter.1 h).2⟩
  have hjn : j ≤ n := DomainSeq.le_of_mem_layerBonds (DomainSeq.localisedSeq_Ω_of_lt n.lt_succ_self) hb
  -- the two configurations are minimal, with their data
  have HU := (hS.minimiserHyp_stageLocalSeq hX' hL P.depth).toMinimiserUniquenessHyp
  have haK' : a ≤ 𝔫.cubeTest.a₁v := hS.a₁v_eq ▸ haK
  have hdU (hbs : b ∈ (hX'.stageLocalSeq hL 𝔫 P.depth).layerBonds j hj) : Data.averages 𝔫.cubeTest.hr U j b.1 b.2 = W j b.1 b.2 := by
    rw [Data.averages_apply_congr_of_restrict_eq (hU.trans (restrict_extend W.background _).symm) hj (HU.containsLayerBlocks j hj b hbs (hS₂ h₁) (hS₂ h₂)), Data.averages_apply_of_le _ _ hj]
    exact (HU.axialMinimiser_mem_constraintSet _ ha haK' hW).2 j hj b hbs (hS₂ h₁) (hS₂ h₂)
  have hdC (hbs : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds j hj) : Data.averages 𝔫.cubeTest.hr F j b.1 b.2 = V j b.1 b.2 := by
    rw [Data.averages_apply_congr_of_restrict_eq (hF.trans (restrict_extend V.background _).symm) hj (HC.containsLayerBlocks j hj b hbs (hW₂ h₁) (hW₂ h₂)), Data.averages_apply_of_le _ _ hj]
    exact (HC.axialMinimiser_mem_constraintSet _ ha haK' hV).2 j hj b hbs (hW₂ h₁) (hW₂ h₂)
  have hbΩ : b ∈ C.bondsMeeting j hj (ℓ.chainOldΩ P 𝒳 j) := Scales.mem_bondsMeeting.2 <| ((DomainSeq.mem_layerBonds _).1 hb).1.imp
    (fun h ↦ chainCutΩ_subset_chainOldΩ j (hsub j (mem_inter.1 ((hloc j _ hb₁X).1 h)).1)) (fun h ↦ chainCutΩ_subset_chainOldΩ j (hsub j (mem_inter.1 ((hloc j _ hb₂X).1 h)).1))
  by_cases hs : b ∈ C.bondsMeeting j hj (ℓ.chainStrip P 𝒳 (C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n)))
  · -- a bond next to the surface: both averages are near `1`
    obtain ⟨hjh, hbY⟩ := h𝒳.le_oldOrder_and_mem_bondsWithin_chainCollar hL 𝔫.eMc_add_two_le hbΩ hs
    obtain ⟨hY₁, hY₂⟩ := Scales.mem_bondsWithin.1 hbY
    have hbc : b ∈ C.bondsWithin j hj (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) := Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hY₁, hb₁X⟩, mem_inter.2 ⟨hY₂, hb₂X⟩⟩
    have hnot {x : Site C.size} (hx : x ∈ ℓ.chainCollar P 𝒳) (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxΩ : x ∉ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X)).Ω (j + 1)) : x ∉ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω (j + 1) := fun h ↦ by
      refine hxΩ ((hloc _ x hxX).2 (mem_inter.2 ⟨h, (minimalΩ_of_le (by omega)).ge ?_⟩))
      exact hX'.oldNbhd_subset_minimalDomain (by norm_num) hL 𝔫.M₁_le 𝔫.eMc_add_two_le le_rfl hlt hjh ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) hxX).1 (mem_chainCollar.1 hx).1)
    obtain ⟨hb₀, hb₃, hb₄⟩ := (DomainSeq.mem_layerBonds _).1 hb
    have hbD : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds j hj := (DomainSeq.mem_layerBonds _).2
      ⟨hb₀.imp (fun h ↦ (mem_inter.1 ((hloc j _ hb₁X).1 h)).1) (fun h ↦ (mem_inter.1 ((hloc j _ hb₂X).1 h)).1), hnot hY₁ hb₁X hb₃, hnot hY₂ hb₂X hb₄⟩
    rw [bondDeviation_congr rfl (W' := 1) ((hdC hbD).trans (hV₁ j hj b hbD hbc))]
    have hsubS := h𝒳.chainCollar_inter_subset_stageLocalSeq hX hL 𝔫
    have hY : (C.cells (P.oldOrder n) hh).IsUnion (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) :=
      (h𝒳.isUnion_chainCollar (e := P.oldOrder n) (by omega) _).inter ((CubeGrid.isUnion_unionSites X).of_dvd ((Scales.cells_side_dvd_cells hh ℓ.ord_le hlt.le).trans (C.cells_side_dvd_pi ℓ.ord_le)))
    obtain rfl := hS.r_eq
    have key := H HU ha haK' K.B₃_nonneg hac hδ hW hU hh hY (fun x hx ↦ mem_inter.2 ⟨hX'.mem_componentSupport_of_notMem_oldNbhd (mem_inter.1 hx).2 fun h ↦ (mem_chainCollar.1 (mem_inter.1 hx).1).2 (mem_chainNbhd.2 ⟨X, hX, h⟩), hsubS hx⟩)
      (A := 1) (fun c hc ↦ hone hh c hc) hj hjh b hbc
    have h1 : Data.averages 𝔫.cubeTest.hr (straightExt C.toScales (P.oldOrder n) hh 1) j = 1 := by
      rw [straightExt_one, Data.averages_apply_of_le _ _ hj, fieldAverage_one]
    rw [h1] at key
    exact key.trans (ENNReal.ofReal_le_ofReal (by linarith only [hδ]))
  -- elsewhere the two sequences have the same domains
  have hs₁ := not_or.1 (mt Scales.mem_bondsMeeting.2 hs)
  have hbs : b ∈ (hX'.stageLocalSeq hL 𝔫 P.depth).layerBonds j hj := by
    refine (DomainSeq.mem_layerBonds_congr fun i x _ hx ↦ ?_).1 hb
    rcases hx with rfl | rfl
    · exact (hloc i _ hb₁X).trans (h𝒳.mem_localisedSeq_Ω_iff_of_notMem_chainStrip hX hL 𝔫 hsub hmem hb₁X (hW₂ h₁) hs₁.1)
    · exact (hloc i _ hb₂X).trans (h𝒳.mem_localisedSeq_Ω_iff_of_notMem_chainStrip hX hL 𝔫 hsub hmem hb₂X (hW₂ h₂) hs₁.2)
  by_cases hl : b ∈ (hX'.stageSeq hL P.depth).layerBonds j hj
  · -- both averages are data
    have hbC : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds j hj := (mem_layerBonds_outerSeq_of_stageSeq hX hb hl (Scales.mem_bondsWithin.2 ⟨hb₁X, hb₂X⟩)).2.1 Y₂ hXY
    rw [bondDeviation_congr (hdU hbs) (hdC hbC)]
    exact (hdata j hj b hb hl hbW).trans (ENNReal.ofReal_le_ofReal (by linarith only [hδ, hCα]))
  -- an outer bond of the localisation: both averages are near those of the straight extension
  have hbΛ : b ∉ C.bondsMeeting j hj (ℓ.treatedBox P X) := fun h ↦ hl (hX'.mem_layerBonds_stageSeq_of_mem_treatedBox hL 𝔫 hbs h)
  have hΛ₁ := not_or.1 (mt Scales.mem_bondsMeeting.2 hbΛ)
  have hDn : (C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X ⊆ (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) ∩ ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω n \ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω (n + 1)) := fun x hx ↦ by
    obtain ⟨hxX, hxΛ⟩ := mem_sdiff.1 hx
    have hxW : x ∈ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := by
      have h := h𝒳.unionSites_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨hxX, fun h ↦ hxΛ (h𝒳.chainNbhd_two_inter_unionSites_subset_treatedBox hX (mem_inter.2 ⟨h, hxX⟩))⟩)
      have hO : x ∈ ℓ.chainOuterRegion P 𝒳 := (mem_inter.1 (mem_inter.1 h).2).1
      exact mem_inter.2 ⟨hXY hxX, mem_inter.2 ⟨hO, h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨(mem_inter.1 h).1, mem_compl.1 hO⟩)⟩⟩
    have hold : x ∈ ℓ.chainOldΩ P 𝒳 n := h𝒳.treatedRegion_sdiff_subset_chainOldΩ (mem_sdiff.2 ⟨unionSites_subset_treatedRegion hX hxX, fun h ↦ hxΛ (h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, hxX⟩)⟩)
    refine mem_inter.2 ⟨hxW, mem_sdiff.2 ⟨hmem n x hxX hxW (by rwa [chainCutΩ_of_gt hlt]), fun h ↦ ?_⟩⟩
    have h' := chainCutΩ_subset_chainOldΩ _ (hsub _ h)
    rw [chainOldΩ_of_gt n.lt_succ_self] at h'
    exact notMem_empty x h'
  have hbo : bondDeviation (W j) (Data.averages 𝔫.cubeTest.hr (straightExt C.toScales n ℓ.ord_le Vn) j) b ≤ ENNReal.ofReal δ := hout j hj b hbs hl (Scales.mem_bondsWithin.2 ⟨hb₁X, hb₂X⟩)
  have hun : (C.cells n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X \ ℓ.treatedBox P X) := ((CubeGrid.isUnion_unionSites X).sdiff hX'.isUnion_treatedBox).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  rw [bondDeviation_congr (hdU hbs) rfl]
  obtain rfl := hS.r_eq
  have key := H HC ha haK' K.B₃_nonneg hac hδ hV hF ℓ.ord_le hun hDn (A := Vn) (fun c hc ↦ hVn c hc) hj hjn b (Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨hb₁X, hΛ₁.1⟩, mem_sdiff.2 ⟨hb₂X, hΛ₁.2⟩⟩)
  rw [bondDeviation_comm] at key
  refine (bondDeviation_le_add _ (Data.averages 𝔫.cubeTest.hr (straightExt C.toScales n ℓ.ord_le Vn) j) _ b).trans ((add_le_add hbo key).trans ?_)
  rw [← ENNReal.ofReal_add hδ (add_nonneg hCα hδ)]
  exact ENNReal.ofReal_le_ofReal (by linarith only)

end CoreLean.WilsonLoop.Label.AreSmallOld

end
