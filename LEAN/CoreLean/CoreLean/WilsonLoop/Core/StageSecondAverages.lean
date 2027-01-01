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

open Finset SupportField Blocks

/-- **The averages of the last stage and of the second configuration** (Core, the proof of `lem:third-exists`): let `U` be a minimal configuration of the last stage of `X` for regular data `W`, and `F` one of the outer sequence localised to `Y₂ ⊇ X` for regular data `V`. Let the union `X₀` of cubes of `π_n` contain the box of `X` with its distance and lie
in the last domain of the localisation to `X`. Let the two data be within `δ` of each other on the bonds which keep their layer; next to `𝒲₂` let `W` be within `δ` of `1` and `V` be `1`; and let there be a field `Vn` of the scale `n` of which both data are within `δ` in `X₀ ∖ Λ_X`. Then the averages of `U` and `F` are within
`C_s B₃ a + 2δ` of each other on the bonds of the layers of the outer sequence localised to `X₀`. -/
theorem exists_bondDeviation_averages_lastStage_le {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ Cs : ℝ, 1 ≤ Cs ∧ ∃ cs : ℝ, 0 < cs ∧ ∀ {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P 𝒳) {X X₀ : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳), X₀ ⊆ X → (∀ z ∈ ℓ.treatedBox P X, ∀ w ∉ (C.pi n ℓ.ord_le).unionSites X₀, 3 * (C.M * C.R n * C.L ^ n) ≤ dinf z w) → ∀ (hL : 28 ≤ C.L) {Y₂ : Finset (Site C.size)}, (C.pi n ℓ.ord_le).unionSites X ⊆ Y₂ →
      (∀ m ≤ n, (C.pi n ℓ.ord_le).unionSites X₀ ⊆ minimalDomain C.toScales 𝔫.toBoundaryParams.eMc 𝔫.toBoundaryParams.M₁ ((C.pi n ℓ.ord_le).unionSites X) m) →
      (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).MinimiserUniquenessHyp 𝔫.cubeTest.hr (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v K.B₃ →
      ∀ {W V : Data G C.toScales} {Vn : GField G (C.cellNum n)} {a δ : ℝ}, 0 ≤ a → a ≤ K.a₁v → K.B₃ * a ≤ cs → 0 ≤ δ →
      IsRegularData 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) W a →
      IsRegularData 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) V a →
      -- the bonds of the scale `n` outside the box
      (∀ c ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X₀ \ ℓ.treatedBox P X), bondDeviation (W n) Vn c ≤ ENNReal.ofReal δ) →
      (∀ c ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X₀ \ ℓ.treatedBox P X), bondDeviation (V n) Vn c ≤ ENNReal.ofReal δ) →
      -- the bonds next to `𝒲₂`
      (∀ hh, ∀ b ∈ C.bondsWithin (P.oldOrder n) hh (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X), bondDeviation (W (P.oldOrder n)) 1 b ≤ ENNReal.ofReal δ) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds i hi, b ∈ C.bondsWithin i hi (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) → V i b.1 b.2 = 1) →
      -- the bonds which keep their layer
      (∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi, b ∈ ((h𝒳 X hX).stageSeq hL P.depth).layerBonds i hi →
        b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) → bondDeviation (W i) (V i) b ≤ ENNReal.ofReal δ) →
      ∀ {U F : GField G C.size}, restrict (ℓ.componentSupport X) U = axialMinimiser 𝔫.cubeTest.hr ((h𝒳 X hX).stageLocalSeq hL 𝔫 P.depth) (ℓ.componentSupport X) 𝔫.cubeTest.hG (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v W →
      restrict (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) F = axialMinimiser 𝔫.cubeTest.hr (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂) (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) 𝔫.cubeTest.hG (TransportRule.mean C.toScales 𝔫.cubeTest.hr 𝔫.cubeTest.hG) 𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v V →
      ∀ i (hi : i ≤ C.k), ∀ b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).layerBonds i hi, b ∈ C.bondsWithin i hi ((C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) →
        bondDeviation (Data.averages 𝔫.cubeTest.hr U i) (Data.averages 𝔫.cubeTest.hr F i) b ≤ ENNReal.ofReal (Cs * (K.B₃ * a) + 2 * δ) := by
  obtain ⟨Cs, hCs, cs, hcs, H⟩ := exists_bondDeviation_averages_straightExt_le_of_bondDeviation_le hr hG
  refine ⟨2 * Cs, by linarith only [hCs], cs, hcs, ?_⟩
  intro K eMc C 𝔫 hS h𝔱 n ℓ P 𝒳 h𝒳 X X₀ hX hX₀ hΛ hL Y₂ hXY hmin HC W V Vn a δ ha haK hac hδ hW hV hWn hVn hone hV₁ hdata U F hU hF j hj b hb hbW
  have hX' : ℓ.IsSmallOld P X := h𝒳 X hX
  have hlt : P.oldOrder n < n := hX'.oldOrder_lt
  have hh : P.oldOrder n ≤ C.k := hlt.le.trans ℓ.ord_le
  have hα : 0 ≤ K.B₃ * a := mul_nonneg K.B₃_nonneg ha
  have hCα : 0 ≤ Cs * (K.B₃ * a) := mul_nonneg (zero_le_one.trans hCs) hα
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hbW
  have hXX : (C.pi n ℓ.ord_le).unionSites X₀ ⊆ (C.pi n ℓ.ord_le).unionSites X := CubeGrid.unionSites_mono hX₀
  have hb₁X₀ := (mem_inter.1 h₁).1
  have hb₂X₀ := (mem_inter.1 h₂).1
  have hb₁X := hXX hb₁X₀
  have hb₂X := hXX hb₂X₀
  have hW₂ : (C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) ⊆ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) := inter_subset_inter_right (hXX.trans hXY)
  have hS₂ : (C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) ⊆ ℓ.componentSupport X := fun x hx ↦
    hX'.mem_componentSupport_of_notMem_oldNbhd (k := 2) (hXX (mem_inter.1 hx).1) fun h ↦ mem_compl.1 (mem_inter.1 (mem_inter.1 hx).2).1 (mem_chainNbhd.2 ⟨X, hX, h⟩)
  -- the domains of the two sequences
  have hsub : ∀ i, (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω i ⊆ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i := fun i x hx ↦ by
    have := h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔫.M₁_le 𝔫.eMc_add_two_le i (DomainSeq.localisedSeq_Ω_subset i hx)
    rwa [chainCutSeq_Ω] at this
  have hmem : ∀ i, ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X₀, x ∈ Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) → x ∈ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i → x ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω i := fun i x hxX hxY hx ↦ by
    refine mem_inter.2 ⟨(h𝒳.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL 𝔫.M₁_le 𝔫.eMc_add_two_le (mem_inter.1 (mem_inter.1 hxY).2).1 i).2 (by rwa [chainCutSeq_Ω]), ?_⟩
    rcases le_or_gt i n with hin | hin
    · exact (minimalΩ_of_le hin).ge (minimalDomain_mono hXY i (hmin i hin hxX))
    · have := chainCutΩ_subset_chainOldΩ i hx
      rw [chainOldΩ_of_gt hin] at this
      exact absurd this (notMem_empty x)
  have hloc (i : ℕ) (x : Site C.size) (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X₀) : x ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).Ω i ↔
      x ∈ ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).localisedSeq 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X₀) 𝔫.cubeTest.heMc le_rfl le_rfl n ℓ.ord_le).Ω i := by
    constructor
    · intro h
      exact mem_inter.2 ⟨DomainSeq.localisedSeq_Ω_mono (hle := le_rfl) (hR := le_rfl) (fun _ ↦ subset_rfl) (hXX.trans hXY) i h, (mem_inter.1 h).2⟩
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
    (fun h ↦ chainCutΩ_subset_chainOldΩ j (hsub j (mem_inter.1 ((hloc j _ hb₁X₀).1 h)).1)) (fun h ↦ chainCutΩ_subset_chainOldΩ j (hsub j (mem_inter.1 ((hloc j _ hb₂X₀).1 h)).1))
  by_cases hs : b ∈ C.bondsMeeting j hj (ℓ.chainStrip P 𝒳 (C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n)))
  · -- a bond next to the surface: both averages are near `1`
    obtain ⟨hjh, hbY⟩ := h𝒳.le_oldOrder_and_mem_bondsWithin_chainCollar hL 𝔫.eMc_add_two_le hbΩ hs
    obtain ⟨hY₁, hY₂⟩ := Scales.mem_bondsWithin.1 hbY
    have hbc : b ∈ C.bondsWithin j hj (ℓ.chainCollar P 𝒳 ∩ (C.pi n ℓ.ord_le).unionSites X) := Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hY₁, hb₁X⟩, mem_inter.2 ⟨hY₂, hb₂X⟩⟩
    have hnot {x : Site C.size} (hx : x ∈ ℓ.chainCollar P 𝒳) (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X₀) (hxΩ : x ∉ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).Ω (j + 1)) : x ∉ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω (j + 1) := fun h ↦ by
      refine hxΩ ((hloc _ x hxX).2 (mem_inter.2 ⟨h, (minimalΩ_of_le (by omega)).ge ?_⟩))
      have hbox : x ∈ ℓ.treatedBox P X := hX'.oldNbhd_oldOrder_three_subset_treatedBox ((h𝒳.mem_chainNbhd_iff_of_mem_unionSites hX (by norm_num) (hXX hxX)).1 (mem_chainCollar.1 hx).1)
      exact C.mem_minimalDomain_of_le_two_mul_dinf hL 𝔫.M₁_le 𝔫.eMc_add_two_le ℓ.ord_le (fun w hw ↦ by have := hΛ x hbox w (mem_compl.1 hw); omega) (by omega)
    obtain ⟨hb₀, hb₃, hb₄⟩ := (DomainSeq.mem_layerBonds _).1 hb
    have hbD : b ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).layerBonds j hj := (DomainSeq.mem_layerBonds _).2
      ⟨hb₀.imp (fun h ↦ (mem_inter.1 ((hloc j _ hb₁X₀).1 h)).1) (fun h ↦ (mem_inter.1 ((hloc j _ hb₂X₀).1 h)).1), hnot hY₁ hb₁X₀ hb₃, hnot hY₂ hb₂X₀ hb₄⟩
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
    exact key.trans (ENNReal.ofReal_le_ofReal (by linarith only [hδ, hCα]))
  -- elsewhere the two sequences have the same domains
  have hs₁ := not_or.1 (mt Scales.mem_bondsMeeting.2 hs)
  by_cases hl : b ∈ (hX'.stageSeq hL P.depth).layerBonds j hj
  · -- both averages are data
    obtain ⟨-, hbC, hbs⟩ := mem_layerBonds_outerSeq_of_stageSeq hX hX₀ hb hl (Scales.mem_bondsWithin.2 ⟨hb₁X, hb₂X⟩)
    rw [bondDeviation_congr (hdU hbs) (hdC (hbC Y₂ (hXX.trans hXY)))]
    exact (hdata j hj b hb hl hbW).trans (ENNReal.ofReal_le_ofReal (by linarith only [hδ, hCα]))
  -- a bond with an end in the box keeps its layer
  have hbΛ : b ∉ C.bondsMeeting j hj (ℓ.treatedBox P X) := fun h ↦ by
    have hlen : dinf ((C.cells j hj).centre b.2) ((C.cells j hj).centre (b.2 + unit _ b.1)) ≤ C.L ^ j := (C.cells j hj).dinf_centre_add_unit_le b.2 b.1
    have hlen' : dinf ((C.cells j hj).centre (b.2 + unit _ b.1)) ((C.cells j hj).centre b.2) ≤ C.L ^ j := (dinf_comm _ _).trans_le hlen
    have hpow : C.L ^ j ≤ C.M * C.R n * C.L ^ n := (Nat.pow_le_pow_right C.L_pos hjn).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos C.L_pos _) (pow_pos C.L_pos _)))
    have hdeep {x : Site C.size} (hx : x = (C.cells j hj).centre b.2 ∨ x = (C.cells j hj).centre (b.2 + unit _ b.1)) (w : Site C.size) (hw : w ∈ ((C.pi n ℓ.ord_le).unionSites X₀)ᶜ) : C.M * C.R n * C.L ^ n ≤ 2 * dinf x w := by
      have hw' := mem_compl.1 hw
      rcases Scales.mem_bondsMeeting.1 h with h₀ | h₀ <;> have h₁ := hΛ _ h₀ w hw' <;> rcases hx with rfl | rfl
      · omega
      · have h₂ := dinf_triangle ((C.cells j hj).centre b.2) ((C.cells j hj).centre (b.2 + unit _ b.1)) w
        omega
      · have h₂ := dinf_triangle ((C.cells j hj).centre (b.2 + unit _ b.1)) ((C.cells j hj).centre b.2) w
        omega
      · omega
    have hcut : ∀ i, outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i ⊆ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i := fun i x hx ↦ by
      have h₁ := h𝒳.chainOuterSeq_Ω_subset_chainCutSeq_Ω hL 𝔫.M₁_le 𝔫.eMc_add_two_le i hx
      rwa [chainCutSeq_Ω] at h₁
    have hcut' : ∀ i, ∀ x ∈ (C.pi n ℓ.ord_le).unionSites X, x ∈ ℓ.chainOuterRegion P 𝒳 → x ∈ ℓ.chainCutΩ P 𝒳 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ i → x ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i := fun i x _ hxO hx ↦
      (h𝒳.mem_chainOuterSeq_Ω_iff_mem_chainCutSeq_Ω hL 𝔫.M₁_le 𝔫.eMc_add_two_le hxO i).2 (by rwa [chainCutSeq_Ω])
    have hiff (i : ℕ) {x : Site C.size} (hx : x = (C.cells j hj).centre b.2 ∨ x = (C.cells j hj).centre (b.2 + unit _ b.1)) (hxX : x ∈ (C.pi n ℓ.ord_le).unionSites X) (hxO : x ∈ ℓ.chainOuterRegion P 𝒳) (hxs : x ∉ ℓ.chainStrip P 𝒳 (C.minimalDepthBound 𝔫.cubeTest.eMc (P.oldOrder n))) :
        x ∈ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites X₀)).Ω i ↔ x ∈ (hX'.stageLocalSeq hL 𝔫 P.depth).Ω i := by
      refine Iff.trans ⟨fun h ↦ DomainSeq.localisedSeq_Ω_mono (hle := le_rfl) (hR := le_rfl) (fun _ ↦ subset_rfl) hXX i h, fun h ↦ ?_⟩ (h𝒳.mem_localisedSeq_Ω_iff_of_notMem_chainStrip hX hL 𝔫 (D := outerSeq[h𝒳, hL, 𝔫.toBoundaryParams]) hcut hcut' hxX hxO hxs)
      obtain ⟨h₁, h₂⟩ : x ∈ outerSeq[h𝒳, hL, 𝔫.toBoundaryParams].Ω i ∧ x ∈ minimalΩ C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X) n i := mem_inter.1 h
      refine mem_inter.2 ⟨h₁, ?_⟩
      rcases le_or_gt i n with hin | hin
      · exact (minimalΩ_of_le hin).ge (C.mem_minimalDomain_of_le_two_mul_dinf hL 𝔫.M₁_le 𝔫.eMc_add_two_le ℓ.ord_le (hdeep hx) hin)
      · rw [minimalΩ_of_lt hin] at h₂
        exact absurd h₂ (notMem_empty x)
    refine hl (hX'.mem_layerBonds_stageSeq_of_mem_treatedBox hL 𝔫 ((DomainSeq.mem_layerBonds_congr fun i x _ hx ↦ ?_).1 hb) h)
    rcases hx with rfl | rfl
    · exact hiff i (.inl rfl) hb₁X (mem_inter.1 (mem_inter.1 h₁).2).1 hs₁.1
    · exact hiff i (.inr rfl) hb₂X (mem_inter.1 (mem_inter.1 h₂).2).1 hs₁.2
  -- outside the box both averages are near those of the straight extension
  have hΛ₁ := not_or.1 (mt Scales.mem_bondsMeeting.2 hbΛ)
  have hbD : b ∈ C.bondsWithin j hj ((C.pi n ℓ.ord_le).unionSites X₀ \ ℓ.treatedBox P X) := Scales.mem_bondsWithin.2 ⟨mem_sdiff.2 ⟨hb₁X₀, hΛ₁.1⟩, mem_sdiff.2 ⟨hb₂X₀, hΛ₁.2⟩⟩
  have hin {x : Site C.size} (hx : x ∈ (C.pi n ℓ.ord_le).unionSites X₀ \ ℓ.treatedBox P X) : x ∈ (C.pi n ℓ.ord_le).unionSites X₀ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport) ∧ x ∈ ℓ.chainOldΩ P 𝒳 n := by
    obtain ⟨hxX₀, hxΛ⟩ := mem_sdiff.1 hx
    have hxX := hXX hxX₀
    have h := h𝒳.unionSites_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨hxX, fun h ↦ hxΛ (h𝒳.chainNbhd_two_inter_unionSites_subset_treatedBox hX (mem_inter.2 ⟨h, hxX⟩))⟩)
    have hO : x ∈ ℓ.chainOuterRegion P 𝒳 := (mem_inter.1 (mem_inter.1 h).2).1
    exact ⟨mem_inter.2 ⟨hxX₀, mem_inter.2 ⟨hO, h𝒳.bodyDomain_sdiff_chainNbhd_subset hX (k := 0) (by norm_num) (mem_sdiff.2 ⟨(mem_inter.1 h).1, mem_compl.1 hO⟩)⟩⟩,
      h𝒳.treatedRegion_sdiff_subset_chainOldΩ (mem_sdiff.2 ⟨unionSites_subset_treatedRegion hX hxX, fun h ↦ hxΛ (h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨h, hxX⟩)⟩)⟩
  have hDn : (C.pi n ℓ.ord_le).unionSites X₀ \ ℓ.treatedBox P X ⊆ (Y₂ ∩ (ℓ.chainOuterRegion P 𝒳 ∩ ℓ.linkSupport)) ∩ ((h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω n \ (h𝒳.outerSeqOn 𝔫.toBoundaryParams hL Y₂).Ω (n + 1)) := fun x hx ↦ by
    obtain ⟨hxW, hold⟩ := hin hx
    refine mem_inter.2 ⟨hW₂ hxW, mem_sdiff.2 ⟨hmem n x (mem_sdiff.1 hx).1 (hW₂ hxW) (by rwa [chainCutΩ_of_gt hlt]), fun h ↦ ?_⟩⟩
    have h' := chainCutΩ_subset_chainOldΩ _ (hsub _ h)
    rw [chainOldΩ_of_gt n.lt_succ_self] at h'
    exact notMem_empty x h'
  have hDs : (C.pi n ℓ.ord_le).unionSites X₀ \ ℓ.treatedBox P X ⊆ ℓ.componentSupport X ∩ ((hX'.stageLocalSeq hL 𝔫 P.depth).Ω n \ (hX'.stageLocalSeq hL 𝔫 P.depth).Ω (n + 1)) := fun x hx ↦ by
    obtain ⟨hxW, hold⟩ := hin hx
    have hxX₀ := (mem_sdiff.1 hx).1
    refine mem_inter.2 ⟨hS₂ hxW, mem_sdiff.2 ⟨mem_inter.2 ⟨(h𝒳.mem_stageSeq_Ω_iff hX hL (hXX hxX₀)).2 hold, (minimalΩ_of_le le_rfl).ge (hmin n le_rfl hxX₀)⟩, fun h ↦ ?_⟩⟩
    have h' : x ∈ minimalΩ C.toScales 𝔫.cubeTest.eMc 𝔫.cubeTest.M₁ ((C.pi n ℓ.ord_le).unionSites X) n (n + 1) := (mem_inter.1 h).2
    rw [minimalΩ_of_lt n.lt_succ_self] at h'
    exact notMem_empty x h'
  have hun : (C.cells n ℓ.ord_le).IsUnion ((C.pi n ℓ.ord_le).unionSites X₀ \ ℓ.treatedBox P X) := ((CubeGrid.isUnion_unionSites X₀).sdiff hX'.isUnion_treatedBox).of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  obtain rfl := hS.r_eq
  have key₁ := H HU ha haK' K.B₃_nonneg hac hδ hW hU ℓ.ord_le hun hDs (A := Vn) hWn hj hjn b hbD
  have key₂ := H HC ha haK' K.B₃_nonneg hac hδ hV hF ℓ.ord_le hun hDn (A := Vn) hVn hj hjn b hbD
  rw [bondDeviation_comm] at key₂
  refine (bondDeviation_le_add _ (Data.averages 𝔫.cubeTest.hr (straightExt C.toScales n ℓ.ord_le Vn) j) _ b).trans ((add_le_add key₁ key₂).trans ?_)
  rw [← ENNReal.ofReal_add (add_nonneg hCα hδ) (add_nonneg hCα hδ)]
  exact ENNReal.ofReal_le_ofReal (by linarith only)

end CoreLean.WilsonLoop.Label.AreSmallOld

end
