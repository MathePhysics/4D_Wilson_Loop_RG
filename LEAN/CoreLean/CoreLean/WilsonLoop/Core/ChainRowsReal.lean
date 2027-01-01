module

public import CoreLean.WilsonLoop.Core.BoxPairObjectsReal
public import CoreLean.WilsonLoop.Core.FirstConfigFamily
public import CoreLean.WilsonLoop.Core.PrincipalConstraintClose

/-!
# The constraint field of the second field is real at real data

Core, `def:chain-fields`, `prop:chain-real`: the constraint field of `𝐇₂` at the bonds of the layers which begin in `Y` has values in `𝔤`, if the first configuration has values in `G` in the boxes, and the reference data of the boxes and the averages of the first configuration have values in `G` at the bonds of the layer `n` with an end in a box. The data of the boxes are `1` at the bonds of the layers below `n`, so the plaquettes of the data vanish where the constraint field reads them.

* `Label.AreSmallOld.exists_secondFieldRows_mem_lie`: **the constraint field has values in `𝔤`**.
* `Label.AreSmallOld.firstConfig_mem_carrier`: the configuration `c₃` has values in `G`, if the base, the field `𝔶₃`, and the transformation `k₃` are real.
* `Label.AreSmallOld.exists_secondFieldRows_mem_lie_of_isFirstOutput`: **the constraint field at a real pair and a real first configuration**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open AverageHolo AxialReference BlockHolonomies Lattices LatticePaths MultiscaleAverages RetainedGauge RetainedVariational SeqDom SequenceAverages SequenceIndex

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

omit [NeZero N] in
/-- The plaquettes of layer data vanish in the blocks which the constraint field at a bond reads, if the data are `1` at the other bonds which it reads. -/
private theorem plaqBoundHS_layerConfig_of_eq_one {S : SeqDom} (V : LBond S → GLN) {c' : LBond S} (hV : ∀ b, criticalRegularConstraintUses S c' b → b ≠ c' → V b = 1) {α : ℝ} (hα : 0 ≤ α) (j : ℕ) (hj : c'.scale = j + 1)
    (q : Tor (ellT S.L S.mT)) (hq : q = c'.val.2.1 ∨ q = S.bend c'.scale c'.val.2.1 c'.val.2.2) (hqΩ : q ∉ S.Ω (j + 1)) :
    PlaqBoundHS (layerConfig S V j) (RetainedCloseTransports.block (up (hS S) S.mT S.k j (crd S (j + 1) q)) (hS S)) α := by
  have hjk : j < S.k := by
    have h : c'.scale ≤ S.k := c'.2.1
    omega
  have hsize := RetainedInteriorAveragesStep.level_size S hjk
  obtain ⟨y, hy⟩ : ∃ y : Site (nn (hS S) S.mT S.k j), y = up (hS S) S.mT S.k j (crd S (j + 1) q) := ⟨_, rfl⟩
  rw [← hy]
  have hBm {w : Site (nn (hS S) S.mT S.k j)} (hw : w ∈ RetainedCloseTransports.block y (hS S)) : Bm y (hS S) w := by
    obtain ⟨v, hv, rfl⟩ := hw
    exact bm_ofs (by omega) hv
  have h1 (ρ : Fin 4) (z : Site (nn (hS S) S.mT S.k j)) (hz : z ∈ RetainedCloseTransports.block y (hS S)) (hz' : z + unit _ ρ ∈ RetainedCloseTransports.block y (hS S)) : layerConfig S V j ρ z = 1 := by
    unfold layerConfig
    dsimp only
    split
    · rename_i hRow
      refine hV ⟨(j, levelPoint S j z, ρ), hRow⟩ (Or.inr ⟨j, hj, rfl, q, hq, hqΩ, ?_⟩) fun h ↦ ?_
      · change Bm (up (hS S) S.mT S.k j (crd S (j + 1) q)) (hS S) (crd S j (levelPoint S j z)) ∧ Bm (up (hS S) S.mT S.k j (crd S (j + 1) q)) (hS S) (crd S j (levelPoint S j z) + unit _ ρ)
        rw [RetainedInteriorStraddling.levelCoordinates S hjk.le, ← hy]
        exact ⟨hBm hz, hBm hz'⟩
      · have h₁ : j = c'.scale := congrArg LBond.scale h
        omega
    · rfl
  rintro μ κ x ⟨hx₀, hx₁, hx₂, hx₃⟩
  have hx₃' : x + unit _ κ + unit _ μ ∈ RetainedCloseTransports.block y (hS S) := by
    rw [add_right_comm]
    exact hx₃
  have e₁ : plaq (layerConfig S V j) μ κ x = 1 :=
    (SmallPlaquettes.plaq_congr (layerConfig S V j) SmallPlaquettes.triv μ κ x (h1 μ x hx₀ hx₁) (h1 κ _ hx₁ hx₃) (h1 μ _ hx₂ hx₃') (h1 κ x hx₀ hx₂)).trans (SmallPlaquettes.plaq_triv μ κ x)
  rw [e₁, Units.val_one, sub_self, SupportCont.hs_zero]
  exact hα

namespace AreSmallOld

/-- **The constraint field `𝖻(𝖵^c[𝐔], 𝖵_{c₃})` of the second field has values in `𝔤` at real data** (Core, `def:chain-fields`, `prop:chain-real`): there is `c₀ > 0`, depending on `G`, `L`, and `K` only, with the following property. Let `c₃` and `W₀` be a configuration and reference data of the boxes with `IsFirstConfigNearBoxes`, for `p, t, ϑ ≤ c₀`; let `c₃` have values in `G` on the bonds of the boxes in `Y`, and `W₀` and the average `M^n(c₃)` on the bonds of the layer `n` with an end in such a box. Then the constraint field has values in `𝔤` on the bonds of the layers which begin in `Y`. -/
theorem exists_secondFieldRows_mem_lie (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ c₀ > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G}
      {eW : ℕ} {hw : eW ≤ 𝔟.eMc} {Y : Finset (C.pi n ℓ.ord_le).Idx} {W₀ : ComplexData N C.toScales} {U c₃ : Config N C.size} {p t ϑ : ℝ},
      (∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) → h𝒳.IsFirstConfigNearBoxes hL 𝔟 Y W₀ c₃ K p t ϑ → 0 ≤ p → p ≤ c₀ → 0 ≤ t → t ≤ c₀ → 0 ≤ ϑ → ϑ ≤ c₀ →
      (∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ bondsIn (ℓ.treatedBox P.toOperationParams X), c₃ b.1 b.2 ∈ G.carrier) →
      (∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds n ℓ.ord_le, b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) → W₀ n b.1 b.2 ∈ G.carrier ∧ C.complexAverages c₃ n b.1 b.2 ∈ G.carrier) →
      ∀ c : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom, (C.cells c.scale c.2.1).centre (outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∈ (C.pi n ℓ.ord_le).unionSites Y →
      h𝒳.secondFieldRows hL 𝔟 hw W₀ U c₃ c ∈ G.lie := by
  classical
  have hG := G.lieInput_of_compactSpace
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, one_pos, fun {C} hS ↦ absurd C.three_le_L ?_⟩
    omega
  obtain ⟨c₁, hc₁, K₁, hK₁, hav⟩ := Scales.exists_complexAverages_near_one G L
  obtain ⟨c₂, hc₂, hrow⟩ := exists_principalConstraintField_le_of_close G L
  obtain ⟨c₃', hc₃', hdef⟩ := exists_isAverageDefined_gauge_moveC (G := G) hL0
  have hK₀ : 0 < K := one_pos.trans_le hK
  have hK₁₀ : 0 < K₁ := one_pos.trans_le hK₁
  refine ⟨min (min c₁ c₃') (min (1 / 4) (min (min c₂ 1 / (4 * K₁)) (c₂ / (16 * K)))), by positivity, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔟 eW hw Y W₀ U c₃ p t ϑ hY H hp₀ hp ht₀ ht hϑ₀ hϑ hca hWa c hcY
  simp only [le_min_iff] at hp ht hϑ
  obtain ⟨⟨hp₁, -⟩, hp₂, hp₃, hp₄⟩ := hp
  obtain ⟨⟨ht₁, ht₁'⟩, ht₂, ht₃, ht₄⟩ := ht
  obtain ⟨-, hϑ₂, hϑ₃, hϑ₄⟩ := hϑ
  rw [le_div_iff₀ (by positivity)] at hp₃ ht₃ hϑ₄
  have hm₁ : min c₂ 1 ≤ c₂ := min_le_left c₂ 1
  have hm₂ : min c₂ 1 ≤ 1 := min_le_right c₂ 1
  have hpq : K₁ * (p + t) ≤ min c₂ 1 / 2 := by
    have h₁ : K₁ * (p + t) = (p * (4 * K₁) + t * (4 * K₁)) / 4 := by ring
    linarith only [h₁, hp₃, ht₃]
  unfold secondFieldRows DomainSeq.cutRows
  split_ifs with hc
  swap
  · exact G.zero_mem_lie
  obtain ⟨hΛ, hc𝒴⟩ := mem_inter.1 hc
  have hcl := outerWalkSeq[h𝒳, hL, 𝔟, hw].mem_layerBonds_lbondSite c
  have hin : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds (D := outerWalkSeq[h𝒳, hL, 𝔟, hw]) (chainOuterSeq_Ω_succ 𝔟.M₁_le 𝔟.eMc_add_two_le) hcl
  obtain ⟨X, hX, hXY, hcX, hcX'⟩ := h𝒳.exists_mem_bondsWithin hY hin hΛ hcY
  have e : outerWalkSeq[h𝒳, hL, 𝔟, hw].toLBond c.2.1 _ hcl = c := outerWalkSeq[h𝒳, hL, 𝔟, hw].layerBondEquiv.right_inv c
  have hΛu : (C.cells n ℓ.ord_le).IsUnion (ℓ.treatedBox P.toOperationParams X) := (h𝒳 X hX).isUnion_treatedBox.of_dvd (C.cells_side_dvd_pi ℓ.ord_le)
  have hmT : 2 ≤ C.mT := by
    have h₁ := 𝔟.eMc_add_two_le
    have h₂ := C.eM_le_mT
    omega
  obtain ⟨P', 𝔞, hP', h𝔞, hc₃⟩ := H.exists_gauge X hX hXY
  -- the averages of `c₃` in the box
  have hnear {i : ℕ} {hi : i ≤ C.k} (hin : i ≤ n) {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ C.bondsWithin i hi (ℓ.treatedBox P.toOperationParams X)) :
      C.complexAverages c₃ i b.1 b.2 ∈ G.carrier ∧ ‖(C.complexAverages c₃ i b.1 b.2 : Mat) - 1‖ ≤ K₁ * (p + t) := by
    obtain ⟨hmem, hle⟩ := hav hCL hmT hΛu hp₁ ht₀ ht₁ hP' h𝔞 hc₃ (hi := hi) hin hb
    refine ⟨GaugeGroup.mem_carrier_of_mem_sup_of_mem_unitaryGroup (le_sup_right (a := G.carrier) hmem) ?_, hle⟩
    have hcells : C.bondCells hi b ⊆ ℓ.treatedBox P.toOperationParams X :=
      C.bondCells_subset hi (hΛu.of_dvd (Scales.cells_side_dvd_cells hi ℓ.ord_le hin)) (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1 hb).2
    have hd : C.IsAverageDefined i hi c₃ b := by
      refine (Scales.isAverageDefined_congr (hc₃.mono hcells)).2 ?_
      have h₁ := hdef (S := C.toScales) (by have := C.toScales.L_eq_two_mul_blockRadius_add_one; omega) hmT (n := i) (hn := hi) (U := (1 : GField G C.size)) (X := ((C.spacing 0 : ℝ) : ℂ) • 𝔞) (b := b) (α := 0) (t := t) le_rfl hc₃'.le ht₁'
        (fun x ν κ _ ↦ by rw [plaqDev_one, NNReal.coe_zero, zero_mul]) (fun d hd ↦ (G.lieCSubmodule hG).smul_mem _ (h𝔞 d (bondsIn_mono hcells hd)).1)
        (Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν x hx hx' ↦ (mul_le_mul_of_nonneg_right (C.spacing_monotone hin) (norm_nonneg _)).trans (h𝔞 (ν, x) (mem_bondsIn.2 ⟨hcells hx, hcells hx'⟩)).2) P' (fun x hx ↦ (hP' x (hcells hx)).2.trans hp₂)
      rwa [GField.toConfig_one] at h₁
    rw [Scales.complexAverages_of_le _ hi]
    exact hd.mem_unitaryGroup fun d hd' ↦ G.unitary _ (hca X hX hXY d (bondsIn_mono hcells hd'))
  -- the data on the bonds which the factors read
  have hbelow (b : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom) (hb : criticalRegularConstraintUses outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom c b) (hbc : b ≠ c) :
      b.scale ≤ n ∧ (b.1.2.2, outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite b) ∈ ℓ.chainCutTrivialBonds P.toOperationParams 𝒳 b.scale b.2.1 ∧
        (b.1.2.2, outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite b) ∈ C.bondsWithin b.scale b.2.1 (ℓ.treatedBox P.toOperationParams X) := by
    obtain h | ⟨hs, q, hq, hqΩ, h₀, h₁⟩ := outerWalkSeq[h𝒳, hL, 𝔟, hw].criticalRegularConstraintUses_toLBond c.2.1 hcl (e.symm ▸ hb)
    · exact (hbc (h.trans e)).elim
    have hs' : b.scale < c.scale := (Nat.lt_succ_self _).trans_eq hs
    exact ⟨hs'.le.trans hin, mem_chainCutTrivialBonds_of_mem_sites hX hcl hcX hc𝒴 hq hqΩ hs' (outerWalkSeq[h𝒳, hL, 𝔟, hw].mem_layerBonds_lbondSite b) h₀ h₁⟩
  have htriv {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.chainCutTrivialBonds P.toOperationParams 𝒳 i hi) : ℓ.pairCutData P.toOperationParams 𝒳 W₀ U i b.1 b.2 = 1 := by
    have hb' : b ∉ ℓ.chainBoxBonds P.toOperationParams 𝒳 i hi := fun h ↦ by
      have h₁ := (mem_chainBoxBonds.1 h).1
      have h₂ := (mem_chainCutTrivialBonds.1 hb).1
      omega
    rw [pairCutData, ComplexData.piecewise_apply_of_notMem hi hb', ComplexData.piecewise_apply_of_mem hi hb]
    rfl
  have hone {V : GLN} (hV : ‖(V : Mat) - 1‖ ≤ K₁ * (p + t)) : ‖((1 * V⁻¹ : GLN) : Mat) - 1‖ ≤ c₂ := by
    rw [one_mul]
    exact (Units.norm_inv_sub_one_le_two_mul V hV (by linarith only [hpq, hm₂])).trans (by linarith only [hpq, hm₁])
  obtain ⟨V, hV⟩ : ∃ V : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom → GLN, V = (ℓ.pairCutData P.toOperationParams 𝒳 W₀ U).toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] := ⟨_, rfl⟩
  obtain ⟨V₀, hV₀⟩ : ∃ V₀ : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom → GLN, V₀ = ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (C.complexAverages c₃) := ⟨_, rfl⟩
  have hV1 (b : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom) (hb : criticalRegularConstraintUses outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom c b) (hbc : b ≠ c) : V b = 1 := by
    rw [hV]
    exact htriv (hbelow b hb hbc).2.1
  -- the values at the bond itself
  have hself : V c ∈ G.carrier ∧ V₀ c ∈ G.carrier ∧ ‖((V c * (V₀ c)⁻¹ : GLN) : Mat) - 1‖ ≤ c₂ := by
    rcases h𝒳.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq 𝔟 hL hcl hc𝒴 hΛ with hn | ⟨-, hct, hcw⟩
    · -- a bond of the layer `n`
      obtain ⟨u, hu, hdat⟩ := H.exists_datum X hX hXY
      have hd {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hin : i = n) (hb : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi) (hbX : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X)) :
          ℓ.pairCutData P.toOperationParams 𝒳 W₀ U i b.1 b.2 ∈ G.carrier ∧ C.complexAverages c₃ i b.1 b.2 ∈ G.carrier ∧
            ‖((ℓ.pairCutData P.toOperationParams 𝒳 W₀ U i b.1 b.2 * (C.complexAverages c₃ i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ ≤ c₂ := by
        subst hin
        obtain ⟨h₁, -, h₃⟩ := hdat b hb hbX
        obtain ⟨h₄, h₅⟩ := hWa X hX hXY b hb hbX
        have hpc : ℓ.pairCutData P.toOperationParams 𝒳 W₀ U i b.1 b.2 = W₀ i b.1 b.2 := by
          rw [pairCutData, ComplexData.piecewise_apply_of_mem hi]
          exact mem_chainBoxBonds.2 ⟨rfl, Scales.bondsMeeting_mono (fun x hx ↦ mem_treatedBoxRegion.2 ⟨X, hX, hx⟩) hbX⟩
        have hKϑ : 0 ≤ K * ϑ := by positivity
        refine ⟨hpc ▸ h₄, h₅, ?_⟩
        rw [hpc, h₁]
        exact (Units.norm_mul_mul_inv_mul_inv_sub_one_le hK h₃ (hu b.2).2 (hu (b.2 + unit _ b.1)).2 hϑ₂).trans (by linarith only [hϑ₄, hKϑ])
      rw [hV, hV₀]
      exact hd hn hcl hcX
    · -- a bond of a layer below `n`
      have hbox {x : Site C.size} (hx : x ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳) (hx' : x ∈ (C.pi n ℓ.ord_le).unionSites X) : x ∈ ℓ.treatedBox P.toOperationParams X :=
        h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨hx, hx'⟩
      have hcw' := Scales.mem_bondsWithin.1 hcw
      have hcX'' := Scales.mem_bondsWithin.1 hcX'
      obtain ⟨h₁, h₂⟩ := hnear hin (Scales.mem_bondsWithin.2 ⟨hbox hcw'.1 hcX''.1, hbox hcw'.2 hcX''.2⟩)
      have h1 : V c = 1 := by rw [hV]; exact htriv hct
      rw [h1, hV₀]
      exact ⟨G.carrier.one_mem, h₁, hone h₂⟩
  rw [← hV, ← hV₀]
  refine (hrow outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hCL V V₀ c (α := c₂) le_rfl (fun b hb ↦ ?_) (fun j hj q hq hqΩ μ κ x hx ↦ ?_)).1
  · by_cases hbc : b = c
    · rw [hbc]
      exact hself
    · obtain ⟨h₁, h₂, h₃⟩ := hbelow b hb hbc
      rw [hV1 b hb hbc, hV₀]
      exact ⟨G.carrier.one_mem, (hnear h₁ h₃).1, hone (hnear h₁ h₃).2⟩
  · exact plaqBoundHS_layerConfig_of_eq_one V hV1 hc₂.le j hj q hq hqΩ μ κ x hx

/-- **The first configuration at real data has values in `G`** (Core, `prop:first-configuration`, `prop:chain-real`), if the configuration of the base and the transformation `k₃` have values in `G`, and the field `𝔶₃` in `𝔤`. Off the domain of the link it is the field of the centre. -/
theorem firstConfig_mem_carrier {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} [CompactSpace G.carrier] {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {ν : FlowNumbers} {Y : Finset (C.pi n ℓ.ord_le).Idx} {Z : ℓ.ChainCentre G}
    (hcol : (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)))
    {Cfl Cl e : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ : Form1 N C.size} {A : ℓ.ChainArguments N} {k₃ : Site C.size → GLN} (hF : h𝒳.IsFirstConfig hL 𝔫 ν Y Z ℓ.linkSupport Cfl Cl e B 𝔄 A y₃ k₃)
    (hW : ∀ b ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X, B.config b.1 b.2 ∈ G.carrier) (hy : ∀ b ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).X, y₃ b.1 b.2 ∈ G.lie)
    (hk : ∀ x, k₃ x ∈ G.carrier) (μ : Fin 4) (x : Site C.size) : h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites Y) Z A μ x ∈ G.carrier := by
  by_cases hb : (μ, x) ∈ bondsIn (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y
  · have hbX := bondsIn_mono (h𝒳.firstSetting 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).Y_subset_X hb
    have h₁ : h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites Y) Z A μ x = (expMul (C.spacing 0 : ℂ) y₃ B.config).gauge k₃ μ x := hF.eq_gauge (μ, x) hb
    have he : expU ((Complex.I * (C.spacing 0 : ℂ)) • y₃ μ x) ∈ G.carrier := (hy (μ, x) hbX).2 (C.spacing 0)
    rw [h₁]
    exact G.carrier.mul_mem (G.carrier.mul_mem (hk x) (G.carrier.mul_mem he (hW (μ, x) hbX))) (G.carrier.inv_mem (hk _))
  · have h₁ : h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites Y) Z A μ x = (h𝒳.firstLink 𝔫.toBoundaryParams hL Z).field.toConfig μ x :=
      hF.isDefined.isSupportBackgroundBase.complexAxialMinimiser_apply_of_notMem_bondsIn hcol hF.isDefined.layerRows_mem hb
    rw [h₁]
    exact GField.isGField_toConfig _ μ x

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The constraint field of the second field at a real pair has values in `𝔤`** (Core, `def:chain-fields`, `prop:chain-real`): there is `a > 0`, depending on `G`, `r`, and `L` only, and for `K₁ ≥ 1` there is `c > 0` with the following property. Let the hypotheses on the centres be those of `exists_isFirstConfigNearBoxes`, and let the first link have its conclusions at a pair, with numbers `t`, `ϑ`, `τ₀`, `t_Λ` at most `ς`, where `Mς ≤ c`. If the configuration of the pair and `c₃` have values in `G`, then the constraint field of `𝐇₂` has values in `𝔤`, on the bonds of the layers which begin in `Y`. -/
theorem exists_secondFieldRows_mem_lie_of_isFirstOutput {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ a > (0 : ℝ), ∀ {K₁ : ℝ}, 1 ≤ K₁ → ∃ c > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → 2 ≤ C.mT → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
      {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ν : FlowNumbers} {Y Y₂ : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {Zr : MinimiserCentre G C.toScales} {Z : ℓ.ChainCentre G},
      𝔫.cubeTest.r = r → (∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) → (h𝒳.newSeqOn 𝔫.toBoundaryParams hL ((C.pi n ℓ.ord_le).unionSites Y)).HasCollar ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)) →
      0 ≤ ν.a₀v → 0 ≤ Z.bound → Z.HasSmallPolydisc ν.a₀v a →
      ∀ {Cfl Cl e ϑ t τ₀ β tΛ ς : ℝ} {B : FlowBase N C.toScales} {𝔄 y₃ : Form1 N C.size} {A : ℓ.ChainArguments N} {k₃ : Site C.size → GLN} {h₀ : Finset (C.pi n ℓ.ord_le).Idx → GaugeTransform G.carrier (C.cellNum n)},
      h𝒳.IsFirstCentre hL 𝔫 R s ν Y z Zr Z t → h𝒳.IsFirstOutput hL 𝔫 R s ν Y Y₂ z Zr Z ℓ.linkSupport Cfl Cl e K₁ ϑ τ₀ ς B 𝔄 A h₀ y₃ k₃ →
      (∀ X ∈ 𝒳, X ⊆ Y → (z X).outer = fieldAverage C.toScales 𝔫.cubeTest.hr n ℓ.ord_le Z.base) → (∀ X ∈ 𝒳, X ⊆ Y → ∃ v A₀, IsBoxFrame C.toScales G n β tΛ (ℓ.treatedBox P.toOperationParams X) Z.base.toConfig v A₀) →
      (∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ ℓ.treatedBoxBonds P X, A.cutReference n b.1 b.2 = ℓ.boxPairReferenceAt P X 𝔫 (R X) s (z X) (C.complexAverages A.config n) n b.1 b.2) →
      0 ≤ ϑ → 0 ≤ τ₀ → 0 ≤ tΛ → t ≤ ς → ϑ ≤ ς → τ₀ ≤ ς → tΛ ≤ ς → C.M * ς ≤ c →
      (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)), A.config b.1 b.2 ∈ G.carrier) →
      (∀ μ x, h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites Y) Z A μ x ∈ G.carrier) →
      ∀ {eW : ℕ} {hw : eW ≤ 𝔫.toBoundaryParams.eMc} (c' : LBond outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].toSeqDom), (C.cells c'.scale c'.2.1).centre (outerWalkSeq[h𝒳, hL, 𝔫.toBoundaryParams, hw].lbondSite c') ∈ (C.pi n ℓ.ord_le).unionSites Y →
      h𝒳.secondFieldRows hL 𝔫.toBoundaryParams hw A.cutReference A.config (h𝒳.firstConfig 𝔫.toBoundaryParams hL ℓ.linkSupport ((C.pi n ℓ.ord_le).unionSites Y) Z A) c' ∈ G.lie := by
  obtain ⟨a₁, ha₁, H₁⟩ := exists_isFirstConfigNearBoxes (G := G) hr hG L
  obtain ⟨a₂, ha₂, hav⟩ := exists_complexAverage_firstConfig_eq (G := G) hr hG L
  obtain ⟨c₀, hc₀, H₂⟩ := exists_secondFieldRows_mem_lie G L (K := (9 / 4 : ℝ) ^ 2) (by norm_num)
  refine ⟨min a₁ a₂, lt_min ha₁ ha₂, fun {K₁} hK₁ ↦ ?_⟩
  obtain ⟨c₁, hc₁, K, hK, H₁⟩ := H₁ hK₁
  have hK₀ : 0 < K := one_pos.trans_le hK
  refine ⟨min c₁ (c₀ / K), lt_min hc₁ (div_pos hc₀ hK₀), ?_⟩
  intro C hCL hmT n ℓ P 𝒳 h𝒳 hL 𝔫 R s ν Y Y₂ z Zr Z hr𝔫 hY hcol ha₀ hBd hsm Cfl Cl e ϑ t τ₀ β tΛ ς B 𝔄 y₃ A k₃ h₀ hZ hF hout hbf hcut hϑ hτ₀ htΛ htς hϑς hτς htΛς hς hUa hca eW hw c' hc'
  have hς₁ : C.M * ς ≤ c₁ := hς.trans (min_le_left _ _)
  have hς₂ : K * (C.M * ς) ≤ c₀ := by
    have h := hς.trans (min_le_right _ _)
    rw [le_div_iff₀ hK₀] at h
    linarith only [h]
  have hς₀ : 0 ≤ K * (C.M * ς) := mul_nonneg hK₀.le (mul_nonneg (Nat.cast_nonneg _) (hϑ.trans hϑς))
  have hsm₁ : Z.HasSmallPolydisc ν.a₀v a₁ := hsm.mono (min_le_left _ _)
  have hsm₂ : Z.HasSmallPolydisc ν.a₀v a₂ := hsm.mono (min_le_right _ _)
  have hnear := H₁ hCL hmT hr𝔫 rfl hcol ha₀ hBd hsm₁ hZ hF hout hbf hcut hϑ hτ₀ htΛ htς hϑς hτς htΛς hς₁
  refine H₂ hCL hY hnear hς₀ hς₂ hς₀ hς₂ hς₀ hς₂ (fun X _ _ b _ ↦ hca b.1 b.2) (fun X hX hXY b hbn hb ↦ ?_) c' hc'
  have hW (b : Fin 4 × Site (C.cellNum n)) (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) : C.complexAverages A.config n b.1 b.2 ∈ G.carrier :=
    hF.areBoxFieldsDefined.complexAverages_mem hUa hX hXY hb
  have hbX : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) := (h𝒳 X hX).treatedBoxBonds_subset_bondsWithin hb
  have hdef := (hF.boxPair X hX hXY).isBoxPairDefined
  constructor
  · -- the reference data
    rw [hcut X hX hXY b hb]
    exact hdef.boxPairReference_self_mem hW hbX
  · -- the average of `c₃` is the field of the box
    have hbL := mem_layerBonds_newSeqOn_of_mem_bondsMeeting_treatedBox (h𝒳 := h𝒳) (𝔟 := 𝔫.toBoundaryParams) (hL := hL) hX hXY hb
    have hs := Scales.mem_bondsWithin.1 (h𝒳.treatedBoxBonds_subset_bondsWithin_shrink hX hXY hb)
    have hx := Scales.mem_bondsWithin.1 hbX
    have hz : (C.pi n ℓ.ord_le).unionSites X ⊆ ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳 := fun _ h ↦ mem_union_right _ (mem_treatedRegion.2 ⟨X, hX, h⟩)
    have hV := hav hCL hmT (CubeGrid.enlargeSites_unionSites_subset_iff.2 Subset.rfl) rfl hcol ha₀ hBd hsm₂ hF.isFirstConfig n ℓ.ord_le b hbL (Scales.mem_bondsWithin.2 ⟨mem_inter.2 ⟨hs.1, hz hx.1⟩, mem_inter.2 ⟨hs.2, hz hx.2⟩⟩)
    rw [pairBoxData_of_mem_treatedBoxBonds hX hb, hF.boxField_eq X hX hXY b hb, ← Scales.complexAverages_of_le _ ℓ.ord_le] at hV
    rw [hV]
    exact hdef.toIsBoxFieldDefined.boxPairBackground_mem hW hbX

end AreSmallOld

end CoreLean.WilsonLoop.Label

end
