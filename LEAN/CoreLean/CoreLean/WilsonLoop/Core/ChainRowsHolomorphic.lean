module

public import CoreLean.WilsonLoop.Core.AverageDefinedGauge
public import CoreLean.WilsonLoop.Core.ChainFirstBoxes
public import CoreLean.WilsonLoop.Core.PrincipalConstraintAnalytic
public import CoreLean.WilsonLoop.Core.SecondConstraintBound

/-!
# The constraint fields of the first two fields of a chain are holomorphic

Core, `def:chain-fields`, with the proof of `lem:boundary-field-second`: along a holomorphic family of pairs the constraint fields of `𝐇₃` and `𝐇₂` are holomorphic in the domain of the link.

* `Label.AreBoxFieldsDefined.analyticAt_firstFieldRows`: **the first constraint field**. Both factors are `1`, and on a bond with an end in a box it is the logarithm of a quotient near `1`.
* `Label.AreSmallOld.exists_analyticAt_secondFieldRows`: **the second constraint field**, for a first configuration near the trivial one in the boxes. The factors read the trivial data and averages near `1`.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.Label

open AverageHolo RetainedGauge RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {G : GaugeGroup N} [CompactSpace G.carrier]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The constraint field `𝖻(𝖥^Λ[𝐔], 𝖵_𝐔)` of the first field is holomorphic** (Core, `def:chain-fields`) along a holomorphic family of configurations `𝐔` whose fields of the boxes are defined, on the bonds of the layers which begin in the domain `Y` of the link. -/
theorem AreBoxFieldsDefined.analyticAt_firstFieldRows {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {e₀ : 𝓔} {U : 𝓔 → Config N C.size} {𝔫 : StageNumbers C G} {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
    {Y : Finset (C.pi n ℓ.ord_le).Idx} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} (H : ℓ.AreBoxFieldsDefined P 𝒳 𝔫 R s Y z (U e₀))
    (hU : ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.linkSupport ∪ ℓ.treatedRegion 𝒳)), AnalyticAt ℂ (fun e ↦ (U e b.1 b.2 : Mat)) e₀)
    (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳) (hY : ∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) (hL : 28 ≤ C.L) {eW : ℕ} {hw : eW ≤ C.eM} (c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom)
    (hcY : (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈ (C.pi n ℓ.ord_le).unionSites Y) :
    AnalyticAt ℂ (fun e ↦ h𝒳.firstFieldRows hL 𝔫 R s z hw (U e) c) e₀ := by
  by_cases h : (c.1.2.2, newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈ C.bondsMeeting c.scale c.2.1 (ℓ.treatedBoxRegion P.toOperationParams 𝒳)
  swap
  · simp only [AreSmallOld.firstFieldRows_eq_zero h]
    exact analyticAt_const
  have hin : c.scale ≤ n := DomainSeq.le_of_mem_layerBonds (D := newWalkSeq[h𝒳, hL, hw]) (AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL)) (newWalkSeq[h𝒳, hL, hw].mem_layerBonds_lbondSite c)
  obtain ⟨X, hX, hXY, hbX, -⟩ := h𝒳.exists_mem_bondsWithin hY hin h hcY
  simp only [AreSmallOld.firstFieldRows_apply]
  -- the quotient, for a bond of any scale
  have key {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hbX : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X)) :
      AnalyticAt ℂ (fun e ↦ ((ℓ.matchedBoxData P 𝒳 𝔫 R s z (U e) i b.1 b.2 * (C.complexAverages (U e) i b.1 b.2)⁻¹ : GLN) : Mat)) e₀ ∧
        ‖((ℓ.matchedBoxData P 𝒳 𝔫 R s z (U e₀) i b.1 b.2 * (C.complexAverages (U e₀) i b.1 b.2)⁻¹ : GLN) : Mat) - 1‖ < 1 := by
    by_cases hi' : i = n
    · subst hi'
      refine ⟨?_, H.norm_sub_one_lt X hX hXY b hbX⟩
      simp only [Units.val_mul]
      exact (H.analyticAt_matchedBoxData hU h𝒳 hX hXY hbX).fun_mul (RelativeAverage.inv_analyticAt (H.analyticAt_complexAverages hU hX hXY ((h𝒳 X hX).treatedBoxBonds_subset_bondsWithin hbX)))
    · simp only [matchedBoxData_apply_of_ne hi' b hi, mul_inv_cancel, Units.val_one, sub_self, norm_zero]
      exact ⟨analyticAt_const, one_pos⟩
  obtain ⟨h₁, h₂⟩ := key hbX
  refine AnalyticAt.fun_const_smul ?_
  refine ((analyticOnNhd_LogM _ h₂).comp_of_eq h₁ rfl).congr ?_
  filter_upwards [(h₁.continuousAt.sub continuousAt_const).norm.eventually_lt_const h₂] with e he
  exact (Logarithm.principalLog_eq_LogM he).symm

namespace AreSmallOld

/-- **The constraint field `𝖻(𝖵^c[𝐔], 𝖵_{c₃})` of the second field is holomorphic** (Core, `def:chain-fields`, the proof of `lem:boundary-field-second`): there is `c > 0`, depending on `G`, `L`, and `K` only, with the following property. Let `c₃` and `W₀` be families of configurations and of reference data of the boxes, with `IsFirstConfigNearBoxes` at a point, for `p, t, ϑ ≤ c`; let `c₃` be holomorphic there on the bonds of the boxes in `Y`, and `W₀` and the average `M^n(c₃)` on the bonds of the layer `n` with an end in such a box. Then the constraint field is holomorphic at the point, on the bonds of the layers which begin in `Y`. The family `𝐔` enters only where the definition puts the field equal to zero, and nothing is asked of it. -/
theorem exists_analyticAt_secondFieldRows (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ c₀ > (0 : ℝ), ∀ {C : CubeSystem}, C.L = L → ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳} {hL : 28 ≤ C.L} {𝔟 : BoundaryParams C G}
      {eW : ℕ} {hw : eW ≤ 𝔟.eMc} {Y : Finset (C.pi n ℓ.ord_le).Idx} {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℂ 𝓔] {e₀ : 𝓔} {W₀ : 𝓔 → ComplexData N C.toScales} {U c₃ : 𝓔 → Config N C.size} {p t ϑ : ℝ},
      (∀ X ∈ 𝒳, (X ∩ Y).Nonempty → X ⊆ Y) → h𝒳.IsFirstConfigNearBoxes hL 𝔟 Y (W₀ e₀) (c₃ e₀) K p t ϑ → 0 ≤ p → p ≤ c₀ → 0 ≤ t → t ≤ c₀ → 0 ≤ ϑ → ϑ ≤ c₀ →
      (∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ bondsIn (ℓ.treatedBox P.toOperationParams X), AnalyticAt ℂ (fun e ↦ (c₃ e b.1 b.2 : Mat)) e₀) →
      (∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds n ℓ.ord_le, b ∈ C.bondsMeeting n ℓ.ord_le (ℓ.treatedBox P.toOperationParams X) →
        AnalyticAt ℂ (fun e ↦ (W₀ e n b.1 b.2 : Mat)) e₀ ∧ AnalyticAt ℂ (fun e ↦ (C.complexAverages (c₃ e) n b.1 b.2 : Mat)) e₀) →
      ∀ c : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom, (C.cells c.scale c.2.1).centre (outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite c) ∈ (C.pi n ℓ.ord_le).unionSites Y →
      AnalyticAt ℂ (fun e ↦ h𝒳.secondFieldRows hL 𝔟 hw (W₀ e) (U e) (c₃ e) c) e₀ := by
  classical
  have hG := G.lieInput_of_compactSpace
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, one_pos, fun {C} hS ↦ absurd C.three_le_L ?_⟩
    omega
  obtain ⟨c₁, hc₁, K₁, hK₁, hav⟩ := Scales.exists_complexAverages_near_one G L
  obtain ⟨c₂, hc₂, hrow⟩ := exists_analyticAt_principalConstraintField (N := N) L (K := 9 * K) (by linarith only [hK])
  obtain ⟨c₃', hc₃', hdef⟩ := exists_isAverageDefined_gauge_moveC (G := G) hL0
  have hK₀ : 0 < K := one_pos.trans_le hK
  have hK₁₀ : 0 < K₁ := one_pos.trans_le hK₁
  refine ⟨min (min c₁ c₃') (min (1 / 4) (min (min c₂ 1 / (4 * K₁)) (c₂ / (16 * K)))), by positivity, ?_⟩
  intro C hCL n ℓ P 𝒳 h𝒳 hL 𝔟 eW hw Y 𝓔 _ _ e₀ W₀ U c₃ p t ϑ hY H hp₀ hp ht₀ ht hϑ₀ hϑ hca hWa c hcY
  simp only [le_min_iff] at hp ht hϑ
  obtain ⟨⟨hp₁, -⟩, hp₂, hp₃, hp₄⟩ := hp
  obtain ⟨⟨ht₁, ht₁'⟩, ht₂, ht₃, ht₄⟩ := ht
  obtain ⟨-, hϑ₂, hϑ₃, hϑ₄⟩ := hϑ
  rw [le_div_iff₀ (by positivity)] at hp₃ ht₃ hϑ₄
  have hm₁ : min c₂ 1 ≤ c₂ := min_le_left c₂ 1
  have hm₂ : min c₂ 1 ≤ 1 := min_le_right c₂ 1
  have hδ₀ : 0 ≤ K₁ * (p + t) := by positivity
  have hδ : K₁ * (p + t) ≤ c₂ := by
    have h₁ : K₁ * (p + t) = (p * (4 * K₁) + t * (4 * K₁)) / 4 := by ring
    linarith only [h₁, hp₃, ht₃, hc₂, hm₁]
  unfold secondFieldRows DomainSeq.cutRows
  split_ifs with hc
  swap
  · exact analyticAt_const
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
      AnalyticAt ℂ (fun e ↦ (C.complexAverages (c₃ e) i b.1 b.2 : Mat)) e₀ ∧ ‖(C.complexAverages (c₃ e₀) i b.1 b.2 : Mat) - 1‖ ≤ K₁ * (p + t) := by
    refine ⟨?_, (hav hCL hmT hΛu hp₁ ht₀ ht₁ hP' h𝔞 hc₃ (hi := hi) hin hb).2⟩
    have hcells : C.bondCells hi b ⊆ ℓ.treatedBox P.toOperationParams X :=
      C.bondCells_subset hi (hΛu.of_dvd (Scales.cells_side_dvd_cells hi ℓ.ord_le hin)) (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1 hb).2
    have hd : C.IsAverageDefined i hi (c₃ e₀) b := by
      refine (Scales.isAverageDefined_congr (hc₃.mono hcells)).2 ?_
      have h₁ := hdef (S := C.toScales) (by have := C.toScales.L_eq_two_mul_blockRadius_add_one; omega) hmT (n := i) (hn := hi) (U := (1 : GField G C.size)) (X := ((C.spacing 0 : ℝ) : ℂ) • 𝔞) (b := b) (α := 0) (t := t) le_rfl hc₃'.le ht₁'
        (fun x ν κ _ ↦ by rw [plaqDev_one, NNReal.coe_zero, zero_mul]) (fun d hd ↦ (G.lieCSubmodule hG).smul_mem _ (h𝔞 d (bondsIn_mono hcells hd)).1)
        (Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν x hx hx' ↦ (mul_le_mul_of_nonneg_right (C.spacing_monotone hin) (norm_nonneg _)).trans (h𝔞 (ν, x) (mem_bondsIn.2 ⟨hcells hx, hcells hx'⟩)).2) P' (fun x hx ↦ (hP' x (hcells hx)).2.trans hp₂)
      rwa [GField.toConfig_one] at h₁
    simp only [Scales.complexAverages_of_le _ hi]
    exact hd.analyticAt fun d hd' ↦ hca X hX hXY d (bondsIn_mono hcells hd')
  -- the data on the bonds which the factors read
  have hbelow (b : LBond outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom) (hb : criticalRegularConstraintUses outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom c b) (hbc : b ≠ c) :
      b.scale ≤ n ∧ (b.1.2.2, outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite b) ∈ ℓ.chainCutTrivialBonds P.toOperationParams 𝒳 b.scale b.2.1 ∧
        (b.1.2.2, outerWalkSeq[h𝒳, hL, 𝔟, hw].lbondSite b) ∈ C.bondsWithin b.scale b.2.1 (ℓ.treatedBox P.toOperationParams X) := by
    obtain h | ⟨hs, q, hq, hqΩ, h₀, h₁⟩ := outerWalkSeq[h𝒳, hL, 𝔟, hw].criticalRegularConstraintUses_toLBond c.2.1 hcl (e.symm ▸ hb)
    · exact (hbc (h.trans e)).elim
    have hs' : b.scale < c.scale := (Nat.lt_succ_self _).trans_eq hs
    exact ⟨hs'.le.trans hin, mem_chainCutTrivialBonds_of_mem_sites hX hcl hcX hc𝒴 hq hqΩ hs' (outerWalkSeq[h𝒳, hL, 𝔟, hw].mem_layerBonds_lbondSite b) h₀ h₁⟩
  have htriv {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ ℓ.chainCutTrivialBonds P.toOperationParams 𝒳 i hi) (e' : 𝓔) : ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e') (U e') i b.1 b.2 = 1 := by
    have hb' : b ∉ ℓ.chainBoxBonds P.toOperationParams 𝒳 i hi := fun h ↦ by
      have h₁ := (mem_chainBoxBonds.1 h).1
      have h₂ := (mem_chainCutTrivialBonds.1 hb).1
      omega
    rw [pairCutData, ComplexData.piecewise_apply_of_notMem hi hb', ComplexData.piecewise_apply_of_mem hi hb]
    rfl
  -- the values at the bond itself
  have hself : (AnalyticAt ℂ (fun e' ↦ (ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e') (U e')) c : Mat)) e₀ ∧
        AnalyticAt ℂ (fun e' ↦ (ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (C.complexAverages (c₃ e')) c : Mat)) e₀) ∧
      ‖(ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e₀) (U e₀)) c : Mat)‖ *
        ‖((ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e₀) (U e₀)) c)⁻¹ : GLN).val‖ ≤ 9 * K ∧
      ‖((ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e₀) (U e₀)) c *
        (ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (C.complexAverages (c₃ e₀)) c)⁻¹ : GLN) : Mat) - 1‖ ≤ c₂ := by
    rcases h𝒳.eq_or_mem_chainCutTrivialBonds_of_chainOuterSeq 𝔟 hL hcl hc𝒴 hΛ with hn | ⟨-, hct, hcw⟩
    · -- a bond of the layer `n`
      obtain ⟨u, hu, hdat⟩ := H.exists_datum X hX hXY
      have hd {i : ℕ} {hi : i ≤ C.k} {b : Fin 4 × Site (C.cellNum i)} (hin : i = n) (hb : b ∈ outerSeq[h𝒳, hL, 𝔟].layerBonds i hi) (hbX : b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X)) :
          (AnalyticAt ℂ (fun e' ↦ (ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e') (U e') i b.1 b.2 : Mat)) e₀ ∧ AnalyticAt ℂ (fun e' ↦ (C.complexAverages (c₃ e') i b.1 b.2 : Mat)) e₀) ∧
          ∃ v w : GLN, ‖(v : Mat) - 1‖ ≤ ϑ ∧ ‖(w : Mat) - 1‖ ≤ ϑ ∧ ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e₀) (U e₀) i b.1 b.2 = v * C.complexAverages (c₃ e₀) i b.1 b.2 * w⁻¹ ∧
            ‖(C.complexAverages (c₃ e₀) i b.1 b.2 : Mat)‖ * ‖((C.complexAverages (c₃ e₀) i b.1 b.2)⁻¹ : GLN).val‖ ≤ K := by
        subst hin
        obtain ⟨h₁, -, h₃⟩ := hdat b hb hbX
        have hpc (e' : 𝓔) : ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e') (U e') i b.1 b.2 = W₀ e' i b.1 b.2 := by
          rw [pairCutData, ComplexData.piecewise_apply_of_mem hi]
          exact mem_chainBoxBonds.2 ⟨rfl, Scales.bondsMeeting_mono (fun x hx ↦ mem_treatedBoxRegion.2 ⟨X, hX, hx⟩) hbX⟩
        simp only [hpc]
        exact ⟨hWa X hX hXY b hb hbX, _, _, (hu b.2).2, (hu (b.2 + unit _ b.1)).2, h₁, h₃⟩
      obtain ⟨ha, v, w, hv', hw', hV, hMK⟩ := hd hn hcl hcX
      refine ⟨ha, ?_⟩
      rw [show ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e₀) (U e₀)) c = _ from hV]
      have hKϑ : 0 ≤ K * ϑ := by positivity
      exact ⟨(Units.norm_mul_mul_inv_mul_norm_inv_le norm_one.le hMK (hv'.trans hϑ₂) (hw'.trans hϑ₂)).trans (by linarith only [hK₀]),
        (Units.norm_mul_mul_inv_mul_inv_sub_one_le hK hMK hv' hw' hϑ₂).trans (by linarith only [hϑ₄, hKϑ])⟩
    · -- a bond of a layer below `n`
      have hbox {x : Site C.size} (hx : x ∈ ℓ.treatedBoxRegion P.toOperationParams 𝒳) (hx' : x ∈ (C.pi n ℓ.ord_le).unionSites X) : x ∈ ℓ.treatedBox P.toOperationParams X :=
        h𝒳.treatedBoxRegion_inter_unionSites hX ▸ mem_inter.2 ⟨hx, hx'⟩
      have hcw' := Scales.mem_bondsWithin.1 hcw
      have hcX'' := Scales.mem_bondsWithin.1 hcX'
      obtain ⟨h₁, h₂⟩ := hnear hin (Scales.mem_bondsWithin.2 ⟨hbox hcw'.1 hcX''.1, hbox hcw'.2 hcX''.2⟩)
      have hpq : K₁ * (p + t) ≤ min c₂ 1 / 2 := by
        have h₁ : K₁ * (p + t) = (p * (4 * K₁) + t * (4 * K₁)) / 4 := by ring
        linarith only [h₁, hp₃, ht₃]
      have h1 (e' : 𝓔) : ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e') (U e')) c = 1 := htriv hct e'
      simp only [h1]
      refine ⟨⟨analyticAt_const, h₁⟩, ?_, ?_⟩
      · simp only [inv_one, Units.val_one, norm_one]
        linarith only [hK]
      · rw [one_mul]
        exact (Units.norm_inv_sub_one_le_two_mul _ h₂ (by linarith only [hpq, hm₂])).trans (by linarith only [hpq, hm₁])
  refine hrow outerWalkSeq[h𝒳, hL, 𝔟, hw].toSeqDom hCL (fun e' ↦ (ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e') (U e')).toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw])
    (fun e' ↦ ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (C.complexAverages (c₃ e'))) e₀ c (δ := K₁ * (p + t)) hδ₀ hδ (fun b hb ↦ ?_) (fun b hb hbc ↦ ?_) hself.2.1 hself.2.2
  · by_cases hbc : b = c
    · rw [hbc]
      exact hself.1
    · obtain ⟨h₁, h₂, h₃⟩ := hbelow b hb hbc
      refine ⟨?_, (hnear h₁ h₃).1⟩
      have h1 (e' : 𝓔) : ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e') (U e')) b = 1 := htriv h₂ e'
      simp only [h1]
      exact analyticAt_const
  · obtain ⟨h₁, h₂, h₃⟩ := hbelow b hb hbc
    refine ⟨?_, (hnear h₁ h₃).2⟩
    rw [show ComplexData.toLayer outerWalkSeq[h𝒳, hL, 𝔟, hw] (ℓ.pairCutData P.toOperationParams 𝒳 (W₀ e₀) (U e₀)) b = 1 from htriv h₂ e₀, Units.val_one, sub_self, norm_zero]
    exact hδ₀

end AreSmallOld

end CoreLean.WilsonLoop.Label

end
