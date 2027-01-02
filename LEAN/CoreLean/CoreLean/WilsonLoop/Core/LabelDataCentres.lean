module

public import CoreLean.WilsonLoop.Core.BoxFormLower
public import CoreLean.WilsonLoop.Core.CentredMinimiserCentres
public import CoreLean.WilsonLoop.Core.LabelDataComplexStep
public import CoreLean.WilsonLoop.Core.LabelDataNearRealPair
public import CoreLean.WilsonLoop.Core.MinimiserSupportRows

/-!
# The data of a label at a complex pair do not depend on the centre

Core, `def:label-data`, `lem:label-data-complex`, with the remark after `def:chain-pair`: the recursion for the data of a label in a component is formed about a real centre. Two regular centres near the same complex data give the same data and the same configurations at every stage.

* `HasSupportMovedMinimiser.exists_pairLabelData_eq_of_centres`: the data and the configurations of the stages about two centres.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label Label.IsSmallOld

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The data of a label at a complex pair do not depend on the centre** (Core, `def:label-data`, the remark after `def:chain-pair`): there are `c > 0` and `ϱ`, depending on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.
Let `Z` and `Z'` be real centres of the recursion whose data are regular with the constant `a ≤ c` at every stage.
Let the data of every stage of the recursion about `Z`, at the complex data `W` and the coordinates `A`, be a move of those of `Z` by at most `η`, `6η ≤ a`, and those about `Z'` a move of those of `Z'` by at most `η`.
Then both recursions give the same data at every stage, and the same configurations on the bonds of the support of the component.
The recursion descends from the last stage, where the data are `W`. Equal data of the stage `m + 1` give equal minimisers by `exists_centredMinimiser_eq_of_centres`, and the step to the stage `m` reads these on cells in the support only. -/
theorem HasSupportMovedMinimiser.exists_pairLabelData_eq_of_centres [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ ⦃eMc : ℕ⦄, L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ) → ∀ {C : CubeSystem} {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X} {hL : 28 ≤ C.L} {a : ℝ}, 0 ≤ a → a ≤ c →
      ∀ {Z Z' : ℓ.RealCentre P X 𝔫.cubeTest.hG}, hX.IsRegularCentre hL 𝔫 Kd a Z → hX.IsRegularCentre hL 𝔫 Kd a Z' →
      ∀ {W : ComplexData N C.toScales} {A : StageForms N C n P} {η : ℝ}, 0 ≤ η → 6 * η ≤ a →
      (∀ m, P.oldOrder n + m ≤ n → ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) η (hX.pairLabelData hL 𝔫 Z W A m i)) →
      (∀ m, P.oldOrder n + m ≤ n → ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) ((hX.realLabelData hL 𝔫 Z'.data Z'.coord m).toComplex i) η (hX.pairLabelData hL 𝔫 Z' W A m i)) →
      ∀ m, hX.pairLabelData hL 𝔫 Z W A m = hX.pairLabelData hL 𝔫 Z' W A m ∧
        (P.oldOrder n + m ≤ n → EqOnBondsIn (ℓ.componentSupport X) (hX.pairLabelConfig hL 𝔫 Z W A m) (hX.pairLabelConfig hL 𝔫 Z' W A m)) := by
  obtain ⟨c₁, ϱ, hc₁, hlink⟩ := hS.exists_centredMinimiser_eq_of_centres hK
  obtain ⟨c₂, Cgm, hc₂, -, hconf⟩ := hS.exists_isMovedConfig_pairMinimiser
  have hCd : 1 ≤ Kd.Cd := Kd.one_le_Cd
  have hCd' : 0 < Kd.Cd' := by linarith [Kd.one_add_four_mul_Cd_le]
  have hB₃ : 0 < K.B₃ := K.B₃_pos
  have hB₆ : 0 ≤ Kd.B₆ := Kd.B₆_nonneg
  have ha₁ : 0 < K.a₁v := K.a₁v_pos
  refine ⟨min (min c₁ (K.a₁v / Kd.Cd')) (min (c₂ / K.B₃) (c₂ / (Kd.B₆ + 1))), ϱ, by positivity, ?_⟩
  intro eMc hMc hϱ C 𝔫 h𝔫 h𝔱 n ℓ P X hX hL a ha hac Z Z' hZ hZ' W A η hη hηa hmove hmove'
  simp only [le_min_iff] at hac
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hac
  rw [le_div_iff₀' hCd'] at h₂
  rw [le_div_iff₀' hB₃] at h₃
  rw [le_div_iff₀' (by positivity)] at h₄
  have hηa' : η ≤ a := by linarith
  have hηCd : η ≤ Kd.Cd * a := hηa'.trans (le_mul_of_one_le_left ha hCd)
  have hB₆η : Kd.B₆ * η ≤ Kd.B₆ * a := mul_le_mul_of_nonneg_left hηa' hB₆
  have hB₆a : 0 ≤ Kd.B₆ * a := mul_nonneg hB₆ ha
  have hmT : 2 ≤ C.toScales.mT := by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega
  have hR₂ : 5 < K.R₂ := by have := K.twentyOne_mul_le_R₂; have := K.one_lt_L; omega
  -- the minimiser of a stage is the one about its centre
  have hmin {Z₀ : ℓ.RealCentre P X 𝔫.cubeTest.hG} (hZ₀ : hX.IsRegularCentre hL 𝔫 Kd a Z₀) {m : ℕ} (hm : P.oldOrder n + m ≤ n) {V : ComplexData N C.toScales}
      (hV : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) ((hX.realLabelData hL 𝔫 Z₀.data Z₀.coord m).toComplex i) η (V i)) :
      hX.pairMinimiser hL 𝔫 Z₀ m V = (hX.stageLocalSeq hL 𝔫 m).centredMinimiser 𝔫.cubeTest.hG (ℓ.componentSupport X) (hX.stageCentre hL 𝔫 Z₀ m) V :=
    (DomainSeq.IsComplexAxialMinimiserDefined.centredMinimiser_eq (Z := hX.stageCentre hL 𝔫 Z₀ m) (hconf hMc h𝔫 ha h₂ h₃ hZ₀ hm hη hηCd (by linarith) (by linarith) hV).1 (hB₆.trans_eq hZ₀.bound_eq.symm)
      ((h𝔫.stageSupport hX hL m).isWide hR₂) (h𝔫.minimiserHyp_stageLocalSeq hX hL m).two_mul_L_le).2.symm
  have hcentre {Z₀ : ℓ.RealCentre P X 𝔫.cubeTest.hG} (hZ₀ : hX.IsRegularCentre hL 𝔫 Kd a Z₀) {m : ℕ} (hm : P.oldOrder n + m ≤ n) :
      (hX.stageLocalSeq hL 𝔫 m).IsCentreAt 𝔫.cubeTest.hr 𝔫.cubeTest.hG (ℓ.componentSupport X) K.a₀v K.a₁v Kd a (hX.realLabelData hL 𝔫 Z₀.data Z₀.coord m) (hX.stageCentre hL 𝔫 Z₀ m) := by
    have hres : SupportField.restrict (ℓ.componentSupport X) (Z₀.field m) = hX.realLabelConfig hL 𝔫 Z₀.data Z₀.coord m := hZ₀.restrict_field m hm
    rw [realLabelConfig, Label.IsSmallOld.localMinimiser, (h𝔫.minimiserHyp_stageLocalSeq hX hL m).toMinimiserUniquenessHyp.measurableAxialMinimiser_eq, h𝔱.transport_eq, h𝔫.a₀v_eq, h𝔫.a₁v_eq] at hres
    exact ⟨rfl, hres, hZ₀.radius_eq, hZ₀.bound_eq⟩
  -- equal data give equal configurations
  have hstage {m : ℕ} (hm : P.oldOrder n + m ≤ n) (hD : hX.pairLabelData hL 𝔫 Z W A m = hX.pairLabelData hL 𝔫 Z' W A m) :
      EqOnBondsIn (ℓ.componentSupport X) (hX.pairLabelConfig hL 𝔫 Z W A m) (hX.pairLabelConfig hL 𝔫 Z' W A m) := by
    have hV' : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) ((hX.realLabelData hL 𝔫 Z'.data Z'.coord m).toComplex i) η (hX.pairLabelData hL 𝔫 Z W A m i) := by
      rw [hD]
      exact hmove' m hm
    rw [pairLabelConfig, pairLabelConfig, ← hD, hmin hZ hm (hmove m hm), hmin hZ' hm hV']
    obtain rfl := h𝔫.L_eq
    obtain rfl := h𝔫.r_eq
    obtain rfl := h𝔫.eMc_eq
    exact hlink hmT (h𝔫.fits le_rfl (by norm_num) (hX.stageLocalSeq hL 𝔫 m)) hϱ hMc le_rfl (h𝔫.stageSupport hX hL m) ha h₁ (hZ.isRegularData m hm) (hcentre hZ hm) (hZ'.isRegularData m hm) (hcentre hZ' hm) hη hηa
      (fun i hi ↦ (hmove m hm i hi).mono inter_subset_left le_rfl) (fun i hi ↦ (hV' i hi).mono inter_subset_left le_rfl)
  -- the recursion
  have hdata (d : ℕ) : ∀ m, n - (P.oldOrder n + m) ≤ d → hX.pairLabelData hL 𝔫 Z W A m = hX.pairLabelData hL 𝔫 Z' W A m := by
    induction d with
    | zero =>
        intro m hm
        rw [hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega), hX.pairLabelData_of_not_lt hL 𝔫 Z' (by omega)]
    | succ d ih =>
        intro m hmd
        by_cases hm : P.oldOrder n + m < n
        swap
        · rw [hX.pairLabelData_of_not_lt hL 𝔫 Z hm, hX.pairLabelData_of_not_lt hL 𝔫 Z' hm]
        have e : hX.pairLabelData hL 𝔫 Z W A (m + 1) = hX.pairLabelData hL 𝔫 Z' W A (m + 1) := ih (m + 1) (by omega)
        have hE : EqOnBondsIn (ℓ.componentSupport X) (hX.pairLabelConfig hL 𝔫 Z W A (m + 1)) (hX.pairLabelConfig hL 𝔫 Z' W A (m + 1)) := hstage (m := m + 1) (by omega) e
        have H := h𝔫.minimiserHyp_stageLocalSeq hX hL (m + 1)
        have hpart := hX.isPartOfStep_stageLocalSeq hL 𝔫 hm
        rw [hX.pairLabelData_of_lt hL 𝔫 Z hm, hX.pairLabelData_of_lt hL 𝔫 Z' hm, ← e]
        refine complexStageData_congr (fun b hb ↦ ?_) (fun c hc b hb ↦ ?_)
        · have hb' : (b.1, b.2.cast (ℓ.cellNum_eq_of_lt hm)) ∈ (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).fine := by
            rw [hX.fine_stageCoordinateSets]
            exact Finset.mem_map_of_mem _ hb
          have h := hpart.bondCells_subset_of_mem_fine H.two_mul_L_le H.hasCollar hb'
          simp only [Site.cast_cast_symm] at h
          exact Scales.complexAverage_congr (hE.mono h.2)
        · have h := hpart.bondCells_subset_of_mem_bondsIn H.two_mul_L_le H.hasCollar hc hb
          rw [Config.cast_apply_eq, Config.cast_apply_eq]
          exact Scales.complexAverage_congr (hE.mono h.2)
  exact fun m ↦ ⟨hdata _ m le_rfl, fun hm ↦ hstage hm (hdata _ m le_rfl)⟩

end CoreLean.WilsonLoop

end
