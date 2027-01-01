module

public import CoreLean.WilsonLoop.Core.BoxPairReferenceMove
public import CoreLean.WilsonLoop.Core.LabelDataComplex
public import CoreLean.WilsonLoop.Core.LabelDataRealExists
public import CoreLean.WilsonLoop.Core.LinkCharts
public import CoreLean.WilsonLoop.Core.StageAverageLipschitz

/-!
# The data of a component near a centre at real fields

Core, `lem:label-data-real`(i), `lem:label-data-complex`: for a centre of the recursion of the data of the label which is formed with real fields, the data of the stages are regular with `2a_⋆`, and at averages of a pair near those of the centre the data are defined and near those of the centre.

* `Label.IsSmallOld.ComponentDataBounds`: the conclusions for one component.
* `HasSupportMovedMinimiser.exists_componentDataBounds`: **they hold for small fields**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Label RetainedVariational SequenceIndex HistoryTests

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}

/-- **The data of a component at a centre with real fields and at averages `Vn` near `V`** (Core, `lem:label-data-real`(i), `lem:label-data-complex`, `prop:box-pair`(iv)): the centre is regular with the constant `e`, its stages with `2a_⋆`; the objects of `def:label-data` are defined at `Vn`, the data of the last stage are a move of those of the centre by at most `t`, the
reference field of the box is within `t a_i/a_n` of `1` on the layers `i < n`, and coordinates of the centre of at most `δ` move the data of every stage by at most `K₁Nδ`. -/
structure Label.IsSmallOld.ComponentDataBounds {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (K : MinimiserConstants G r L) (Kd : BackgroundFieldNumbers) (c₉ B₈ ε e t K₁ : ℝ) (R : SignedPerm (Fin 4))
    (V : GField G (C.cellNum n)) (F : ComplexData N C.toScales) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ) (Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG) (Vn : Config N (C.cellNum n)) : Prop where
  regularCentre : hX.IsRegularCentre hL 𝔫 Kd e Z
  regular : ∀ m, P.oldOrder n + m ≤ n → IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) (hX.realLabelData hL 𝔫 Z.data Z.coord m) (2 * P.aStar)
  defined : hX.IsLabelDataDefined hL 𝔫 Z (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B' F) Z.coord.toForms
  last_move : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) t (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B' F i)
  reference_one : ∀ i (hi : i ≤ C.k), i < n → ∀ b ∈ hX.boxBonds hL i hi, G.IsMoveOn {b} 1 (t * (C.spacing i / C.spacing n)) (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) Vn i)
  coord_move : ∀ δ : ℝ, 0 ≤ δ → (∀ m hm, ‖Z.coord.toForms m hm‖ ≤ δ) → ∀ m ≤ P.depth, ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi) (hX.pairLabelData hL 𝔫 Z (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B' F) (fun _ _ ↦ 0) m i) (K₁ * P.depth * δ)
    (hX.pairLabelData hL 𝔫 Z (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B' F) Z.coord.toForms m i)

/-- **The data of a component near a centre with real fields** (Core, `lem:label-data-real`(i), `lem:label-data-complex`, `prop:box-pair`(iv)): there are `K_⋄ ≥ 1` and `c₀ > 0`, chosen before the block size `M_c`, for every `e ≤ c₀` numbers `c > 0`, `K₁ ≥ 0`, and for every `a_⋆ ≤ c` numbers `δ > 0`, `c_X > 0` with the following property. Let the fields of the component be real fields for `V`, whose
plaquettes are at most `ε`, with `M^{16}ε`, `M⁵R_nε`, and the size `labelDataSize` at most `c_X`, let `Z` be a centre formed with these fields, and let `y` bound the coordinates of `Z` and `K_⋄(1 + C₂₄M⁷)ε`, with `K_⋄^N y ≤ c`. Then `ComponentDataBounds` holds at all averages `Vn` which are a move of `V` by at most `ε` on the bonds with no end in the box. -/
theorem HasSupportMovedMinimiser.exists_componentDataBounds (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ {eMc : ℕ} {Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ}, L * K.R₂ * K.M₁ ≤ L ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → K.TwoMinimisersComparison hr hG eMc Kd' Q →
      0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ → K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ → ∀ e : ℝ, 0 < e → e ≤ c₀ → ∃ c K₁ : ℝ, 0 < c ∧ 0 ≤ K₁ ∧ ∀ aₛ : ℝ, 0 < aₛ → aₛ ≤ c → ∃ δ cX : ℝ, 0 < δ ∧ 0 < cX ∧ ∀ {C : CubeSystem} (hL : 28 ≤ C.L) {𝔫 : StageNumbers C G}, 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = aₛ → ∀ {ε : ℝ}, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ cX → (C.M : ℝ) ^ 5 * C.R n * ε ≤ cX → C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ cX → labelDataSize C P n δ ε ≤ cX →
      ∀ {R : SignedPerm (Fin 4)} {V : GField G (C.cellNum n)} {F : Data G C.toScales} {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ} {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG}, hX.IsRealFields hL 𝔫 ε V F B' Z.coord →
      Z.data.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F.toComplex → (∀ m, P.oldOrder n + m ≤ n → Z.field m = hX.realLabelField hL 𝔫 Z.data Z.coord m) → Z.radius = Kd.Cd * e → Z.bound = Kd.B₆ →
      ∀ {y : ℝ}, (∀ m, P.oldOrder n + m < n → P.δ' (P.oldOrder n + m) ≤ y) → Kc * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * ε) ≤ y → Kc ^ P.depth * y ≤ c →
      ∀ {Vn : Config N (C.cellNum n)}, G.IsMoveOn (C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) (ℓ.treatedBox P.toOperationParams X)) V.toConfig ε Vn →
        hX.ComponentDataBounds hL 𝔫 K Kd c₉ B₈ ε e (Kc * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * ε)) K₁ R V F.toComplex B' Z Vn := by
  obtain ⟨Kc₁, Cgm, c₀₁, hKc₁, -, hc₀₁, Hcx⟩ := hS.exists_isMovedStage
  obtain ⟨Kc₂, c₂, hKc₂, hc₂, Hco⟩ := hS.exists_isMoveOn_pairLabelData_coordZero
  obtain ⟨Kc, hKc⟩ : ∃ Kc : ℝ, Kc = max (max Kc₁ Kc₂) 32 := ⟨_, rfl⟩
  have hKc₁' : Kc₁ ≤ Kc := hKc ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hKc₂' : Kc₂ ≤ Kc := hKc ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hKc₃₂ : 32 ≤ Kc := hKc ▸ le_max_right _ _
  have hKc₀ : 1 ≤ Kc := hKc₁.trans hKc₁'
  refine ⟨Kc, min c₀₁ c₂, hKc₀, lt_min hc₀₁ hc₂, fun {eMc Kd' Q c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄} hMc hc hb hQ hc₁₀' hc₁₄ hC₂₄ hbox e he hec ↦ ?_⟩
  have hC₂₄₀ : 0 < C₂₄ := zero_lt_one.trans_le hC₂₄
  obtain ⟨c₀₂, hc₀₂, Hlast⟩ := hbox.exists_isMoveOn_lastStageData hC₂₄
  obtain ⟨c₁, hc₁e⟩ : ∃ c₁ : ℝ, c₁ = min c₀₁ c₀₂ := ⟨_, rfl⟩
  have hc₁ : 0 < c₁ := hc₁e ▸ lt_min hc₀₁ hc₀₂
  have hc₁₁ : c₁ ≤ c₀₁ := hc₁e ▸ min_le_left _ _
  have hc₁₂ : c₁ ≤ c₀₂ := hc₁e ▸ min_le_right _ _
  obtain ⟨a₀, δ, ha₀, hδ, Hre⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  obtain ⟨c₄, hc₄, Hsup⟩ := Label.IsSmallOld.exists_boxPairReferenceAt_mem_sup G L
  obtain ⟨r₀, hr₀, Hlog⟩ := G.exists_lieC_eq_expU_of_near
  obtain ⟨c₃, hc₃e⟩ : ∃ c₃ : ℝ, c₃ = min c₄ r₀ := ⟨_, rfl⟩
  have hc₃ : 0 < c₃ := hc₃e ▸ lt_min hc₄ hr₀
  obtain ⟨hec₁, hec₂⟩ : e ≤ c₀₁ ∧ e ≤ c₂ := le_min_iff.1 hec
  have h2e : 2 * (e / 2) = e := by ring
  obtain ⟨c₁', hc₁', Hcx⟩ := @Hcx eMc hMc (e / 2) (half_pos he) (by rw [h2e]; exact hec₁)
  obtain ⟨c₂', K₁, hc₂', hK₁, Hco⟩ := @Hco eMc hMc (e / 2) (half_pos he) (by rw [h2e]; exact hec₂)
  rw [h2e] at Hcx Hco
  refine ⟨min (min c₁' c₂') (min a₀ (e / 2)), K₁, by positivity, hK₁, fun aₛ haₛ haₛ' ↦ ?_⟩
  obtain ⟨haₛ₁, haₛ₂⟩ : aₛ ≤ a₀ ∧ aₛ ≤ e / 2 := le_min_iff.1 (haₛ'.trans (min_le_right _ _))
  obtain ⟨d, cX, hd, -, hcX, Hre⟩ := Hre aₛ haₛ haₛ₁
  refine ⟨δ, min (min (5 * d) cX) (min (min (5 * c₁₀') c₁) (min c₁₄ c₃)), hδ, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 h7 hsize R V F B' Z hF hZd hZf hZr hZb y hδy hyε hyc Vn hVn
  simp only [le_min_iff] at h16 h5 h7 hsize hyc
  obtain ⟨⟨h16d, -⟩, ⟨h16c, -⟩, -⟩ : ((C.M : ℝ) ^ 16 * ε ≤ 5 * d ∧ (C.M : ℝ) ^ 16 * ε ≤ cX) ∧ ((C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' ∧ (C.M : ℝ) ^ 16 * ε ≤ c₁) ∧ (C.M : ℝ) ^ 16 * ε ≤ c₁₄ ∧ (C.M : ℝ) ^ 16 * ε ≤ c₃ := h16
  obtain ⟨⟨h5d, -⟩, ⟨h5c, -⟩, -⟩ : ((C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * d ∧ (C.M : ℝ) ^ 5 * C.R n * ε ≤ cX) ∧ ((C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' ∧ (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₁) ∧ (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₁₄ ∧ (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₃ := h5
  obtain ⟨-, ⟨-, h7₁⟩, h7₂, h7₃⟩ : (C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ 5 * d ∧ C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ cX) ∧ (C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ 5 * c₁₀' ∧ C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁) ∧ C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₁₄ ∧ C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₃ := h7
  obtain ⟨⟨-, hsX⟩, ⟨-, hs₁⟩, -⟩ : (labelDataSize C P n δ ε ≤ 5 * d ∧ labelDataSize C P n δ ε ≤ cX) ∧ (labelDataSize C P n δ ε ≤ 5 * c₁₀' ∧ labelDataSize C P n δ ε ≤ c₁) ∧ labelDataSize C P n δ ε ≤ c₁₄ ∧ labelDataSize C P n δ ε ≤ c₃ := hsize
  obtain ⟨⟨hy₁, hy₂⟩, -⟩ : (Kc ^ P.depth * y ≤ c₁' ∧ Kc ^ P.depth * y ≤ c₂') ∧ Kc ^ P.depth * y ≤ a₀ ∧ Kc ^ P.depth * y ≤ e / 2 := hyc
  have hdep : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [h𝔱.transport_eq, h𝔫.toUsesMinimiserConstants.mean_eq, TransportRule.ofRetained_mean]
  obtain ⟨-, hδn, hδj⟩ : (C.M : ℝ) ^ 7 * ε ≤ c₁ ∧ P.δ' n ≤ c₁ ∧ ∀ j, P.oldOrder n ≤ j → j < n → P.δ' j ≤ c₁ := le_of_labelDataSize_le hε.le hs₁
  have hcoord₁ : ∀ m hm, ‖Z.coord.toForms m hm‖ ≤ c₁ := fun m hm ↦ (hF.norm_coord_le m hm).trans (hδj _ (Nat.le_add_right _ _) hm)
  have hcoordy : ∀ m hm, ‖Z.coord.toForms m hm‖ ≤ y := fun m hm ↦ (hF.norm_coord_le m hm).trans (hδy m hm)
  -- the centre is regular
  obtain ⟨W, hW, hreg⟩ := Hre C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16d h5d hsX R V F B' Z.coord hF
  obtain rfl : W = Z.data := Data.toComplex_injective (hW.trans hZd.symm)
  have hZ : hX.IsRegularCentre hL 𝔫 Kd e Z := ⟨hZf, hZr, hZb, fun m hm ↦ (hreg m hm).mono (by rw [hPa]; linarith only [haₛ₂])⟩
  -- the numbers of the move
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = (1 + C₂₄ * (C.M : ℝ) ^ 7) * ε := ⟨_, rfl⟩
  have hCM : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 := by positivity
  have hs₀ : 0 < s := by rw [hs]; positivity
  rw [← hs] at hyε ⊢
  have hKcs : 0 < Kc * s := mul_pos (by linarith only [hKc₀]) hs₀
  have hy : 0 < y := hKcs.trans_le hyε
  have hpow₁ : Kc₁ ^ P.depth * y ≤ c₁' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hKc₁) hKc₁' _) hy.le).trans hy₁
  have hpow₂ : Kc₂ ^ P.depth * y ≤ c₂' := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (zero_le_one.trans hKc₂) hKc₂' _) hy.le).trans hy₂
  -- the last stage and the stages at the averages `Vn`
  have hlast : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (Z.data.toComplex i) (Kc * s) (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B' F.toComplex i) := fun i hi ↦ by
    have h : G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F.toComplex i) (32 * (1 + C₂₄ * (C.M : ℝ) ^ 7) * ε) (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B' F.toComplex i) :=
      Hlast C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX ε ε hε le_rfl h16c h5c h7₂ (h7₁.trans hc₁₂) V hF.plaqSmallOn R Vn hVn B' B' F.toComplex (fun i hi b hb ↦ ⟨G.lie_subset_lieC (hF.box i hi b hb).1, (hF.box i hi b hb).2.trans (hδn.trans hc₁₂)⟩)
        (fun i hi b hb ↦ ⟨G.lie_subset_lieC (hF.box i hi b hb).1, by rw [sub_self, norm_zero]; exact hε.le⟩) i hi
    rw [hZd]
    exact h.mono subset_rfl (by rw [mul_assoc, ← hs]; exact mul_le_mul_of_nonneg_right hKc₃₂ hs₀.le)
  have hdef : hX.IsLabelDataDefined hL 𝔫 Z (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B' F.toComplex) Z.coord.toForms :=
    (Hcx h𝔫 (hX := hX) (hL := hL) hZ (fun m hm ↦ (hcoord₁ m hm).trans hc₁₁) hy hpow₁ (W := hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V Vn B' F.toComplex) (A := Z.coord.toForms) (fun i hi ↦ (hlast i hi).mono subset_rfl hyε) (fun m hm μ x ↦ G.lie_subset_lieC (lieForm_apply_mem _ _ _)) (fun m hm ↦ by rw [sub_self, norm_zero]; exact hy.le)).1
  exact {
    regularCentre := hZ
    regular := hreg
    defined := hdef
    last_move := hlast
    reference_one := fun i hi hin b hb b' hb' ↦ by
      obtain rfl : b' = b := mem_singleton.1 hb'
      have hq₀ : 0 ≤ C.spacing i / C.spacing n := div_nonneg (C.spacing_pos i).le (C.spacing_pos n).le
      have hq₁ : C.spacing i / C.spacing n ≤ 1 := (div_le_one (C.spacing_pos n)).2 (C.spacing_monotone hin.le)
      have hϑ₀ : 0 ≤ C₂₄ * (C.M : ℝ) ^ 7 * ε := mul_nonneg hCM hε.le
      obtain ⟨h7₄, h7₅⟩ : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c₄ ∧ C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ r₀ := le_min_iff.1 (hc₃e ▸ h7₃)
      have hprop : hX.BoxPairProperty hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) Vn (C₂₄ * (C.M : ℝ) ^ 7 * ε) :=
        hbox C hL 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ .mean ht n ℓ P X hX ε hε h16c h5c h7₂ V hF.plaqSmallOn R Vn hVn
      obtain ⟨Y, hY, hYn, hYe⟩ := Hlog (mul_nonneg hϑ₀ hq₀) ((mul_le_of_le_one_right hϑ₀ hq₁).trans h7₅) (Hsup C h𝔫.L_eq hL n ℓ P X hX 𝔫 R _ _ Vn _ h7₄ hprop (fun _ hb₁ ↦ hVn.mem_sup hb₁) i hi b' hb) (hprop.norm_reference_sub_one_le_of_lt i hi hin b' hb)
      refine ⟨Y, hY, hYn.trans ?_, hYe.trans (mul_one _).symm⟩
      have h₁ : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ s := by rw [hs]; linarith only [hε]
      have h₂ : 2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε) ≤ Kc * s := mul_le_mul (by linarith only [hKc₃₂]) h₁ hϑ₀ (by linarith only [hKc₀])
      calc 2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε * (C.spacing i / C.spacing n)) = 2 * (C₂₄ * (C.M : ℝ) ^ 7 * ε) * (C.spacing i / C.spacing n) := by ring
        _ ≤ Kc * s * (C.spacing i / C.spacing n) := mul_le_mul_of_nonneg_right h₂ hq₀
    coord_move := fun δ' hδ' hδ'' ↦ by
      refine fun m hm i hi ↦ (Hco h𝔫 h𝔱 (hX := hX) (hL := hL) hZ hy hpow₂ hcoordy (fun i hi ↦ (hlast i hi).mono subset_rfl hyε) (B := Z.coord) (δ := min δ' y) (le_min hδ' hy.le) (min_le_right _ _) (fun m hm ↦ le_min (hδ'' m hm) (hcoordy m hm)) m hm i hi).mono subset_rfl ?_
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (mul_nonneg hK₁ (Nat.cast_nonneg _)) }

end CoreLean.WilsonLoop

end
