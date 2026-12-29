module

public import CoreLean.WilsonLoop.Core.FarPlaquetteSlice
public import CoreLean.WilsonLoop.Core.FirstOrderRealPair
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.LineDeriv.Expansion

/-!
# The first order of the lumped action at real averages — `prop:wilson-local-complex`, (B1)(ii)

Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `prop:wilson-local-complex`, Step B,
(B1)(ii), on the real slice: for real `𝔠` and a real field `B'` on `𝐁_0` far from the old region,
the derivative of the action of `c^{(0)}_X[e^{i𝔠}V; ·]` on all the plaquettes of `X`, at vanishing
fields and in the direction `(B', 0)`, is exponentially small.  At the point `(𝔠, tB')` the
configuration is the minimal one for the data `e^{itB'}W`, where `W` are those at `(𝔠, 0)`; so the
derivative is the first order of the action at the base `W` (`Core/FirstOrderRealPair.lean`).

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.expMul_boxLieField_apply`: the data of the last stage at
  a field `B'` with values in `𝔤`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.pairMinimiser_apply_of_notMem_bondsIn`: the
  configuration of a stage off the support.
* `CoreLean.WilsonLoop.Label.IsSmallOld.plaquetteActionOn_localMinimiser_sub_eq`: the plaquettes off
  the support cancel for two minimal configurations.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_one_le_real`.

## References

* Core, `prop:wilson-local-complex` (Step B, (B1)(ii)), `def:label-data`(i),
  `thm:background-field`(iii).
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open AverageHolo Blocks _root_.CoreLean.GaugeGroup

variable {N : ℕ} {G : GaugeGroup N}

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

/-- **The data of the last stage at a field `B'` with values in `𝔤`** (Core, `def:label-data`(i)):
on the bonds of the layers of `{Ω^X_i}` they are `e^{iB'}W`, where `W` are the data at `B' = 0`. -/
theorem expMul_boxLieField_apply [CompactSpace G.carrier] {hG : G.LieInput}
    {W : Data G C.toScales} {Vn : Config N (C.cellNum n)} {V₀ F : ComplexData N C.toScales}
    (hW : W.toComplex = hX.lastStageData hL 𝔫 Vn V₀ 0 F)
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
    (hB' : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B' i b ∈ G.lie) {i : ℕ} (hi : i ≤ C.k)
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) :
    (Data.expMul hG (hX.boxLieField hL hG B') W).toComplex i b.1 b.2 =
      hX.lastStageData hL 𝔫 Vn V₀ B' F i b.1 b.2 := by
  have h₀ : ((W i b.1 b.2 : G.carrier) : (Matrix (Fin N) (Fin N) ℂ)ˣ) =
    hX.lastStageData hL 𝔫 Vn V₀ 0 F i b.1 b.2 := congrFun₂ (congrFun hW i) b.1 b.2
  rw [Data.toComplex_apply, Data.expMul_apply, Subgroup.coe_mul, LieSpace.coe_expChart, h₀]
  by_cases hbB : b ∈ hX.boxBonds hL i hi
  · have hbs : b ∈ hX.stageDataBonds hL 𝔫 P.depth i hi :=
      mem_inter.2 ⟨hb, (hX.le_and_mem_bondsWithin_of_mem hL (R := 1) (.inr hbB)).2⟩
    rw [hX.val_boxLieField hL hbB (hB' i hi _ hbB)]
    simp only [lastStageData, ComplexData.piecewise_apply_of_mem hi hbs,
      ComplexData.piecewise_apply_of_mem hi hbB]
    rw [Pi.zero_apply, Pi.zero_apply, smul_zero, expU_zero, one_mul]
  · rw [hX.boxLieField_of_notMem hL hbB, map_zero, smul_zero, expU_zero, one_mul]
    obtain ⟨v, h⟩ | ⟨hb', -⟩ | ⟨b', -, h⟩ := hX.lastStageData_apply_cases hL 𝔫 F hi b
    · rw [h, h]
    · exact absurd hb' hbB
    · rw [h, h]

/-- The field `B'` on `𝐁_0`, continued by `0`, is homogeneous over the reals. -/
theorem boxLieField_smul {hG : G.LieInput} {B' : hX.BoxCoordinates hL hG}
    (hB' : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B'.toField i b ∈ G.lie) (t : ℝ) :
    hX.boxLieField hL hG ((t : ℂ) • B').toField = t • hX.boxLieField hL hG B'.toField := by
  funext i b
  by_cases h : ∃ hi, b ∈ hX.boxBonds hL i hi
  · obtain ⟨hi, hb⟩ := h
    have hval : ((t : ℂ) • B').toField i b = (t : ℂ) • B'.toField i b := by
      rw [BoxCoordinates.toField_smul, Pi.smul_apply]
    refine LieSpace.val_injective ?_
    rw [Pi.smul_apply, Pi.smul_apply, map_smul, hX.val_boxLieField hL hb (hB' i hi b hb),
      hX.val_boxLieField hL hb (hval ▸ G.smul_mem_lie (hB' i hi b hb) t), hval, Complex.coe_smul]
  · have h₀ (B : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ) :
        hX.boxLieField hL hG B i b = 0 := dite_eq_right fun h' ↦ h h'.1
    rw [Pi.smul_apply, Pi.smul_apply, h₀, h₀, smul_zero]

end Label.IsSmallOld

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
  {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The configuration of a stage off the support** (Core, `def:label`, the convention after
`def:successive-sequences`): at complex data which on the layers of the stage `m` are those of the
centre moved by at most `s`, it is at the bonds which are not in `X ∩ W⁺` the field of the centre,
the datum of the layer zero. -/
theorem HasSupportMovedMinimiser.pairMinimiser_apply_of_notMem_bondsIn
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {C : CubeSystem} {𝔫 : StageNumbers C G} (h𝔫 : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ}
    {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} {hX : ℓ.IsSmallOld P X}
    {hL : 28 ≤ C.L} {a : ℝ} (ha : 0 ≤ a) (haK : Kd.Cd' * a ≤ K.a₁v)
    {Z : ℓ.RealCentre P X 𝔫.cubeTest.hG} (hZ : hX.IsRegularCentre hL 𝔫 Kd a Z) {m : ℕ}
    (hm : P.oldOrder n + m ≤ n) {W : ComplexData N C.toScales} {s : ℝ} (hs₀ : 0 ≤ s)
    (hs : s ≤ 1 / 9) (hsa : s ≤ Kd.Cd * a)
    (hW : ∀ i (hi : i ≤ C.k), G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 m).layerBonds i hi)
      ((hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex i) s (W i))
    {b : Fin 4 × Site C.size} (hb : b ∉ bondsIn (ℓ.componentSupport X)) :
    hX.pairMinimiser hL 𝔫 Z m W b.1 b.2 = (Z.field m).toConfig b.1 b.2 := by
  have h := ComplexData.layerRows_toLayer_mem_rowPolydiscC (D := hX.stageLocalSeq hL 𝔫 m) (V := W)
    (V' := (hX.realLabelData hL 𝔫 Z.data Z.coord m).toComplex) hs₀
    (by linarith [Real.log_two_gt_d9]) hW
  rw [ComplexData.toLayer_toComplex] at h
  exact ((hS.isBackgroundCentre hMc h𝔫 ha haK hZ).isBase m
    hm).complexAxialMinimiser_apply_of_notMem_bondsIn
      (h𝔫.minimiserHyp_stageLocalSeq hX hL m).hasCollar
      ⟨h.1, h.2.trans (hZ.radius_eq ▸ hsa)⟩ hb

/-- **The lumped action at a real field `B'`** (Core, `prop:wilson-local-complex`, Step B, (B1);
`def:label-data`): there are `K_⋄ ≥ 1` and `c₀ > 0`, and for every `a > 0` with `2a ≤ c₀` a number
`c_⋄ > 0`, chosen before the lattice, the label and the fields, with the following property.  Let
`Z` be the real centre of the pair at vanishing fields with the radius `ε` and the constant `2a`,
`C₂₄M⁷ε ≤ c_⋄`, let `0 < r_⋄ ≤ ε` with `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c_⋄`, and `‖𝔠‖_∞ ≤ r_⋄`.  Let the
data of the last stage at `(𝔠, 0)` have values `W` in `G`, and let `B'` have values in `𝔤`,
`‖B'‖_∞ ≤ r_⋄`, with regular data `e^{iB'}W`.  Then for every weight the lumped action at
`(𝔠, (B', 0))` is the action of the minimal configuration for `e^{iB'}W` on the support `X ∩ W⁺`,
continued by the field of the centre, the datum of the layer zero. -/
theorem HasSupportMovedMinimiser.exists_lumpedAction_eq_action_localMinimiser
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {c₉ B₈ c₁₀ c₁₄ C₂₄ : ℝ} (hc₁₄ : 0 < c₁₄) (hC₂₄ : 1 ≤ C₂₄)
    (hbox : K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀ c₁₄ C₂₄) :
    ∃ Kc c₀ : ℝ, 1 ≤ Kc ∧ 0 < c₀ ∧ ∀ a : ℝ, 0 < a → 2 * a ≤ c₀ → ∃ c : ℝ, 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X} {R : SignedPerm (Fin 4)} {ε rd : ℝ}
        {V : GField G (C.cellNum n)} {F : ComplexData N C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀ ε (2 * a) V F Z → 0 < rd → rd ≤ ε →
      C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ c → labelMoveSize C P.toOperationParams Kc C₂₄ rd ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ ≤ rd → ∀ {W : Data G C.toScales},
      W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V (𝔠.move V) 0 F →
      ∀ {B' : hX.BoxCoordinates hL hG}, ‖B'‖ ≤ rd →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B'.toField i b ∈ G.lie) →
      IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
        (ℓ.componentSupport X)
        (Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG B'.toField) W) K.a₁v →
      ∀ w, hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F w (𝔠, (B', 0)) =
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w ((hX.localMinimiser hL 𝔫 P.depth
          (Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG B'.toField)
            W)).extend (Z.field P.depth)).toConfig := by
  obtain ⟨c₁, hc₁, hlast⟩ := hbox.exists_isMoveOn_of_isPairCentre hc₁₄ hC₂₄
  obtain ⟨Kc, c₀, hKc, hc₀, hconf⟩ := hS.exists_plaquetteActionOn_pairLabelConfig_zero_eq hMc
  have ha₁ := K.a₁v_pos
  have hCd := Kd.one_le_Cd
  have hCd' := Kd.Cd'_pos
  refine ⟨max 32 Kc, min c₀ (K.a₁v / Kd.Cd'), hKc.trans (le_max_right _ _), by positivity,
    fun a ha hac ↦ ?_⟩
  simp only [le_min_iff] at hac
  obtain ⟨hac₀, hac₁⟩ := hac
  rw [le_div_iff₀ hCd'] at hac₁
  obtain ⟨c, hc, hconf⟩ := hconf a ha hac₀
  refine ⟨min c₁ (min c (min (1 / 9) (2 * a))), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX R ε rd V F Z hZ hrd hrdε hsm hs 𝔠 h𝔠 W hW B' hB' hreal hreg w
  simp only [le_min_iff] at hs
  obtain ⟨-, hs, hs₂, hs₃⟩ := hs
  have hC₂₄' : 0 < C₂₄ := by linarith
  -- the size `y` of the moves
  obtain ⟨y, hy⟩ : ∃ y, y = 32 * (1 + C₂₄ * (C.M : ℝ) ^ 7) * rd := ⟨_, rfl⟩
  have hy₀ : 0 < y := by rw [hy]; positivity
  have hyK : Kc ^ P.depth * y ≤ labelMoveSize C P.toOperationParams (max 32 Kc) C₂₄ rd := by
    have : (0 : ℝ) ≤ Kc := by linarith
    calc _ = Kc ^ P.depth * 32 * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) := by rw [hy]; ring
      _ ≤ (max 32 Kc) ^ P.depth * max 32 Kc * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rd) := by
        gcongr
        exacts [le_max_right _ _, le_max_left _ _]
      _ = _ := by rw [labelMoveSize, pow_succ (max 32 Kc)]
  have hy₁ : y ≤ labelMoveSize C P.toOperationParams (max 32 Kc) C₂₄ rd :=
    (le_mul_of_one_le_left hy₀.le (one_le_pow₀ hKc)).trans hyK
  -- the data at `B'`
  have hmove := (hlast h𝔫 h𝔱 hZ (hsm.trans (min_le_left _ _)) hrd hrdε h𝔠).1 hB'
  rw [← hy] at hmove
  have hlayer {i} (hi : i ≤ C.k) {b} (hb : b ∈ (hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi) :=
    hX.expMul_boxLieField_apply hL 𝔫 (hG := 𝔫.cubeTest.hG) hW hreal hi hb
  have hlayer' : (Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG B'.toField)
      W).toComplex.toLayer (hX.stageLocalSeq hL 𝔫 P.depth) = (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε
        R V (𝔠.move V) B'.toField F).toLayer (hX.stageLocalSeq hL 𝔫 P.depth) :=
    ComplexData.toLayer_eq_toLayer_iff.2 fun i hi b hb ↦ hlayer hi hb
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  have hZd : hX.realLabelData hL 𝔫 Z.data Z.coord P.depth = Z.data :=
    hX.realLabelData_of_not_lt hL 𝔫 (by omega)
  have hA0 : (0 : ℓ.ComplexStageCoordinates P.toOperationParams X hG).toForms = fun _ _ ↦ 0 :=
    funext₂ fun m hm ↦ Label.ComplexStageCoordinates.toForms_zero m hm
  have hlump : hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F w
      (𝔠, (B', 0)) = plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) w
        (hX.pairLabelConfig hL 𝔫 Z (hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V (𝔠.move V)
          B'.toField F) (0 : ℓ.ComplexStageCoordinates P.toOperationParams X hG).toForms 0) := rfl
  rw [hlump, hA0, hconf h𝔫 h𝔱 hZ.isRegularCentre hZ.coord_eq hy₀ (hyK.trans hs) hmove w]
  have hmove' i (hi : i ≤ C.k) : G.IsMoveOn ((hX.stageLocalSeq hL 𝔫 P.depth).layerBonds i hi)
      ((hX.realLabelData hL 𝔫 Z.data Z.coord P.depth).toComplex i) y
      ((Data.expMul 𝔫.cubeTest.hG (hX.boxLieField hL 𝔫.cubeTest.hG B'.toField) W).toComplex i) :=
    fun b hb ↦ by
      rw [hZd, hlayer hi hb]
      exact hmove i hi b hb
  refine plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) fun b _ ↦ ?_
  rw [Config.gauge_one, GField.toConfig_apply]
  have hya : y ≤ Kd.Cd * (2 * a) := by nlinarith
  rw [Label.IsSmallOld.pairMinimiser, Label.IsSmallOld.complexLocalMinimiser, ← hlayer']
  by_cases hbW : b ∈ bondsIn (ℓ.componentSupport X)
  · rw [SupportField.extend_of_mem _ _ hbW]
    exact hS.pairMinimiser_toComplex_eq hMc h𝔫 h𝔱 (by positivity) (by linarith) hZ.isRegularCentre
      hdepth.le hreg hy₀.le (by linarith) hya hmove' hbW
  · rw [SupportField.extend_of_notMem _ _ hbW]
    exact hS.pairMinimiser_apply_of_notMem_bondsIn hMc h𝔫 (by positivity) (by linarith)
      hZ.isRegularCentre hdepth.le hy₀.le (by linarith) hya hmove' hbW

/-- **The plaquettes off the support cancel for two minimal configurations** (Core, the convention
after `def:successive-sequences`): if the data `V` and `V'` of a stage agree on the layer zero, the
difference of the actions on `X` of the two minimal configurations, continued by the same field off
`X ∩ W⁺`, is that of the plaquettes in `X ∩ W⁺`. -/
theorem Label.IsSmallOld.plaquetteActionOn_localMinimiser_sub_eq {eMc : ℕ} {C : CubeSystem}
    {𝔫 : StageNumbers C G} (hS : 𝔫.MinimiserSetting K hr hG eMc) {n : ℕ} {ℓ : Label C n}
    {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
    (hL : 28 ≤ C.L) {m : ℕ} {V V' : Data G C.toScales} {a : ℝ} (ha : 0 ≤ a) (haK : a ≤ K.a₁v)
    (hV : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) V a)
    (hV' : IsRegularData 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) V' a)
    (h₀ : V'.background = V.background) (F : GField G C.size)
    (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) :
    plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ
          ((hX.localMinimiser hL 𝔫 m V').extend F).toConfig -
        plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) ζ
          ((hX.localMinimiser hL 𝔫 m V).extend F).toConfig =
      plaquetteActionOn (ℓ.componentSupport X) ζ
          ((hX.localMinimiser hL 𝔫 m V').extend 1).toConfig -
        plaquetteActionOn (ℓ.componentSupport X) ζ
          ((hX.localMinimiser hL 𝔫 m V).extend 1).toConfig := by
  have hext (U : SupportField G (ℓ.componentSupport X)) :
      plaquetteActionOn (ℓ.componentSupport X) ζ (U.extend F).toConfig =
        plaquetteActionOn (ℓ.componentSupport X) ζ (U.extend 1).toConfig :=
    sum_congr rfl fun p hp ↦ congrArg _ (actionTerm_congr_of_bondsIn hp fun b hb ↦ by
      rw [GField.toConfig_apply, GField.toConfig_apply, SupportField.extend_of_mem _ _ hb,
        SupportField.extend_of_mem _ _ hb])
  rw [(hS.minimiserHyp_stageLocalSeq hX hL m).hasCollar.plaquetteActionOn_sub_eq ζ
    fun b _ h₁ h₂ ↦ ?_, inter_eq_right.2 (ℓ.componentSupport_subset X), hext, hext]
  rw [GField.toConfig_apply, GField.toConfig_apply]
  by_cases hb : b ∈ bondsIn (ℓ.componentSupport X)
  · have key {U : Data G C.toScales} (hU : IsRegularData 𝔫.cubeTest.hr
        (hX.stageLocalSeq hL 𝔫 m) (ℓ.componentSupport X) U a) :=
      extend_background_apply_of_notMem_Ω_one
        (localMinimiser_mem_regularFields_inter_fieldsWithData hS hX hL ha haK hU).2 h₁ h₂
    have h := (key hV').trans ((congrFun₂ h₀ _ _).trans (key hV).symm)
    rw [SupportField.extend_of_mem _ _ hb, SupportField.extend_of_mem _ _ hb] at h
    rw [SupportField.extend_of_mem _ _ hb, SupportField.extend_of_mem _ _ hb, h]
  · rw [SupportField.extend_of_notMem _ _ hb, SupportField.extend_of_notMem _ _ hb]

/-- **The first order of the lumped action at real averages** (Core, `prop:wilson-local-complex`,
Step B, (B1)(ii), on the real slice): there are `δ > 0` and `ϱ`, depending on the numbers `K` and
`Kd` only; for `M_c ≥ ϱ` and the numbers of `prop:free-data`, `prop:box-general` and `prop:box-pair`
there are `K_⋄ ≥ 1`, `C₀ ≥ 0` and `a₀ > 0`; and for `a_⋆ ≤ a₀` there are
`0 < c₁₀'' ≤ min (c₁₀, c₁₀')` and `c > 0`, chosen before the lattice, the label and the fields, with
the following property.  Let `Z` be the real centre of the pair at vanishing fields, with the radius
`ε`, let the real fields `V`, `F` have the bounds of `lem:label-data-real`, `M⁷ε ≤ c`, `δ'_n ≤ c`,
let `0 < r_⋄ ≤ ε` with `K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄ ≤ c`, and let `𝔠` have values in `𝔤` and
`‖𝔠‖_∞ < r_⋄`.  For a field `B'` on `𝐁_0` with values in `𝔤`, which vanishes at the bonds within
less than `½σ` of `W_h^{∼2}`, the derivative of the action of `c^{(0)}_X[e^{i𝔠}V; ·]` on all the
plaquettes of `X`, at vanishing fields and in the direction `(B', 0)`, is at most
`C₀T⁴Ne^{-δT}‖B'‖/a_⋆`, `T = LMR_{h+1}`. -/
theorem HasSupportMovedMinimiser.exists_norm_fderiv_lumpedAction_one_le_real
    [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hK : K.IsMinimalOrbit hr hG) :
    ∃ δ ϱ : ℝ, 0 < δ ∧ ∀ {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ : ℝ},
      L * K.R₂ * K.M₁ ≤ L ^ eMc → ϱ ≤ (L : ℝ) ^ eMc → K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → 0 < c₁₀' → 0 < c₁₄ → 1 ≤ C₂₄ →
      K.IsBoxPairConstants hr hG Kd eMc c₉ B₈ c₁₀' c₁₄ C₂₄ →
      ∃ Kc C₀ a₀ : ℝ, 1 ≤ Kc ∧ 0 ≤ C₀ ∧ 0 < a₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀'' c : ℝ, 0 < c₁₀'' ∧ c₁₀'' ≤ c₁₀ ∧ c₁₀'' ≤ c₁₀' ∧ 0 < c ∧
      ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
      𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
        {hX : ℓ.IsSmallOld P.toOperationParams X}, P.aStar = a →
      ∀ {R : SignedPerm (Fin 4)} {ε rd : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
        {Z : ℓ.RealCentre P.toOperationParams X 𝔫.cubeTest.hG},
      hX.IsPairCentre hL 𝔫 K Kd R c₉ B₈ c₁₀'' ε (2 * a) V F.toComplex Z → 0 < rd → rd ≤ ε →
      hX.IsRealFields hL 𝔫 ε V F 0 (fun _ _ ↦ 0) → (C.M : ℝ) ^ 7 * ε ≤ c → P.δ' n ≤ c →
      labelMoveSize C P.toOperationParams Kc C₂₄ rd ≤ c →
      ∀ {𝔠 : ℓ.OuterCoordinates P.toOperationParams X hG}, ‖𝔠‖ < rd →
      (∀ b, (𝔠 b : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) → ∀ {B' : hX.BoxCoordinates hL hG},
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B'.toField i b ∈ G.lie) →
      (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, B'.toField i b ≠ 0 →
        ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
          C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2)) →
      ‖fderiv ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V)
          F.toComplex 1 (𝔠, x)) 0 (B', 0)‖ ≤
        C₀ * (‖B'‖ / a) * ((C.L * C.M * C.R (P.oldOrder n + 1)) ^ 4 * P.depth *
          Real.exp (-(δ * (C.L * C.M * C.R (P.oldOrder n + 1))))) := by
  obtain ⟨δ, ϱ, hδ, Hfirst⟩ := hS.exists_norm_actionFirstOrder_lastStage_le hL28 hK
  refine ⟨δ, ϱ, hδ, ?_⟩
  intro eMc c₉ B₈ c₁₀ C₁₄ c₁₀' c₁₄ C₂₄ hMc hϱ hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨a₁, C₀, ha₁, hC₀, Hfirst⟩ := Hfirst hMc hϱ
  obtain ⟨e₁, he₁, he₁', Hfirst⟩ := Hfirst hc hb
  obtain ⟨e₂, x₂, he₂, he₂', he₂'', hx₂, Hmove⟩ :=
    hS.exists_pairBoxConfig_move_eq hL28 hK hMc hc hb hc₁₀' hc₁₄ hC₂₄ hbox
  obtain ⟨K₃, a₃, hK₃, ha₃, Hlump⟩ :=
    hS.exists_lumpedAction_eq_action_localMinimiser hMc hc₁₄ hC₂₄ hbox
  obtain ⟨K₄, a₄, hK₄, ha₄, Han⟩ := hS.exists_analyticOnNhd_lumpedAction hK hMc hc₁₄ hC₂₄ hbox
  obtain ⟨a₅, Cr, C₅, ha₅, hCr, hC₅, Hbase⟩ := hS.exists_norm_action_expMul_sub_fderiv_le hMc
  have ha₁v := K.a₁v_pos
  have hC₂₄' : 0 < C₂₄ := by linarith
  refine ⟨max K₃ K₄, C₀, min (min a₁ (min (a₃ / 2) (a₄ / 2)))
    (min (a₅ / 2) (K.a₁v / (2 * Cr))), hK₃.trans (le_max_left _ _), hC₀, by positivity,
    fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨⟨haa₁, haa₃, haa₄⟩, haa₅, haa₆⟩ := haa
  rw [le_div_iff₀ (by positivity)] at haa₆
  obtain ⟨x₁, hx₁, Hfirst⟩ := Hfirst a ha haa₁
  obtain ⟨x₃, hx₃, Hlump⟩ := Hlump a ha (by linarith)
  obtain ⟨x₄, hx₄, Han⟩ := Han a ha (by linarith)
  refine ⟨min (e₁ / 5) (min (e₂ / 5) c₁₀'), min (min (x₁ / 5) x₁) (min (min x₂ (min x₃ x₄) / C₂₄)
    (min x₃ x₄)), by positivity, (min_le_left _ _).trans (by linarith),
    (min_le_right _ _).trans (min_le_right _ _), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa R ε rd V F Z hZ hrd hrdε hF hsm hδ' hs 𝔠 h𝔠 hreal B' hB' hfar
  have hε := hZ.pos
  simp only [le_min_iff] at hsm hδ' hs
  obtain ⟨⟨hsm₁, -⟩, hsm₂, -⟩ := hsm
  obtain ⟨-, -, hs₃, hs₄⟩ := hs
  rw [le_div_iff₀ hC₂₄'] at hsm₂
  have hsm₂' : C₂₄ * (C.M : ℝ) ^ 7 * ε ≤ min x₂ (min x₃ x₄) := by
    calc _ = (C.M : ℝ) ^ 7 * ε * C₂₄ := by ring
      _ ≤ _ := hsm₂
  simp only [le_min_iff] at hsm₂'
  obtain ⟨hsm₂, hsm₃, hsm₄⟩ := hsm₂'
  have hZ' := hZ.mono ((min_le_right (e₁ / 5) (min (e₂ / 5) c₁₀')).trans (min_le_right _ _))
  have hZ₂ := hZ.mono ((min_le_right (e₁ / 5) (min (e₂ / 5) c₁₀')).trans (min_le_left _ _))
  have hZ₁ := hZ.mono (min_le_left (e₁ / 5) (min (e₂ / 5) c₁₀'))
  have hKK (K' : ℝ) (h₁ : 1 ≤ K') (h₂ : K' ≤ max K₃ K₄) :
      labelMoveSize C P.toOperationParams K' C₂₄ rd ≤
        labelMoveSize C P.toOperationParams (max K₃ K₄) C₂₄ rd := by
    unfold labelMoveSize
    gcongr
  -- the derivative in the direction `0`
  rcases eq_or_ne B' 0 with rfl | hB₀
  · rw [show ((0 : hX.BoxCoordinates hL hG), (0 : ℓ.ComplexStageCoordinates P.toOperationParams X
      hG)) = 0 from rfl, map_zero, norm_zero]
    positivity
  have hm : 0 < ‖B'‖ := norm_pos_iff.2 hB₀
  -- the gauge field `V' = e^{i𝔠}V` and the data `W` of the last stage
  obtain ⟨V', hV', hplaq, -, href⟩ := Hmove hL h𝔫 h𝔱 hX hε (hZ₂.pow_sixteen.trans (by linarith))
    (hZ₂.pow_five.trans (by linarith)) hsm₂ hZ.plaqSmallOn R (h𝔠.le.trans hrdε) hreal
  have hF' : hX.IsRealFields hL 𝔫 (5 * ε) V' F 0 (fun _ _ ↦ 0) := { hF with plaqSmallOn := hplaq }
  obtain ⟨W, hW, hWa, Hfirst⟩ := Hfirst h𝔫 h𝔱 hPa (ε := 5 * ε) (by linarith)
    (by linarith [hZ₁.pow_sixteen]) (by linarith [hZ₁.pow_five]) (by linarith) hδ'.1.2 R hF'
  replace hW : W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V (𝔠.move V) 0
      F.toComplex := by
    rw [hW]
    exact congrArg₂ (hX.lastStageData hL 𝔫 · · 0 F.toComplex) hV' href.symm
  have hWm : IsMinimal 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 P.depth)
      (ℓ.componentSupport X) 𝔫.cubeTest.hG 𝔫.cubeTest.a₀v W
      (SupportField.restrict _ ((hX.localMinimiser hL 𝔫 P.depth W).extend 1)) := by
    have H₀ := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
    have h2a : 2 * a ≤ K.a₁v := by nlinarith
    rw [SupportField.restrict_extend]
    exact H₀.minimalOrbit.isMinimal_of_isCritical H₀.two_mul_L_le H₀.containsLayerBlocks
      (by linarith) (h2a.trans h𝔫.a₁v_eq.ge) hWa
      (Label.IsSmallOld.isCritical_localMinimiser h𝔫 h2a hWa).1
  -- the field `β = B'` on the bonds
  obtain ⟨β, hβ⟩ : ∃ β, β = hX.boxLieField hL 𝔫.cubeTest.hG B'.toField := ⟨_, rfl⟩
  have hB'n i (hi : i ≤ C.k) b (hb : b ∈ hX.boxBonds hL i hi) : ‖B'.toField i b‖ ≤ ‖B'‖ := by
    rw [Label.IsSmallOld.BoxCoordinates.toField, dite_eq_left hi]
    exact (norm_le_pi_norm _ b).trans ((norm_extendLieC_le _).trans (norm_le_pi_norm B' _))
  have hβm (i b) : ‖LieSpace.val (β i b)‖ ≤ ‖B'‖ := by
    rw [hβ]
    exact hX.norm_val_boxLieField_le hL hm.le
      (fun i hi b hb ↦ ⟨hB' i hi b hb, hB'n i hi b hb⟩) i b
  have hβfar i (hi : i ≤ C.k) b (h : LieSpace.val (β i b) ≠ 0) : b ∈ hX.boxBonds hL i hi ∧
      ∀ x ∈ ℓ.oldNbhd X (P.oldOrder n) 2, C.M * C.R (P.oldOrder n + 1) *
        C.L ^ (P.oldOrder n + 1) ≤ 2 * dinf x ((C.cells i hi).centre b.2) := by
    have hb : b ∈ hX.boxBonds hL i hi := by_contra fun hb ↦ h (by
      rw [hβ, hX.boxLieField_of_notMem hL hb, map_zero])
    rw [hβ, hX.val_boxLieField hL hb (hB' i hi b hb)] at h
    exact ⟨hb, hfar i hi b hb h⟩
  refine le_of_eq_of_le ?_ (Hfirst hm hβm hβfar)
  -- the derivative is the first order at `W`
  congr 1
  have hdiff : DifferentiableAt ℂ (fun x ↦ hX.lumpedAction hL 𝔫 Z V
      (ℓ.pairReference P X 𝔫 K Kd R c₉ B₈ ε V) F.toComplex 1 (𝔠, x)) 0 := by
    have h₀ : (𝔠, (0 : hX.OrderCoordinates hL hG)) ∈ Metric.ball 0 rd ×ˢ Metric.ball 0 rd :=
      ⟨mem_ball_zero_iff.2 h𝔠, Metric.mem_ball_self hrd⟩
    exact (Han hL h𝔫 h𝔱 hX hrd hrdε hZ'.pow_sixteen hZ'.pow_five hsm₄
      ((hKK _ hK₄ (le_max_right _ _)).trans hs₄) hZ.plaqSmallOn hZ.data_eq hZ.coord_eq
      hZ.isRegularCentre 1 _ h₀).differentiableAt.comp _ (differentiableAt_const _ |>.prodMk
        differentiableAt_id)
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ p ∈ plaquettesIn (ℓ.componentSupport X),
      |(1 : Site C.size × Fin 4 × Fin 4 → ℝ) p| * (C.spacing 0 / C.spacing
        ((hX.stageLocalSeq hL 𝔫 P.depth).plaqMinLayer p)) ^ 4 := ⟨_, rfl⟩
  have hreg₁ : Cr * (2 * a) ≤ K.a₁v := by linarith
  have hWv := hWa.mono ((le_mul_of_one_le_left (by linarith) hCr).trans hreg₁)
  have hval {D : hX.BoxCoordinates hL hG} (hD : ‖D‖ ≤ rd)
      (hD' : ∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, D.toField i b ∈ G.lie) :=
    Hlump h𝔫 h𝔱 hZ' hrd hrdε hsm₃ ((hKK _ hK₃ (le_max_left _ _)).trans hs₃) h𝔠.le hW hD hD'
  refine fderiv_apply_eq_of_norm_sub_le hdiff (A := C₅ * ‖B'‖ ^ 2 * A)
    (t₀ := min rd (2 * a) / ‖B'‖) (by positivity) fun t ht ht' ↦ ?_
  rw [lt_div_iff₀ hm, lt_min_iff] at ht'
  obtain ⟨hreg, hexp⟩ := Hbase C hL 𝔫 h𝔫 n ℓ P X hX (2 * a) (by linarith) (by linarith) W _ hWa hWm
    (t • β) (t * ‖B'‖) (by positivity) ht'.2 fun i b ↦ by
      rw [Pi.smul_apply, Pi.smul_apply, map_smul, norm_smul, Real.norm_of_nonneg ht.le]
      exact mul_le_mul_of_nonneg_left (hβm i b) ht.le
  obtain ⟨-, hexp⟩ := hexp 1
  have htB : ((t : ℂ) • ((B', 0) : hX.OrderCoordinates hL hG)) = ((t : ℂ) • B', 0) := by
    rw [Prod.smul_mk, smul_zero]
  have hsmul (s : ℝ) := hX.boxLieField_smul hL (hG := 𝔫.cubeTest.hG) hB' s
  have h₀ : Data.expMul 𝔫.cubeTest.hG
      (hX.boxLieField hL 𝔫.cubeTest.hG (0 : hX.BoxCoordinates hL hG).toField) W = W := by
    have := hsmul 0
    rw [Complex.ofReal_zero, zero_smul, zero_smul] at this
    rw [this, Data.expMul_zero]
  have hreal₀ i (hi : i ≤ C.k) b (_ : b ∈ hX.boxBonds hL i hi) :
      (0 : hX.BoxCoordinates hL hG).toField i b ∈ G.lie := by
    have := Label.IsSmallOld.BoxCoordinates.toField_smul 0 B' i
    rw [zero_smul, zero_smul] at this
    rw [this]
    exact G.zero_mem_lie
  have hv₀ := hval (D := 0) (by rw [norm_zero]; exact hrd.le) hreal₀ (h₀.symm ▸ hWv) 1
  have hreal' i (hi : i ≤ C.k) b (hb : b ∈ hX.boxBonds hL i hi) :
      ((t : ℂ) • B').toField i b ∈ G.lie := by
    rw [Label.IsSmallOld.BoxCoordinates.toField_smul, Pi.smul_apply]
    exact G.smul_mem_lie (hB' i hi b hb) t
  have hv := hval (D := (t : ℂ) • B') (by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.le]
      exact ht'.1.le) hreal' (by
      rw [hsmul, ← hβ]
      exact hreg.mono hreg₁) 1
  rw [h₀] at hv₀
  rw [hsmul, ← hβ] at hv
  have hrow : (hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG (t • β) =
      (t : ℂ) • (hX.stageLocalSeq hL 𝔫 P.depth).lieRows 𝔫.cubeTest.hG β := by
    rw [map_smul, Complex.coe_smul]
  rw [hrow] at hexp
  -- the plaquettes off the support cancel, as `B'` does not enter the data of the layer zero
  have hsub := Label.IsSmallOld.plaquetteActionOn_localMinimiser_sub_eq h𝔫 hX hL ha₁v.le le_rfl hWv
    (hreg.mono hreg₁) (funext₂ fun μ x ↦ by
      have h₁ := hX.isActive.one_le_oldOrder
      have hβ₀ : LieSpace.val ((t • β) 0 (μ, x.cast C.cellNum_zero.symm)) = 0 := by
        by_contra h
        rw [Pi.smul_apply, Pi.smul_apply, map_smul] at h
        have := hX.oldOrder_le_of_mem_boxBonds hL
          (hβfar 0 (Nat.zero_le _) _ (right_ne_zero_of_smul h)).1
        omega
      rw [Data.background_apply, Data.background_apply, Data.expMul_apply,
        LieSpace.val_injective (hβ₀.trans (map_zero _).symm)]
      simp) (Z.field P.depth) 1
  rw [← hsub] at hexp
  replace hexp := (congrArg norm (congrArg₂ (· - ·) (congrArg₂ (· - ·) hv hv₀)
    (DomainSeq.actionFirstOrder_smul 1 (t : ℂ) _).symm)).trans_le hexp
  rw [zero_add, smul_eq_mul, htB]
  refine hexp.trans_eq ?_
  rw [hA]
  ring

end CoreLean.WilsonLoop
