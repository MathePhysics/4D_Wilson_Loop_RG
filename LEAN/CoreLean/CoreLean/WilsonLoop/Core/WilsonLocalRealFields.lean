module

public import CoreLean.WilsonLoop.Core.ActionOffSupport
public import CoreLean.WilsonLoop.Core.LabelActionStages
public import CoreLean.WilsonLoop.Core.OldRegionStages
public import CoreLean.WilsonLoop.Core.WilsonLastStage
public import CoreLean.WilsonLoop.Core.WilsonTailAtMinimisers
public import CoreLean.WilsonLoop.Core.WilsonTermsExists

/-!
# The local Wilson part at the real fields of a component

"The local part" in the proof of `prop:lumped-real` (Core, `BALABAN_CORE.tex`) for the configurations `c^{(0)}_X`, `U^r_0` of the real fields of a component (`Label.IsSmallOld.IsRealFields`): the inputs of the steps (1) to (6) of
`Label.IsSmallOld.re_localWilsonPartInner_le` are the theorems on the stages, on the old region, on the Wilson terms, and on the last stage near the complement of `X`.

* `Label.IsSmallOld.re_action_le_of_hasOldRegionForm`: step (1) on all the plaquettes of `X`.
* `HasSupportMovedMinimiser.exists_re_localWilsonPartInner_le`: the bound.
-/

@[expose] public section

open Finset

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Blocks SupportField _root_.CoreLean.GaugeGroup

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

omit [CompactSpace G.carrier] in
/-- The action of a field on the support, continued by any field, is the action of the support. -/
theorem re_plaquetteActionOn_one_extend {m : ℕ} [NeZero m] {W : Finset (Site m)} (B : GField G m) (U : SupportField G W) : (plaquetteActionOn W 1 (U.extend B).toConfig).re = U.action := by
  rw [action_congr B]
  simp only [plaquetteActionOn, Pi.one_apply, Complex.ofReal_one, one_mul, Complex.re_sum]

omit [CompactSpace G.carrier] in
/-- **Step (1) on the plaquettes of `X`** (Core, the proof of `prop:lumped-real`, "The local part", (1)): two fields on `X ∩ W⁺`, continued by `B`, which both have the form of `eq:old-region-field` for one field, are equal at the bonds of `X` with no end in `Ω₁`,
so that an inequality of their actions on `X ∩ W⁺` holds for all the plaquettes in `X`. -/
theorem Label.IsSmallOld.re_action_le_of_hasOldRegionForm {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X) {U U' : SupportField G (ℓ.componentSupport X)} {B V : GField G C.size} {α ω : ℝ}
    (hU : ℓ.HasOldRegionForm P X (U.extend B) V α ω) (hU' : ℓ.HasOldRegionForm P X (U'.extend B) V α ω) (h : U'.action ≤ U.action) :
    (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1 (U'.extend B).toConfig).re ≤ (plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) 1 (U.extend B).toConfig).re := by
  have key := ℓ.hasCollar_supportPlus.plaquetteActionOn_sub_eq (X := (C.pi n ℓ.ord_le).unionSites X) 1 (U := (U.extend B).toConfig) (U' := (U'.extend B).toConfig) fun b hb h₀ h₁ ↦ by
    obtain ⟨hb₀, hb₁⟩ := mem_bondsIn.1 hb
    have k₀ := hX.sdiff_Ω_one_subset_oldNbhd 1 (mem_sdiff.2 ⟨hb₀, h₀⟩)
    have k₁ := hX.sdiff_Ω_one_subset_oldNbhd 1 (mem_sdiff.2 ⟨hb₁, h₁⟩)
    exact congrArg Subtype.val ((hU.2 b.1 b.2 k₀ k₁ h₀ h₁).trans (hU'.2 b.1 b.2 k₀ k₁ h₀ h₁).symm)
  replace key := congrArg Complex.re key
  change _ = (plaquetteActionOn (ℓ.componentSupport X) 1 (U.extend B).toConfig - plaquetteActionOn (ℓ.componentSupport X) 1 (U'.extend B).toConfig).re at key
  rw [Complex.sub_re, Complex.sub_re, re_plaquetteActionOn_one_extend, re_plaquetteActionOn_one_extend] at key
  linarith only [key, h]

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

/-- **The local part at real fields** (Core, the proof of `prop:lumped-real`, "The local part"): under the hypotheses of `lem:label-data-real` for the averages `V`, the fields `F`, `B'`, `B`, and with plaquettes of `c^{(0)}_X` of at most `t (a₀/a_j)²` on `χ_in` outside `W_h`,
`W^loc_X ≤ -A(g''⁻² χ_{W_h}, U_{h,1/2}(F)) + ω' + 2 g_n⁻² ω'_1 + η_W(ε) + ω_5 + 3 (N + 1) β 𝒩_𝖻 t²`, where `ω'`, `ω'_1` are the numbers of `lem:old-region-configuration` for the weights `g''⁻²` and `1`, `η_W` is the number of `prop:wilson-terms`, and `ω_5 = A g_n⁻² (L M R_n)⁴ a_⋆² e^{-δ₂ M R_n/8}`. -/
theorem HasSupportMovedMinimiser.exists_re_localWilsonPartInner_le [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd) {Q' : ComparisonConstants} (hQ' : Q'.ComparesAt hG hr L K.eM₁ K.R₂) :
    ∃ (Cs C₁ Cw cs : ℝ) (eMc₀ : ℕ), 1 ≤ Cs ∧ 0 ≤ C₁ ∧ 1 ≤ Cw ∧ 0 < cs ∧ ∀ ⦃eMc : ℕ⦄ ⦃c₉ B₈ c₁₀ C₁₄ : ℝ⦄ ⦃Q : LocalisedBackgroundConstants⦄, eMc₀ ≤ eMc → L * K.R₂ * K.M₁ ≤ L ^ eMc →
      K.IsFreeDataConstants hr hG eMc c₉ B₈ → K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → K.TwoMinimisersComparison hr hG eMc Kd Q → summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc → 32 * Real.log L ≤ 27 * Q.δ₂ * (L : ℝ) ^ eMc →
    ∃ a₀ δ C₀ C₂ c A : ℝ, 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ 0 ≤ C₂ ∧ 0 < c ∧ 0 ≤ A ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G), 𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a → K.IsWilsonTailNumbers Q Kd C eMc 𝔫.cubeTest.M₁ Cw cs a 0 →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' → Label.labelDataSize C P n δ ε ≤ cX →
      ∀ {φ : ℕ → Site C.size → ℝ} {s : StepNumbers} {D : ThresholdData} {β : ℝ}, ℓ.Separated → ℓ.AreCutoffs φ → s.IsAdmissible D C → 𝔫.g = s.g → (∀ i, P.oldOrder n ≤ i → i ≤ n → |(s.g (i - 1) ^ 2)⁻¹ - (s.g i ^ 2)⁻¹| ≤ β) →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (F : Data G C.toScales) (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ) (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG), hX.IsRealFields hL 𝔫 ε V F B' B →
      ∃ W : Data G C.toScales, W.toComplex = hX.lastStageDataAt hL 𝔫 K Kd c₉ B₈ ε R V V.toConfig B' F.toComplex ∧
        ∀ (j : Site C.size → ℕ) (t : ℝ),
          (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X), p.1 ∉ ℓ.oldNbhd X (P.oldOrder n) 0 → ℓ.wilsonInnerWeight X p ≠ 0 →
            (plaqDev ((hX.realLabelConfig hL 𝔫 W B 0).extend F.background) p : ℝ) ≤ t * (C.spacing 0 / C.spacing (j p.1)) ^ 2) →
          let ωo := C₁ * Label.oldRegionDeviation C P n K.B₃ Cs C₀ ε * Real.exp (-(Q'.δ₂ / 2 * (L * C.M * C.R (P.oldOrder n + 1))))
          (ℓ.localWilsonPartInner X 𝔫.g φ ((hX.realLabelConfig hL 𝔫 W B 0).extend F.background).toConfig ((ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1).toConfig).re ≤
            -(weightedAction ((ℓ.oldNbhd X (P.oldOrder n) 0 : Set (Site C.size)).indicator (invCouplingSq 𝔫.g φ n)) ((ℓ.boxHalfMinimiser P X 𝔫 F).extend F.background).toConfig).re +
              360 * (Label.treatedCouplingConst C.L * P.depth * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ωo * (Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * P.aStar)) + 20 * ωo) +
              2 * ((𝔫.g n ^ 2)⁻¹ * (360 * (16 * 100 ^ 4 * (C.L : ℝ) ^ 8 * (C.L * C.M * C.R (P.oldOrder n + 1) : ℝ) ^ 4) * ωo * (Real.sqrt N * ((L : ℝ) ^ 2 * (K.B₃ * P.aStar)) + 20 * ωo))) +
              wilsonTermsBound C P n C₂ c (𝔫.g n) ε +
              A * (𝔫.g n ^ 2)⁻¹ * (C.L * C.M * C.R n) ^ 4 * P.aStar ^ 2 * Real.exp (-(Q.δ₂ * C.M * C.R n / 8)) +
              3 * (P.depth + 1) * β * ℓ.wilsonCount P.toOperationParams X j * t ^ 2 := by
  obtain ⟨Cs, C₁, eMc₀, hCs, hC₁, Hold⟩ := hS.exists_oldRegionAction_realLabelConfig hL28 hK hQ'
  obtain ⟨Cw, hCw, cs, hcs, Hlast⟩ := K.exists_abs_lastStage_sub_le hr hG
  obtain ⟨c₂, hc₂, Hstage⟩ := Label.IsSmallOld.exists_action_realLabelConfig_le (G := G) hr L
  refine ⟨Cs, C₁, Cw, cs, eMc₀, hCs, hC₁, hCw, hcs, fun eMc c₉ B₈ c₁₀ C₁₄ Q heMc hMc hc hb hQ hsum hδL ↦ ?_⟩
  obtain ⟨a₁, δ₁, C₀, ha₁, hδ₁, hC₀, Hold⟩ := Hold heMc hMc hc hb hQ
  obtain ⟨a₂, δ₂, C₂, c, Cα, ha₂, hδ₂, hC₂, hcp, -, Hterms⟩ := hS.exists_wilsonTerms hK hMc hc hb hQ hsum
  obtain ⟨a₃, δ₃, ha₃, hδ₃, Hreg⟩ := hS.exists_isRegularData_realLabelData hK hMc hc hb hQ
  obtain ⟨A, hA, Hlast⟩ := Hlast Q
  have hB₃ := K.B₃_pos
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hav := K.a₀v_pos
  have ha₁v := K.a₁v_pos
  refine ⟨min (min a₁ (min a₂ a₃)) (min (K.a₁v / 2) (min (c₂ / (2 * K.B₃)) (K.a₀v / (2 * (L ^ 3 * K.B₃))))), min δ₁ (min δ₂ δ₃), C₀, C₂, c, A, by positivity, by positivity, hC₀, hC₂, hcp, hA, fun a ha haa ↦ ?_⟩
  simp only [le_min_iff] at haa
  obtain ⟨⟨haa₁, haa₂, haa₃⟩, haa₄, haa₅, haa₆⟩ := haa
  rw [le_div_iff₀ (by positivity)] at haa₅ haa₆
  obtain ⟨e₁, x₁, he₁, he₁', hx₁, Hold⟩ := Hold a ha haa₁
  obtain ⟨e₂, x₂, he₂, -, hx₂, Hterms⟩ := Hterms a ha haa₂
  obtain ⟨e₃, x₃, he₃, -, hx₃, Hreg⟩ := Hreg a ha haa₃
  obtain ⟨e₄, Dp, he₄, -, Hplaq⟩ := hb.exists_small hc.one_le (by positivity : 0 < 2 * a)
  refine ⟨min (min e₁ e₂) (min e₃ e₄), min (min x₁ x₂) (min x₃ c₂), by positivity, (min_le_left _ _).trans ((min_le_left _ _).trans he₁'), by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa hnum ε hε h16 h5 hsize φ s D β hsep hφ hs hg hβ R V F B' B hF
  obtain rfl := h𝔫.r_eq
  obtain ⟨m, hm⟩ : ∃ m, m = min (min e₁ e₂) (min e₃ e₄) := ⟨_, rfl⟩
  have hm' := hm.le
  rw [← hm] at h16 h5
  simp only [le_min_iff] at hm' hsize
  obtain ⟨⟨hm₁, hm₂⟩, hm₃, hm₄⟩ := hm'
  obtain ⟨⟨hs₁, hs₂⟩, hs₃, hs₄⟩ := hsize
  have anti {δ' : ℝ} (h : min δ₁ (min δ₂ δ₃) ≤ δ') : Label.labelDataSize C P n δ' ε ≤ Label.labelDataSize C P n (min δ₁ (min δ₂ δ₃)) ε := Label.labelDataSize_antitone h
  obtain ⟨W, hW, Hold⟩ := Hold C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) ((anti (min_le_left _ _)).trans hs₁) R V F B' B hF
  obtain ⟨W₂, W₀, hW₂, -, Hterms⟩ := Hterms C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) ((anti ((min_le_right _ _).trans (min_le_left _ _))).trans hs₂) R V F B' B hF
  obtain ⟨W₃, hW₃, Hreg⟩ := Hreg C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) ((anti ((min_le_right _ _).trans (min_le_right _ _))).trans hs₃) R V F B' B hF
  obtain rfl := Data.toComplex_injective (hW₂.trans hW.symm)
  obtain rfl := Data.toComplex_injective (hW₃.trans hW.symm)
  obtain ⟨εp, εb, α, hprop, hεp, -⟩ := Hplaq C h𝔫.L_eq h𝔫.eMc_le_mT h𝔫.eMc_le_eM₂ 𝔫.𝔱 n ℓ P.toOperationParams X hX ε hε (h16.trans (by linarith)) (h5.trans (by linarith)) V hF.plaqSmallOn
  refine ⟨W₃, hW, fun j t ht ↦ ?_⟩
  have hdepth : P.oldOrder n + P.depth = n := Nat.sub_add_cancel hX.isActive.depth_lt.le
  obtain ⟨hform₀, hact₀⟩ := Hold 0 (by omega)
  obtain ⟨hformN, hactN⟩ := Hold P.depth hdepth.le
  obtain ⟨-, -, hδj⟩ := Label.le_of_labelDataSize_le hε.le hs₄
  -- step (1)
  have h₁ := hX.re_action_le_of_hasOldRegionForm hform₀ hformN (Hstage h𝔫 hX hL (by positivity) (by linarith) (by linarith)
    (by rw [h𝔫.L_eq, h𝔫.a₀v_eq]; linarith) (hPa ▸ Hreg) (fun m hm ↦ (hF.norm_coord_le m hm).trans (hδj _ (Nat.le_add_right _ _) hm)) (Nat.zero_le _) hdepth.le)
  -- step (4)
  have h₄ := Hterms ((hX.realLabelConfig hL 𝔫 W₀ B P.depth).extend 1) (restrict_extend _ _)
  replace h₄ := (abs_le.1 h₄.2.2).2
  have hshell (E : GField G C.size) : plaquetteActionOn ((C.pi n ℓ.ord_le).unionSites X) (ℓ.boxShellActionWeight P.toOperationParams X) ((hX.realLabelConfig hL 𝔫 W₃ B P.depth).extend E).toConfig =
      plaquetteActionOn (ℓ.componentSupport X) (ℓ.boxShellActionWeight P.toOperationParams X) ((hX.realLabelConfig hL 𝔫 W₃ B P.depth).extend 1).toConfig := by
    rw [hX.plaquetteActionOn_boxShellActionWeight_eq]
    refine plaquetteActionOn_eq_of_eqOnBondsIn_gauge (u := 1) ?_
    rw [Config.gauge_one]
    exact fun b hb ↦ congrArg Subtype.val (SupportField.extend_congr _ _ _ hb)
  -- step (5)
  obtain ⟨τ, hτ⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  have hbg : IsRegularData 𝔫.cubeTest.hr (𝔫.cubeTest.freeSeq n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) ((C.pi n ℓ.ord_le).unionSites X)
      (cubeData C 𝔫.cubeTest.hr n ℓ.ord_le (ℓ.boxBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V)) (2 * a) := by
    refine CubeTestParams.isRegularData_cubeData_freeSeq (ε := 2 * a) _ ?_ (by positivity) ((CubeGrid.isUnion_unionSites X).of_dvd (C.cells_side_dvd_pi ℓ.ord_le))
    rw [Label.boxBackgroundAt, h𝔫.cubeTest_eq]
    exact (hprop.plaqSmallOn _ _).mono hεp
  have hW₃' : hX.realLabelData hL 𝔫 W₃ B P.depth = W₃ := hX.realLabelData_of_not_lt hL 𝔫 (by omega)
  have hregN := hPa ▸ Hreg P.depth hdepth.le
  have hUN := (h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth).toMinimiserUniquenessHyp.isMinimal_and_isAxialGaugeOn hτ.symm (hregN.mono (by rw [h𝔫.a₁v_eq]; linarith)) (F := (hX.realLabelConfig hL 𝔫 W₃ B P.depth).extend F.background)
    ((restrict_extend _ _).trans ((h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth).toMinimiserUniquenessHyp.measurableAxialMinimiser_eq 𝔫.𝔱 ▸ rfl))
  have hU₀ := (h𝔫.minimiserHyp_freeSeq ℓ.ord_le (CubeGrid.isUnion_unionSites X)).toMinimiserUniquenessHyp.isMinimal_and_isAxialGaugeOn hτ.symm (hbg.mono (by rw [h𝔫.a₁v_eq]; linarith)) (F := (ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1)
    (restrict_extend _ _)
  rw [hW₃'] at hUN hregN
  obtain ⟨τ₁, hax₁⟩ := hUN.2
  obtain ⟨τ₂, hax₂⟩ := hU₀.2
  have h₅ := Hlast 𝔫 h𝔫 hQ le_rfl hnum (by rw [h𝔫.L_eq]; exact hδL) hX hL (fun i hi b hb hbX hbI ↦ (hX.lastStageData_eq_cubeData hL 𝔫 le_rfl hW (U := ℓ.boxBackgroundAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V)
    (fun b hb ↦ congrArg Subtype.val (CubeTestParams.boxBackground_mem_extensions b (Scales.mem_outerBonds.1 hb).2).symm) hb hbX hbI).symm) hregN hbg hUN.1 hU₀.1 hax₁ hax₂ (𝔫.g n)
  have h₂ := hact₀.one
  have h₂' := hactN.one
  have h₆ := hact₀.coupling hsep hφ hs
  rw [← hg] at hβ h₆
  have hfinal := hX.re_localWilsonPartInner_le hsep hφ hβ j (U₀ := (ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V).extend 1) ht h₁ h₂ h₂' (η := wilsonTermsBound C P n C₂ c (𝔫.g n) ε) ?_ h₅ h₆
  · rw [add_zero, ← hPa] at hfinal
    exact hfinal
  · rw [hshell]
    rw [hshell, inv_pow] at h₄
    refine le_trans (le_add_of_nonneg_right ?_) h₄
    refine mul_nonneg (by positivity) (sum_nonneg fun p _ ↦ mul_nonneg Label.boxShellActionWeight_mem_Icc.1 (sq_nonneg _))

end CoreLean.WilsonLoop

end
