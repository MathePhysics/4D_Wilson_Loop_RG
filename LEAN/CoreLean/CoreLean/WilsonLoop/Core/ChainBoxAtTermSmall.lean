module

public import CoreLean.WilsonLoop.Core.TermReducedIntegrand
public import CoreLean.WilsonLoop.Core.BoxDenominatorRegime
public import CoreLean.WilsonLoop.Core.ChainBoxAtTerm
public import CoreLean.WilsonLoop.Core.TermDataRegular

/-!
# The boxes of the treated components at the fields of a term, for small couplings

The proof of `prop:chain-regular` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, "The four sets
of data") cites `prop:box-background`(i) and `prop:box-pair` in every treated component, at the
fields at which the function under the operation does not vanish.  This file proves their hypotheses
there, for admissible systems with small couplings, and gives the four sets of data the constant
`2 a_⋆`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isBoxAt`: a small and old component has a box
  (`Label.IsSmallOld.IsBoxAt`) at every field at which its tests do not vanish.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isInGaugeOfBoxes`: for small couplings the
  data of the label at which `Π^Θ_X` and the tests do not vanish are brought into the gauge of the
  boxes, with the constant `2 a_⋆`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_isInGaugeOfBoxes_rDecompositionTerm`: the
  same at the fields at which the integrand of `τ_{t,𝒳}` does not vanish.

## Implementation notes

* **The numbers.**  The extension `V^e` of the field into the box has plaquettes up to `5 ε_n`
  (`prop:box-background`(i)), so `prop:box-pair` is used at `5 ε_n` and its bound is
  `ϑ = 5 C₂₄ M⁷ ε_n`.
* **The two tests.**  The proposition asks that `χ_{n,Λ}` and the test function of the cubes of
  `𝗌_n` in `X ∩ Ω_n^{∼4}` do not vanish.  The first is a factor of `Π^Θ_X`.  The second is not: it
  is one of the tests which the term has from the step (`lem:box-tests`, `CoreTerm.HasBoxTests`),
  and a hypothesis of the theorem for the label.

## References

* Core, `prop:chain-regular` (its proof), `prop:box-background`(i), `prop:box-pair`,
  `lem:box-tests`, `lem:term-data`, `lem:last-tests-conditions`, `def:admissible`.
-/

@[expose] public section

open Filter Finset Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The numbers -/

/-- The size conditions of `prop:box-background` for a larger `c₁₀`. -/
theorem ParameterSystem.IsBoxSmall.mono {S : ParameterSystem} {c c' : ℝ} {n : ℕ}
    (h : S.IsBoxSmall c n) (hc : c ≤ c') : S.IsBoxSmall c' n where
  seven_le_R := h.seven_le_R
  pow_sixteen_mul_ε_le := h.pow_sixteen_mul_ε_le.trans hc
  pow_five_mul_R_mul_ε_le := h.pow_five_mul_R_mul_ε_le.trans hc

/-- **The numbers of the boxes are small for small couplings** (Core, `lem:last-tests-conditions`):
the size conditions of `prop:box-background`(i) hold with `c > 0`, and `A ε_n ≤ b` for numbers `A`
and `b > 0`, at every order of every admissible system with a last coupling of at most `γ₀`, which
depends on `L`, `M`, the constants `a` and these numbers only. -/
theorem AdmissibleConstants.exists_isBoxSmall_and_mul_le (a : AdmissibleConstants) (L M : ℕ)
    {c b : ℝ} (hc : 0 < c) (A : ℝ) (hb : 0 < b) :
    ∃ γ₀ > (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ → S.L = L → S.M = M →
      ĝ S.k ≤ γ₀ → ∀ n ≤ S.k, S.IsBoxSmall c n ∧ A * S.ε n ≤ b := by
  obtain ⟨γ₁, hγ₁, H₁⟩ := a.exists_box_smallness L M hc
  obtain ⟨γ₂, hγ₂, H₂⟩ := a.exists_mul_ε_le A hb
  exact ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, fun S ĝ hS hL hM hγ n hn ↦
    ⟨H₁ hS hL hM (hγ.trans (min_le_left _ _)) n hn, H₂ hS (hγ.trans (min_le_right _ _)) n hn⟩⟩

/-! ### The box of a component -/

/-- **A small and old component has a box at the fields at which its tests do not vanish** (Core,
`prop:box-background`(i), `prop:box-pair`): at numbers `K` of `thm:minimiser` and `Kd` of
`lem:support-moved-minimiser`, numbers `c₉`, `B₈` of `prop:free-data` and `c₁₀`, `C₁₄` of
`prop:box-general`(i), there are `c > 0` and `C₂₄ ≥ 1` such that in the setting of
`prop:box-denominator` (`Label.DenominatorHyp`), with the size conditions of `prop:box-background`
at `c` and `5 C₂₄ M⁷ ε_n ≤ c`, there is a field `V^e` with plaquettes of at most `5 ε_n` in `X`,
such that for every isometry `Label.boxPairCentreAt` at `V^e` is a centre of the box
(`Label.IsSmallOld.IsBoxAt`) with `ϑ = 5 C₂₄ M⁷ ε_n` and with the bounds `5 B₈ M⁶ ε_n`,
`C₁₄ M⁷ ε_n` and `5 B₃ B₈ M⁶ ε_n` of `prop:box-background`(i).  Its outer field `V^e` is `V` off the
box. -/
theorem HasSupportMovedMinimiser.exists_isBoxAt {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {L : ℕ} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG)
    {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {c₉ B₈ c₁₀ C₁₄ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ c C₂₄ : ℝ, 0 < c ∧ 1 ≤ C₂₄ ∧ ∀ {a : AdmissibleConstants} {γ₀ : ℝ} {S : ParameterSystem}
      {ĝ : ℕ → ℝ} {𝔫 : StageNumbers S.toCubeSystem G} {n : ℕ} {ℓ : Label S.toCubeSystem n}
      {P : ROperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx} {V : GField G (S.cellNum n)}
      (h : ℓ.DenominatorHyp K hr hG eMc a γ₀ S ĝ 𝔫 P X V) (hL : 28 ≤ S.L)
      {t : RetainedGauge.TransportRule}, 𝔫.𝔱 = TransportRule.ofRetained S.toScales hr hG t →
      S.IsBoxSmall c n → 5 * C₂₄ * (S.M : ℝ) ^ 7 * S.ε n ≤ c →
      ∃ Ve : GField G (S.cellNum n),
        S.PlaqSmallOn n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X) (5 * S.ε n) Ve ∧
        ∀ R : SignedPerm (Fin 4), h.isSmallOld.IsBoxAt hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) K.B₃
          (5 * C₂₄ * (S.M : ℝ) ^ 7 * S.ε n) (5 * B₈ * (S.M : ℝ) ^ 6 * S.ε n)
          (C₁₄ * (S.M : ℝ) ^ 7 * S.ε n) (5 * K.B₃ * B₈ * (S.M : ℝ) ^ 6 * S.ε n)
          (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ (5 * S.ε n) Ve) V := by
  obtain ⟨c₁, hc₁, hc₁', H₁⟩ := hS.exists_isBoxPairCentreAt hL28 hK hMc hc hb
  obtain ⟨c₂, c₁₄, C₂₄, hc₂, -, hc₁₄, hC₂₄, H₂⟩ := hS.exists_boxPairProperty hL28 hK hMc hc hb
  obtain ⟨c₃, hc₃, H₃⟩ := Label.IsSmallOld.BoxPairProperty.exists_isBoxGaugeAt hG L
  have hB₆ := Kd.B₆_nonneg
  have hr₀ := hr.pos
  refine ⟨min (min c₁ c₂) (min c₁₄ (min r (c₃ / (Kd.B₆ + 1)))), C₂₄, by positivity, hC₂₄, ?_⟩
  intro a γ₀ S ĝ 𝔫 n ℓ P X V h hL t ht hsm hsm'
  have hε := S.ε_pos n ℓ.ord_le
  have hS' := h.minimiserSetting
  have hu := hS'.toUsesMinimiserConstants
  have hs₁ : S.IsBoxSmall c₁ n := hsm.mono ((min_le_left _ _).trans (min_le_left _ _))
  have hs₂ : S.IsBoxSmall c₂ n := hsm.mono ((min_le_left _ _).trans (min_le_right _ _))
  have hϑ : C₂₄ * (S.M : ℝ) ^ 7 * (5 * S.ε n) = 5 * C₂₄ * (S.M : ℝ) ^ 7 * S.ε n := by ring
  have h₁₄ : C₂₄ * (S.M : ℝ) ^ 7 * (5 * S.ε n) ≤ c₁₄ :=
    hϑ.trans_le (hsm'.trans ((min_le_right _ _).trans (min_le_left _ _)))
  -- the conditions of the two theorems at `5 ε_n`
  have h16 {c : ℝ} (h : S.IsBoxSmall c n) : (S.M : ℝ) ^ 16 * (5 * S.ε n) ≤ 5 * c := by
    linarith [h.pow_sixteen_mul_ε_le]
  have h5 {c : ℝ} (h : S.IsBoxSmall c n) : (S.M : ℝ) ^ 5 * S.R n * (5 * S.ε n) ≤ 5 * c := by
    linarith [h.pow_five_mul_R_mul_ε_le]
  obtain ⟨⟨Ve, he, hVe⟩, hbg⟩ := h.box_background_of_isBoxSmall hb (hs₁.mono hc₁')
  refine ⟨Ve, hVe, fun R ↦ ?_⟩
  obtain ⟨hz, hzG⟩ := H₁ S.toCubeSystem 𝔫 hu hS'.eMc_le_eM₂ t ht n ℓ P X h.isSmallOld (5 * S.ε n)
    (by positivity) (h16 hs₁) (h5 hs₁) Ve hVe R
  have hpair {W : GField G (S.cellNum n)} (hW : Ve ∈ GField.extensions (ℓ.treatedBoxBonds P X) W) :=
    H₂.boxPairProperty_of_mem_extensions hL hu hS'.eMc_le_eM₂ ht h.isSmallOld (ε := 5 * S.ε n)
      (by positivity) (h16 hs₂) (h5 hs₂) h₁₄ hW hVe R
  obtain ⟨hsr, hs₃⟩ := le_min_iff.1 (hsm'.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hout := hpair (GField.self_mem_extensions _ Ve)
  rw [hϑ] at hout
  rw [le_div_iff₀ (by positivity)] at hs₃
  exact {
    isBoxPairCentreAt := hz
    isBoxGaugeAt := H₃ hS'.L_eq hz hout hB₆ (by rw [hu.cubeTest_eq]; exact hsr) (by
      have : 0 ≤ 5 * C₂₄ * (S.M : ℝ) ^ 7 * S.ε n := by positivity
      change Kd.B₆ * _ ≤ c₃
      nlinarith)
    isMoveGaugeReal := hzG
    outer_mem := he
    boxPairProperty_outer := hout
    boxPairProperty := hϑ ▸ hpair he
    boxBackgroundProperty := hbg }

/-! ### All treated components, for small couplings -/

open Label Label.RChoice

/-- **The data of a term in the gauge of the boxes, for small couplings** (Core, the proof of
`prop:chain-regular`, "The four sets of data").  At numbers `K`, `Kd`, `c₉`, `B₈`, `c₁₀` and `C₁₄`
as in `HasSupportMovedMinimiser.exists_isBoxAt` there is `C₂₄ ≥ 1`, and for the constants `a` of an
admissible system, `M` and `a_⋆ > 0` there is `γ₀ > 0`, such that for every admissible system with
couplings of at most `γ₀`, and numbers of the stages in the setting of `eq:preparatory-field`
(`IsStageSetting`), the following holds.

Let `V` be a field of the label such that `V''` is regular with `2 a_⋆` for the old sequence on `W⁺`
(`lem:term-data`), and let `Vt` be a field of `T^{(n)}` equal to `V^{(N)}` on the bonds in every
treated component with no end in its box.  Let `Π^Θ_X` not vanish at `V`, nor the test function of
the cubes in `X ∩ Ω_n^{∼4}` at `Vt`.  Then every treated component has a centre `z X` of its box,
for its isometry `R X`, and there is a gauge transformation `v`, such that

* `v` brings `V` into the gauge of the boxes and does not change `Π^Θ_X`
  (`Label.RChoice.IsGaugeOfBoxes`);
* `V^v` is in this gauge: its data `V''` and `D_h` are regular with `2 a_⋆`, and the box of every
  component at `Vt` has the bounds of `prop:box-pair` with `5 C₂₄ M⁷ ε_n`, and those of
  `prop:box-background`(i) (`Label.RChoice.IsInGaugeOfBoxes`);

and the bound `5 B₈ M⁶ ε_n` of the plaquettes of `V^r_Λ` is at most `2 a_⋆`, so that `𝖵^Λ` is
regular with `2 a_⋆` as well (`IsInGaugeOfBoxes.isRegularData_chainBoxData`).

`γ₀` depends on `M` and `a_⋆`, which the Core fixes before the couplings (`sec:constants`). -/
theorem HasSupportMovedMinimiser.exists_isInGaugeOfBoxes {r : ℝ} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {L : ℕ} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {c₉ B₈ c₁₀ C₁₄ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ C₂₄ : ℝ, 1 ≤ C₂₄ ∧ ∀ (a : AdmissibleConstants) (M : ℕ) {aStar : ℝ}, 0 < aStar →
      ∃ γ₀ > (0 : ℝ), ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ} {𝔫 : StageNumbers S.toCubeSystem G}
        {n : ℕ} {ℓ : Label S.toCubeSystem n} {P : ROperationParams} {ρ : ℓ.RChoice}
        (hρ : ρ.TreatsSmallOld P.toOperationParams) (hL : 28 ≤ S.L),
      DenominatorNumbers K hr hG eMc a γ₀ S ĝ 𝔫 n → S.M = M → P.aStar = aStar →
      ∀ {c : ℝ}, K.IsStageFieldConstant hr hG c → K.IsStageSetting hr hG eMc c 𝔫 P n →
      𝔫.ε (P.oldOrder n) ≠ ⊤ →
      ∀ (R : Finset (S.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) {V : Data G S.toScales}
        {Vt : GField G (S.cellNum n)}
        {Θ : Finset (S.pi n ℓ.ord_le).Idx → (j : ℕ) → Form1 N (S.cellNum j)},
      IsRegularData 𝔫.cubeTest.hr (AreSmallOld.chainOldSeq hρ hL) ℓ.supportPlus
        (ℓ.chainOldData P.toOperationParams ρ.treated 𝔫.cubeTest.hr V) (2 * aStar) →
      (∀ X ∈ ρ.treated, ∀ b ∈ S.outerBonds n ℓ.ord_le ((S.pi n ℓ.ord_le).unionSites X)
        (ℓ.treatedBox P.toOperationParams X), Vt b.1 b.2 =
          ℓ.stageData P.toOperationParams X 𝔫.cubeTest.hr V P.depth n b.1 b.2) →
      (∀ X (hX : X ∈ ρ.treated), (hρ X hX).operationGaugeProduct hL 𝔫 (R X)
        (c₉ * (S.M : ℝ)⁻¹ ^ 10) V (Θ X) ≠ 0) →
      (∀ X ∈ ρ.treated, 𝔫.cubeTest.testProduct n ℓ.ord_le 𝔫.κs (𝔫.ε n)
        ((S.pi n ℓ.ord_le).unionSites X ∩ (S.r n ℓ.ord_le).unionSites
          (Cubes.enlargeIter 4 ((S.r n ℓ.ord_le).inner (ℓ.Ω n)))) Vt ≠ 0) →
      5 * B₈ * (S.M : ℝ) ^ 6 * S.ε n ≤ 2 * aStar ∧
      ∃ (z : Finset (S.pi n ℓ.ord_le).Idx → BoxPairCentre S.toCubeSystem n G)
        (v : Site S.size → G.carrier),
        IsGaugeOfBoxes hρ hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) z V Θ v ∧
        IsInGaugeOfBoxes hρ hL 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) K.B₃
          (5 * C₂₄ * (S.M : ℝ) ^ 7 * S.ε n) (5 * B₈ * (S.M : ℝ) ^ 6 * S.ε n)
          (C₁₄ * (S.M : ℝ) ^ 7 * S.ε n) (5 * K.B₃ * B₈ * (S.M : ℝ) ^ 6 * S.ε n) z Vt
          (V.gauge v) (2 * aStar) := by
  obtain ⟨c₁, C₂₄, hc₁, hC₂₄, H₁⟩ := hS.exists_isBoxAt hL28 hK hMc hc hb
  refine ⟨C₂₄, hC₂₄, fun a M aStar ha ↦ ?_⟩
  obtain ⟨γ₁, hγ₁, G₁⟩ := a.exists_isBoxSmall_and_mul_le L M hc₁ (5 * C₂₄ * (M : ℝ) ^ 7)
    (b := c₁) hc₁
  obtain ⟨γ₂, hγ₂, G₂⟩ := a.exists_isBoxSmall_and_mul_le L M hc₁ (5 * B₈ * (M : ℝ) ^ 6)
    (b := 2 * aStar) (by positivity)
  refine ⟨min γ₁ γ₂, lt_min hγ₁ hγ₂, ?_⟩
  rintro S ĝ 𝔫 n ℓ P ρ hρ hL hN rfl rfl c hcs hset hε R V Vt Θ hV hVt hΘ htest
  have hSL := hN.minimiserSetting.L_eq
  obtain ⟨hsm, hϑ⟩ := G₁ hN.isAdmissible hSL rfl (hN.ref_le.trans (min_le_left _ _)) n ℓ.ord_le
  obtain ⟨-, hεp⟩ := G₂ hN.isAdmissible hSL rfl (hN.ref_le.trans (min_le_right _ _)) n ℓ.ord_le
  refine ⟨hεp, ?_⟩
  have hbox (X) (hX : X ∈ ρ.treated) : ℓ.DenominatorHyp K hr hG eMc a _ S ĝ 𝔫 P X Vt :=
    { hN with
      isSmallOld := hρ X hX
      boxTestFactorAt_ne_zero := by
        rw [boxTestFactorAt_congr_of_notMem (hρ X hX) fun b hbX hb ↦
          hVt X hX b (Scales.mem_outerBonds.2 ⟨hbX, hb⟩)]
        exact IsSmallOld.boxTestFactor_ne_zero_of_boxFactor_ne_zero
          (IsSmallOld.boxFactor_ne_zero_of_operationProduct_ne_zero (hΘ X hX))
      testProduct_ne_zero := htest X hX }
  choose! Ve _ hz using fun X (hX : X ∈ ρ.treated) ↦
    H₁ (hbox X hX) hL hset.transport_eq_ofRetained_mean hsm hϑ
  exact ⟨_, RChoice.exists_isInGaugeOfBoxes hcs hset hε (fun X hX ↦ hz X hX (R X)) (by linarith)
    hVt hΘ hV⟩

/-! ### At the fields of a term -/

/-- **The tests of a term in the box of a component** (Core, `lem:box-tests`): where the integrand
does not vanish, neither does the test function of the cubes in `X ∩ Ω_n^{∼4}` at the block field,
the second test of `prop:box-background` (`Label.IsBoxTested`). -/
theorem CoreTerm.HasBoxTests.testProduct_ne_zero {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n}
    {c : DensityConstants C G} {P : OperationParams} (h : t.HasBoxTests c P) {x : t.Field}
    (hx : t.integrand x ≠ 0) {X : Finset (C.pi n t.label.ord_le).Idx}
    (hX : t.label.IsSmallOld P X) :
    c.cubeTest.testProduct n t.label.ord_le c.κs (c.ε n)
      ((C.pi n t.label.ord_le).unionSites X ∩ (C.r n t.label.ord_le).unionSites
        (Cubes.enlargeIter 4 ((C.r n t.label.ord_le).inner (t.label.Ω n)))) (t.toBlock x) ≠ 0 := by
  have key := c.historyTests.regionTest_ne_zero_of_inner_subset
    (CubeGrid.inner_mono hX.inter_enlargeIter_Ω_subset) (fun _ _ _ _ ↦ rfl) (h x hx X hX)
  rwa [HistoryTests.regionTest_of_ne_zero _ (Nat.ne_zero_of_lt hX.oldOrder_lt)] at key

/-- **The data of a term in the gauge of the boxes, at the fields of `τ_{t,𝒳}`** (Core, the proof of
`prop:chain-regular`, "The four sets of data"): `HasSupportMovedMinimiser.exists_isInGaugeOfBoxes`
at the data, the block field and the outer variables of a term `t`, for the components `𝒳` treated
by a choice `ρ`, at every field at which the integrand of `τ_{t,𝒳}` does not vanish.

The term has the properties of the terms of a density before the operation: its integrand is carried
by the history set (`CoreTerm.HasHistorySupport`), its data are regular with a constant `δ ≤ 2 a_⋆`
(`CoreTerm.DataRegular`, by `prop:history-regular`(i)), it has the tests of `lem:box-tests`
(`CoreTerm.HasBoxTests`), and its block field is that of the last stage (`CoreTerm.HasStageField`,
by `CoreTerm.HasAveragedData.hasStageField`). -/
theorem HasSupportMovedMinimiser.exists_isInGaugeOfBoxes_rDecompositionTerm {r : ℝ}
    {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} (hL28 : 28 ≤ L) {K : MinimiserConstants G r L}
    (hK : K.IsMinimalOrbit hr hG) {Kd : BackgroundFieldNumbers}
    (hS : HasSupportMovedMinimiser K hr hG Kd) {eMc : ℕ} (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc)
    {c₉ B₈ c₁₀ C₁₄ : ℝ} (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) :
    ∃ C₂₄ : ℝ, 1 ≤ C₂₄ ∧ ∀ (a : AdmissibleConstants) (M : ℕ) {aStar : ℝ}, 0 < aStar →
      ∃ γ₀ > (0 : ℝ), ∀ {S : ParameterSystem} {ĝ : ℕ → ℝ} {c : OperationConstants S.toCubeSystem G}
        {g : ℕ → ℝ} {n : ℕ} {t : CoreTerm S.toCubeSystem G n} {P : ROperationParams}
        {ρ : t.label.RChoice} (hρ : ρ.TreatsSmallOld P.toOperationParams) (hL : 28 ≤ S.L),
      DenominatorNumbers K hr hG eMc a γ₀ S ĝ (c.stageNumbers g) n → S.M = M → P.aStar = aStar →
      ∀ {c₀ : ℝ}, K.IsStageFieldConstant hr hG c₀ →
      K.IsStageSetting hr hG eMc c₀ (c.stageNumbers g) P n → c.ε (P.oldOrder n) ≠ ⊤ →
      t.HasHistorySupport c → ∀ {δ : ℝ}, t.DataRegular c δ → δ ≤ 2 * aStar →
      t.HasBoxTests c P.toOperationParams → t.HasStageField P (c.stageNumbers g) →
      ∀ {R : Finset (S.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)}
        {T : Finset (Finset (S.pi n t.label.ord_le).Idx)} {x : t.Field},
      (t.rDecompositionTerm P hL (c.stageNumbers g) R (c₉ * (S.M : ℝ)⁻¹ ^ 10) T
        ρ.treated).integrand x ≠ 0 →
      5 * B₈ * (S.M : ℝ) ^ 6 * S.ε n ≤ 2 * aStar ∧
      ∃ (z : Finset (S.pi n t.label.ord_le).Idx → BoxPairCentre S.toCubeSystem n G)
        (v : Site S.size → G.carrier),
        IsGaugeOfBoxes hρ hL (c.stageNumbers g) R (c₉ * (S.M : ℝ)⁻¹ ^ 10) z (t.data x)
          (fun _ ↦ t.outerVariables x) v ∧
        IsInGaugeOfBoxes hρ hL (c.stageNumbers g) R (c₉ * (S.M : ℝ)⁻¹ ^ 10) K.B₃
          (5 * C₂₄ * (S.M : ℝ) ^ 7 * S.ε n) (5 * B₈ * (S.M : ℝ) ^ 6 * S.ε n)
          (C₁₄ * (S.M : ℝ) ^ 7 * S.ε n) (5 * K.B₃ * B₈ * (S.M : ℝ) ^ 6 * S.ε n) z (t.toBlock x)
          ((t.data x).gauge v) (2 * aStar) := by
  obtain ⟨C₂₄, hC₂₄, H⟩ := hS.exists_isInGaugeOfBoxes hL28 hK hMc hc hb
  refine ⟨C₂₄, hC₂₄, fun a M aStar ha ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, H⟩ := H a M ha
  refine ⟨γ₀, hγ₀, ?_⟩
  rintro S ĝ c g n t P ρ hρ hL hN hM rfl c₀ hcs hset hε hhist δ hδ hδ' htests hfield R T x hx
  have hx' := hx
  rw [CoreTerm.integrand_rDecompositionTerm] at hx'
  have hΦ := left_ne_zero_of_mul hx'
  have hw := Complex.ofReal_ne_zero.1 (right_ne_zero_of_mul hx')
  refine H hρ hL hN hM rfl hcs hset hε R
    (CoreTerm.isRegularData_chainOldData_of_rDecompositionTerm hhist hδ hδ' hL hρ hx)
    (fun X hX b hb ↦ ?_) (fun X hX ↦ ?_) fun X hX ↦ htests.testProduct_ne_zero hΦ (hρ X hX)
  · obtain ⟨hbX, hbΛ⟩ := Scales.mem_outerBonds.1 hb
    exact (hfield x hΦ X (hρ X hX) b hbX hbΛ).symm
  · exact CoreTerm.operationGaugeProduct_ne_zero_of_operationGaugeFactor_ne_zero (hρ X hX)
      (t.operationGaugeFactor_ne_zero_of_rDecompositionWeight_ne_zero P hL _ hX hw)

end CoreLean.WilsonLoop
