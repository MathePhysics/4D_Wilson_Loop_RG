module

public import CoreLean.WilsonLoop.Core.WilsonCentreNewBackground

/-!
# The centres of the Wilson tail exist at the new background

The conditions `Label.AreSmallOld.IsWilsonTailCentreAt` of `lem:component-hypotheses`(ii) (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) on the centres of the body of a treated component hold at
the new background, for the chain of `prop:chain-real` and centres of the label and of the box as in
`lem:wilson-configurations`, for small numbers.

## Main definitions and statements

* `MinimiserConstants.IsWilsonTailCentreConstants`: the property of the numbers.
* `HasSupportMovedMinimiser.exists_isWilsonTailCentreConstants`: the numbers exist.

## References

* Core, `lem:component-hypotheses`(ii), `lem:wilson-configurations`, `lem:label-data-real`,
  `prop:chain-real`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

open Label Label.RChoice in
/-- **The numbers of the centres of the Wilson tail at the new background** (Core,
`lem:component-hypotheses`(ii), `lem:wilson-configurations`, `prop:chain-real`), for the numbers `K`
of `thm:minimiser`, `Kd` of `thm:background-field`, `M_c = L^{eMc}` and `c₉`, `B₈` of
`prop:free-data`: numbers `δ`, `a_⋆`, `c₁₀'` and `c_X` with the following property.

Let `𝒵` be a centre of the body at the new background `U = U_n` in a treated component `X`, with the
number `ε_⋆` of the chain, and let the box of `X` be formed at a field `Vt` which is `M^n(U)` on the
bonds in `X` with no end in the box.  Suppose that

* the fields of the term in `X` satisfy the hypotheses of `lem:label-data-real` with a bound `ε` of
  the plaquettes of `M^n(U)`, with `M^{16}ε ≤ 5c₁₀'`, `M^5R_nε ≤ 5c₁₀'` and
  `Label.labelDataSize … ≤ c_X`;
* the data of the third link of `𝒵` are regular on `𝖻_X ∩ W⁺` with `ε_⋆ ≥ 0`,
  `C'_dε_⋆ ≤ a^v_1`;
* at the chain of `𝒵` the hypotheses of `prop:first-configuration` and
  `prop:second-configuration` on the reference field hold with `t ≤ ϑ₁` and `t_Λ ≥ 0`, and the
  numbers of the centres are at most `aᵥ`.

Then there is a centre `𝒵'` of the body with the same chain, whose box is formed at `M^n(U)` with
`ε`, which satisfies the conditions `Label.AreSmallOld.IsWilsonTailCentreAt` on the centres.  In the
use `ε = ĝ_n^{1/2}`, while `Vt` and the box of `𝒵` are formed with `5ε_n`. -/
def MinimiserConstants.IsWilsonTailCentreConstants {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L)
    (hr : G.IsLogRadius r) (hG : G.LieInput) (Kd : BackgroundFieldNumbers) (eMc : ℕ)
    (c₉ B₈ δ a c₁₀' cX : ℝ) : Prop :=
  ∀ {C : CubeSystem} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G},
    𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
    ∀ {n : ℕ} {ℓ : Label C n} {P : ROperationParams} {ρ : ℓ.RChoice}
      {hρ : ρ.TreatsSmallOld P.toOperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
      (hX : X ∈ ρ.treated), P.aStar = a → ∀ {ε : ℝ}, 0 < ε →
    (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
    labelDataSize C P n δ ε ≤ cX →
    ∀ {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)}
      {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G} {εs ε' : ℝ}
      {Va W₀ V₀ : Data G C.toScales} {VΛ Vn : GField G (C.cellNum n)} {U : GField G C.size}
      {𝒵 : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG},
    IsNewBackgroundBodyCentre hρ hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z Kd εs ε' Va W₀ V₀ VΛ Vn U X
      𝒵 →
    ∀ {B₃ ϑ εp εb α : ℝ} {Vt : GField G (C.cellNum n)},
    (hρ X hX).IsBoxAt hL 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) B₃ ϑ εp εb α (z X) Vt →
    (∀ b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X),
      Data.averages 𝔫.cubeTest.hr U n b.1 b.2 = Vt b.1 b.2 ∧
        C.complexAverages U.toConfig n b.1 b.2 = Vt.toConfig b.1 b.2) →
    ∀ {f : Finset (C.pi n ℓ.ord_le).Idx → ComponentFields C n P.toOperationParams G},
    f X = (hρ X hX).newBackgroundFields hL 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) V₀ U →
    (hρ X hX).IsRealFields hL 𝔫 ε (Data.averages 𝔫.cubeTest.hr U n) (f X).old (f X).box
      ((hρ X hX).labelCoordinates hL 𝔫 V₀) →
    0 ≤ εs → Kd.Cd' * εs ≤ K.a₁v →
    IsRegularData 𝔫.cubeTest.hr (ℓ.labelSeqOn 𝔫.toBoundaryParams (ℓ.bodyDomain X 0))
      (ℓ.bodyDomain X 0 ∩ ℓ.supportPlus)
      (ℓ.thirdLink P.toOperationParams ρ.treated 𝔫.toBoundaryParams (ℓ.bodyDomain X 0)
        𝒵.chain).data εs →
    ∀ {ν : FlowNumbers} {ϑ₁ aᵥ t tΛ : ℝ} {Zr Zr₂ : MinimiserCentre G C.toScales},
    hρ.IsFirstCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 2) z Zr 𝒵.chain t →
    hρ.IsSecondCentre hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) ν (ℓ.bodyCubes X 1) z Zr₂ 𝒵.chain t tΛ →
    𝒵.chain.HasSmallNumbers Zr ν.a₀v aᵥ → t ≤ ϑ₁ → 0 ≤ tΛ →
    ∃ 𝒵' : ℓ.BodyCentre P.toOperationParams G 𝔫.cubeTest.hG, 𝒵'.chain = 𝒵.chain ∧
      hρ.IsWilsonTailCentreAt hL 𝔫 R hX 𝒵' f K Kd ν c₉ B₈ ϑ₁ aᵥ ε εs t tΛ Zr Zr₂ U

open Label Label.RChoice in
/-- **The centres of the Wilson tail exist at the new background** (Core,
`lem:component-hypotheses`(ii), `lem:wilson-configurations`, `prop:chain-real`): there are
`a₀, δ > 0`, and for every `a_⋆ ≤ a₀` numbers `0 < c₁₀' ≤ c₁₀` and `c_X > 0` with the property
`MinimiserConstants.IsWilsonTailCentreConstants`. -/
theorem HasSupportMovedMinimiser.exists_isWilsonTailCentreConstants {r : ℝ} {L : ℕ} (hL28 : 28 ≤ L)
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}
    (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Kd' : BackgroundFieldNumbers}
    {Q : LocalisedBackgroundConstants} (hQ : K.TwoMinimisersComparison hr hG eMc Kd' Q) :
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ → ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧
      c₁₀' ≤ c₁₀ ∧ 0 < cX ∧ K.IsWilsonTailCentreConstants hr hG Kd eMc c₉ B₈ δ a c₁₀' cX := by
  obtain ⟨a₀, δ, ha₀, hδ, H⟩ := hS.exists_isWilsonCentreAt hK hMc hc hb hQ
  obtain ⟨c₂, hc₂, hc₂le, Hbox⟩ := hS.exists_isBoxPairCentreAt_isBoxGaugeAt hL28 hK hMc hc hb
  refine ⟨a₀, δ, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁, cX, hc₁, -, hcX, H⟩ := H a ha haa
  refine ⟨min c₁ c₂, cX, lt_min hc₁ hc₂, (min_le_right _ _).trans hc₂le, hcX, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P ρ hρ X hX hPa ε hε h16 h5 hsize R z εs ε' Va W₀ V₀ VΛ Vn U 𝒵 H𝒵 B₃ ϑ εp
    εb α Vt HB hV f hf hF hεs hεs' hreg ν ϑ₁ aᵥ t tΛ Zr Zr₂ h₁ h₂ hsmall ht htΛ
  have hle₁ : 5 * min c₁ c₂ ≤ 5 * c₁ := by linarith [min_le_left c₁ c₂]
  have hle₂ : 5 * min c₁ c₂ ≤ 5 * c₂ := by linarith [min_le_right c₁ c₂]
  obtain ⟨𝒵', hchain, H'⟩ := H h𝔫 h𝔱 (h𝒳 := hρ) (hX := hX) hPa hε (h16.trans hle₁) (h5.trans hle₁)
    hsize (by rw [hf, IsSmallOld.starForms_newBackgroundFields]) hF R 𝒵
  -- the two boxes
  obtain ⟨tr, htr⟩ := h𝔫.exists_ofRetained_eq h𝔱.usesAxialOrMeanTransports
  obtain ⟨hz', hu'⟩ := Hbox C 𝔫 h𝔫.toUsesMinimiserConstants h𝔫.eMc_le_eM₂ tr htr.symm n ℓ P X
    (hρ X hX) ε hε (h16.trans hle₂) (h5.trans hle₂) _ hF.plaqSmallOn (R X)
  rw [← H'.label.box_eq] at hz' hu'
  have hz : ℓ.AreBoxCentres P X 𝔫 (R X) (c₉ * (C.M : ℝ)⁻¹ ^ 10) (z X) (𝒵'.box X) :=
    HB.areBoxCentres hz' hu' fun b hb ↦ by rw [H'.label.box_eq]; exact (hV b hb).1
  have hV₁ (b) (hb : b ∈ C.outerBonds n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)
      (ℓ.treatedBox P.toOperationParams X)) :
      Data.averages 𝔫.cubeTest.hr U n b.1 b.2 = (z X).outer b.1 b.2 :=
    (hV b hb).1.trans (HB.outer_eq hb).symm
  have hpart := H𝒵.isWilsonPartCentreAt hX hf H' hchain hz hV₁ (fun b hb ↦ (hV b hb).2.trans
    (congrArg ((↑) : G.carrier → (Matrix (Fin N) (Fin N) ℂ)ˣ) (HB.outer_eq hb)).symm) hreg
  have hchainAt := H𝒵.chainAt_newBackgroundFields hchain (f := f X) (by rw [hf]; rfl)
  have hcoord : (𝒵'.label X).coord = (hρ X hX).labelCoordinates hL 𝔫 V₀ := by
    have h := H'.label.coord_eq
    rw [hf, IsSmallOld.starForms_newBackgroundFields] at h
    funext m hm
    exact lieForm_injective _ _ (congrFun₂ h m hm)
  rw [← H𝒵.chain.base_eq] at hV₁
  exact ⟨𝒵', hchain,
    { isWilsonPartCentreAt := hpart
      isRealFields := hcoord ▸ hF
      star_nonneg := hεs
      star_le := hεs'
      t_le := ht
      tΛ_nonneg := htΛ
      isFirstCentre := hchainAt ▸ h₁.of_areBoxCentres hX (by norm_num) hz hV₁
      isSecondCentre := hchainAt ▸ h₂.of_areBoxCentres hX (by norm_num) hz hV₁
      hasSmallNumbers := hchainAt ▸ hsmall }⟩

end CoreLean.WilsonLoop
