module

public import CoreLean.WilsonLoop.Core.AwayFromOldPlaquettes
public import CoreLean.WilsonLoop.Core.BoxDensityCovariance
public import CoreLean.WilsonLoop.Core.BoxDenominatorRegime
public import CoreLean.WilsonLoop.Core.BoxPlaquettes
public import CoreLean.WilsonLoop.Core.LastStageReference

/-!
# The plaquettes of the base of the Wilson terms — `eq:wilson-base-plaquettes`

The Wilson terms of a treated component `X` (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`,
`prop:wilson-terms`) are expanded about the configuration `U_0` of the last stage with `0` in the
place of `B'`.  The step (2) of the proof compares `U_0` with the background `U^r_0` of the box
outside of `W_h^{∼2}`.  This file proves this comparison, for the general fields of the proposition:
a gauge field `V` with plaquettes of at most `ε` and fields with the bounds of
`lem:label-data-real`.

## Main definitions

* `CoreLean.WilsonLoop.LocalisedBackgroundConstants.lastStageComparisonBound`: the bound of the
  difference of the plaquettes, the second summand of `α_ζ`.

## Main statements

* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_lastStageReference_realLabelConfig`: the
  numbers of the comparison of the last stage with `U^♮_0`, for every `B'`, with a bound `δ` of
  `B'` which may be smaller than `δ'_n`.
* `CoreLean.WilsonLoop.HasSupportMovedMinimiser.exists_plaqDev_realLabelConfig_zero_le`:
  **`eq:wilson-base-plaquettes` and the comparison of the actions** at `B' = 0`.
* `CoreLean.WilsonLoop.Label.IsBoxTested.plaqDev_boxMinimiserAt_le`: `eq:box-background-plaquettes`
  for `U^r_0`, with the decay in the distance from the box.
* `CoreLean.WilsonLoop.Label.DenominatorHyp.plaqDev_boxMinimiserAt_le`: at a field of the label
  where the tests do not vanish, `|U^r_0(∂p) - 1| ≤ (3 + C₁₄ M⁶) ε_n (a₀/a_n)²`.

## Implementation notes

* **The first summand of `α_ζ`.**  The Core has `(3 + C₁₄ M⁶) ε_n`, from
  `eq:box-background-plaquettes`, whose hypotheses contain the tests `χ_{n,Λ}` and `χ_n`.  The
  general fields of `prop:wilson-terms` are not subject to these tests, and the summand is
  `B₃ B₈ M⁶ ε`, from `prop:box-general`(i) (`eq:box-background-class`).  Where the tests do not
  vanish, the Core's summand follows from the bound of the difference and
  `Label.DenominatorHyp.plaqDev_boxMinimiserAt_le`.
* **The second summand** is `LocalisedBackgroundConstants.lastStageComparisonBound`; the Core's
  `10 h_Y` is twice this.
* **`lem:label-data-real`(ii)** also bounds the plaquettes of `c^{(N)}_X` away from `W_h^{∼2}`, by a
  number with a multiple of `M⁷ ε` and one of `δ'_n`.  The step (5a) of the proof of
  `prop:wilson-terms` needs the power `M⁶ ε`, and the Core does not use the lemma here.

## References

* Core, `prop:wilson-terms`, `eq:wilson-base-plaquettes`, `prop:last-tests`, `lem:label-data-real`,
  `prop:box-background`(ii), `prop:box-general`.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-- **The comparison of the last stage with the background of the box at `B' = 0`** (Core,
`eq:wilson-base-plaquettes`, the second summand of `α_ζ`): the number
`60 C_c C_s b e^{-¼ δ₂ M R_h}`, with `b = B₃ a_⋆` and the old order `h` of the operation. -/
def LocalisedBackgroundConstants.lastStageComparisonBound (Q : LocalisedBackgroundConstants)
    (C : CubeSystem) (Cs b : ℝ) (h : ℕ) : ℝ :=
  60 * Q.Cc * Cs * b * Real.exp (-(Q.δ₂ / 4 * (C.M * C.R h)))

namespace Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G)

omit [NeZero N] in
/-- The configuration `c^{(N)}_X` of the last stage is the minimiser for the data `W`. -/
theorem realLabelConfig_depth (W : Data G C.toScales)
    (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG) :
    hX.realLabelConfig hL 𝔫 W B P.depth = hX.localMinimiser hL 𝔫 P.depth W := by
  rw [realLabelConfig, hX.realLabelData_of_not_lt hL 𝔫
    (Nat.sub_add_cancel hX.isActive.depth_lt.le).not_lt]

variable {hX hL 𝔫}

omit [NeZero N] in
/-- The bounds of `lem:label-data-real` hold with `0` in the place of `B'`. -/
theorem IsRealFields.box_zero {ε : ℝ} {V : GField G (C.cellNum n)} {F : Data G C.toScales}
    {B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ}
    {B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG}
    (h : hX.IsRealFields hL 𝔫 ε V F B' B) : hX.IsRealFields hL 𝔫 ε V F (fun _ _ ↦ 0) B :=
  { h with box := fun _ _ _ _ ↦ ⟨G.zero_mem_lie, by simpa using (P.δ'_pos n).le⟩ }

end Label.IsSmallOld

section Reference

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} {𝔫 : StageNumbers C G} {R : SignedPerm (Fin 4)} {s : ℝ}
  {V : GField G (C.cellNum n)} {F₀ : GField G C.size}

omit [NeZero N] in
/-- The plaquettes in `X` of `U^♮_0`, a gauge transform of `U^r_0`, have the norms of those of
`U^r_0`, for every continuation `F₀` of `U^r_0`. -/
theorem Label.plaqDev_boxReferenceField
    (hF₀ : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F₀ = ℓ.boxMinimiserAt P X 𝔫 R s V)
    {p : Site C.size × Fin 4 × Fin 4} (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X)) :
    plaqDev (ℓ.boxReferenceField P X 𝔫 R s V) p = plaqDev F₀ p := by
  rw [boxReferenceField, plaqDev_gauge, ← hF₀, SupportField.plaqDev_extend_congr 1 F₀ _ hp,
    SupportField.extend_restrict]

omit [NeZero N] in
/-- The action of `U^♮_0` with a weight on the plaquettes in `X` is that of `U^r_0`, for every
continuation `F₀` of `U^r_0`. -/
theorem Label.plaquetteAction_boxReferenceField
    (hF₀ : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F₀ = ℓ.boxMinimiserAt P X 𝔫 R s V)
    {ζ : Site C.size × Fin 4 × Fin 4 → ℝ}
    (hζ : ∀ p, ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ (C.pi n ℓ.ord_le).unionSites X → ζ p = 0) :
    plaquetteAction ζ (ℓ.boxReferenceField P X 𝔫 R s V).toConfig =
      plaquetteAction ζ F₀.toConfig := by
  rw [boxReferenceField, GField.toConfig_gauge, plaquetteAction_gauge]
  refine plaquetteAction_congr_of_eqOnBondsIn hζ fun b hb ↦ ?_
  have := SupportField.eqOnBondsIn_extend 1 F₀ (SupportField.restrict _ F₀) b hb
  rw [SupportField.extend_restrict, hF₀] at this
  exact this

end Reference

variable {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L}
  {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ}

/-- **The comparison away from the old region at the general fields** (Core, the proof of
`prop:last-tests`, "Away from the old region", with `lem:label-data-real`).  In the setting of
`HasSupportMovedMinimiser.exists_isTwoMinimisersSetting_realLabelConfig`, with numbers which are
small for `Q` of `lem:two-minimisers`(ii) as well: for every bound `δB ≤ δ'_n` of `B'`, the field
`U^♮_0` (`Label.boxReferenceField`) is a reference field for the data `W` of the last stage, with
the constants `α = B₃ B₈ M⁶ ε`, `a = 2 a_⋆` and `ϑ = C₀ M⁷ ε`, and these satisfy the smallness
conditions `MinimiserConstants.IsLastStageSmall` with `α' = 2 B₃ a_⋆`; and `2 ϑ ≤ C_s B₃ a_⋆`.  So
the conclusions of `Core/AwayFromOldPlaquettes.lean` hold, for `prop:last-tests` with `δB = δ'_n`
and for `prop:wilson-terms` with `δB = 0`. -/
theorem HasSupportMovedMinimiser.exists_lastStageReference_realLabelConfig
    [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG)
    (Pn : PropagatorNumbers L K.R₂) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Cs cs : ℝ}
    (hs : IsAxialStraightConstants hr hG Cs cs) (Q : LocalisedBackgroundConstants) :
    ∃ a₀ δ C₀ : ℝ, 0 < a₀ ∧ 0 < δ ∧ 0 ≤ C₀ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
        𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (V' : Data G C.toScales)
        (B' : ∀ i, Fin 4 × Site (C.cellNum i) → Matrix (Fin N) (Fin N) ℂ)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V V' B' B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageData hL 𝔫 V.toConfig
          (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig) B'
              V'.toComplex ∧
        ∀ δB : ℝ, 0 ≤ δB → δB ≤ P.δ' n →
          (∀ i (hi : i ≤ C.k), ∀ b ∈ hX.boxBonds hL i hi, ‖B' i b‖ ≤ δB) →
          hX.LastStageReference hL 𝔫 (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) (2 * P.aStar) δB
              (C₀ * ((C.M : ℝ) ^ 7 * ε)) B' W
              (ℓ.boxReferenceField P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V) ∧
            K.IsLastStageSmall Kd Q eMc Cs cs (2 * K.B₃ * P.aStar)
              (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε) (2 * P.aStar) δB (C₀ * ((C.M : ℝ) ^ 7 * ε)) ∧
            2 * (C₀ * ((C.M : ℝ) ^ 7 * ε)) ≤ Cs * (K.B₃ * P.aStar) := by
  obtain ⟨a₀, δ, C₀, ha₀, hδ, hC₀, H⟩ :=
    hS.exists_isTwoMinimisersSetting_realLabelConfig hL28 hK Pn hMc hc hb hs
  have hr₀ := hr.pos
  have hB₃ := K.B₃_pos
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hc.one_le
  have hCs : 0 < Cs := zero_lt_one.trans_le hs.one_le
  have hL₀ : 0 < L := by omega
  have hroom : 0 < 8 * Q.Cs * K.B₃ * Q.aCirc := by
    have := Q.Cs_pos; have := Q.aCirc_pos; positivity
  have ev (c : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ x in 𝓝[>] (0 : ℝ), c * x ≤ b :=
    nhdsWithin_le_nhds (eventually_const_mul_le_nhds_zero c hb)
  obtain ⟨a₁, ha₁, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
      (ev (2 * K.B₃) (twoMinimisersThreshold_pos (N := N))).and <|
      (ev ((L : ℝ) ^ 2 * (2 * K.B₃)) (regAvgSmallConst_pos (G := G) hr₀ hL₀)).and <|
      (ev (2 * ((L : ℝ) ^ 2 * (2 * K.B₃))) (K.εStar_pos Kd eMc)).and <|
      (ev 2 K.a₁v_pos).and <| (ev (2 * K.B₃) hs.pos).and <|
      (ev (8 * (Cs * K.B₃)) hr₀).and
      (ev (12 * (Cs * K.B₃)) hroom)).exists
  refine ⟨min a₀ a₁, δ, C₀, lt_min ha₀ ha₁, hδ, hC₀, fun a ha haa ↦ ?_⟩
  obtain ⟨haa₀, haa₁⟩ := le_min_iff.1 haa
  obtain ⟨c', cX, hc', hle, hcX, H⟩ := H a ha haa₀
  obtain ⟨c, hc₀, h₈, h₉⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <|
      (ev (5 * B₈) (by positivity : 0 < 2 * a)).and
      (ev (10 * C₀) (by positivity : 0 < Cs * (K.B₃ * a)))).exists
  refine ⟨min c' c, min cX (min (r / 4) (8 * Q.Cs * K.B₃ * Q.aCirc / 6)), lt_min hc' hc₀,
    (min_le_left _ _).trans hle, by positivity, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V V' B' B hreal
  obtain ⟨W, hW, -, Hr, -⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε
    (h16.trans (by linarith [min_le_left c' c])) (h5.trans (by linarith [min_le_left c' c]))
    (hsize.trans (min_le_left _ _)) R V V' B' B hreal
  refine ⟨W, hW, fun δB hδB hδB' hbox ↦ ?_⟩
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hsδ := (Label.le_of_labelDataSize_le hε.le hsize).2.1
  simp only [le_min_iff] at hsδ
  obtain ⟨-, hsδr, hsδq⟩ := hsδ
  have hpow {k : ℕ} (hk : k ≤ 16) : (C.M : ℝ) ^ k * ε ≤ 5 * c :=
    ((mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hk) hε.le).trans h16).trans
      (by linarith [min_le_right c' c])
  have hϑ : 2 * (C₀ * ((C.M : ℝ) ^ 7 * ε)) ≤ Cs * (K.B₃ * a) := by
    linarith [mul_le_mul_of_nonneg_left (hpow (k := 7) (by norm_num)) hC₀]
  have hα : K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε ≤ 2 * K.B₃ * a := by
    have := mul_le_mul_of_nonneg_left (hpow (k := 6) (by norm_num)) hB₈.le
    have := mul_le_mul_of_nonneg_left (this.trans (by linarith : B₈ * (5 * c) ≤ 2 * a)) hB₃.le
    linarith
  have mono {x b : ℝ} (hx : 0 ≤ x) (h : x * a₁ ≤ b) : x * a ≤ b :=
    (mul_le_mul_of_nonneg_left haa₁ hx).trans h
  have h₁ := mono (by positivity) h₁
  have h₂ := mono (by positivity) h₂
  have h₃ := mono (by positivity) h₃
  have h₄ := mono (by positivity) h₄
  have h₅ := mono (by positivity) h₅
  have h₆ := mono (by positivity) h₆
  have h₇ := mono (by positivity) h₇
  refine ⟨Hr.of_box_le hδB hbox, ?_, hPa ▸ hϑ⟩
  rw [hPa]
  exact
    { isOperationClass :=
        { nonneg := by positivity
          le_twoMinimisersThreshold := h₁
          le_regAvgSmallConst := by linarith
          le_εStar := by linarith }
      α_le := hα
      B₃_mul_le := by linarith
      a_le := h₄
      B₃_mul_le_cs := by linarith
      deviation_le := by linarith
      room := by linarith }

/-- **The base of the Wilson terms against the background of the box, `eq:wilson-base-plaquettes`**
(Core, the proof of `prop:wilson-terms`, step (2)), for the general fields of the proposition.  Let
`F₀` continue `U^r_0` and let `F` continue the configuration `U_0 = c^{(N)}_X` of the last stage at
the fields with `0` in the place of `B'`.  With
`η = LocalisedBackgroundConstants.lastStageComparisonBound`, that is
`η = 60 C_c C_s B₃ a_⋆ e^{-¼ δ₂ M R_h}`:

* for a plaquette `p` of `X^{∼-1}` with a corner outside `W_h^{∼2}` and its corners in `Ω^X_j`,
  `j ≤ n`, `| |U_0(∂p) - 1| - |U^r_0(∂p) - 1| | ≤ η (a₀/a_j)²`, and
  `|U_0(∂p) - 1| ≤ (B₃ B₈ M⁶ ε + η) (a₀/a_j)²`;
* for a set `Π` of such plaquettes, a weight `ζ` and indices `j(p)`,
  `|A(ζ χ_Π, U_0) - A(ζ χ_Π, U^r_0)| ≤ 2 B₃ a_⋆ η ∑_{p ∈ Π} |ζ(p)| (a₀/a_{j(p)})⁴`.

The numbers `C_c` and `δ₂` are those of `lem:two-minimisers`(ii), a hypothesis; the sum is the count
(0) of the Core's proof. -/
theorem HasSupportMovedMinimiser.exists_plaqDev_realLabelConfig_zero_le
    [ConnectedSpace G.carrier] (hL28 : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG)
    (Pn : PropagatorNumbers L K.R₂) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈)
    (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Cs cs : ℝ}
    (hs : IsAxialStraightConstants hr hG Cs cs) {Q : LocalisedBackgroundConstants}
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) :
    ∃ a₀ δ : ℝ, 0 < a₀ ∧ 0 < δ ∧ ∀ a : ℝ, 0 < a → a ≤ a₀ →
      ∃ c₁₀' cX : ℝ, 0 < c₁₀' ∧ c₁₀' ≤ c₁₀ ∧ 0 < cX ∧
      ∀ (C : CubeSystem) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G),
        𝔫.MinimiserSetting K hr hG eMc → 𝔫.UsesMeanTransports →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
        (hX : ℓ.IsSmallOld P.toOperationParams X), P.aStar = a →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ 5 * c₁₀' → (C.M : ℝ) ^ 5 * C.R n * ε ≤ 5 * c₁₀' →
      Label.labelDataSize C P n δ ε ≤ cX →
      ∀ (R : SignedPerm (Fin 4)) (V : GField G (C.cellNum n)) (V' : Data G C.toScales)
        (B : ℓ.StageCoordinates P.toOperationParams X 𝔫.cubeTest.hG),
      hX.IsRealFields hL 𝔫 ε V V' (fun _ _ ↦ 0) B →
      ∃ W : Data G C.toScales,
        W.toComplex = hX.lastStageData hL 𝔫 V.toConfig
          (ℓ.boxPairReferenceAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10)
            (ℓ.boxPairCentreAt P X 𝔫 R c₉ B₈ (Kd.trivialRadius K.a₁v) Kd.B₆ ε V) V.toConfig)
              (fun _ _ ↦ 0) V'.toComplex ∧
        ∀ F₀ F : GField G C.size,
          SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F₀ =
            ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V →
          SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F =
            hX.realLabelConfig hL 𝔫 W B P.depth →
          (∀ p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
            plaqCorners p.1 p.2.1 p.2.2 ⊆
              (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 1 →
            ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2 → ∀ j ≤ n,
            plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.stageLocalSeq hL 𝔫 P.depth).Ω j →
            |(plaqDev F p : ℝ) - plaqDev F₀ p| ≤
                Q.lastStageComparisonBound C Cs (K.B₃ * P.aStar) (P.oldOrder n) *
                  (C.spacing 0 / C.spacing j) ^ 2 ∧
              (plaqDev F p : ℝ) ≤ (K.B₃ * B₈ * (C.M : ℝ) ^ 6 * ε +
                  Q.lastStageComparisonBound C Cs (K.B₃ * P.aStar) (P.oldOrder n)) *
                (C.spacing 0 / C.spacing j) ^ 2) ∧
          ∀ Pl ⊆ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X),
            (∀ p ∈ Pl, plaqCorners p.1 p.2.1 p.2.2 ⊆
                (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 1 ∧
              ¬ plaqCorners p.1 p.2.1 p.2.2 ⊆ ℓ.oldNbhd X (P.oldOrder n) 2) →
            ∀ (ζ : Site C.size × Fin 4 × Fin 4 → ℝ) (j : Site C.size × Fin 4 × Fin 4 → ℕ),
            (∀ p ∈ Pl, j p ≤ n ∧
              plaqCorners p.1 p.2.1 p.2.2 ⊆ (hX.stageLocalSeq hL 𝔫 P.depth).Ω (j p)) →
            |(plaquetteAction (fun p ↦ if p ∈ Pl then ζ p else 0) F.toConfig).re -
                (plaquetteAction (fun p ↦ if p ∈ Pl then ζ p else 0) F₀.toConfig).re| ≤
              2 * K.B₃ * P.aStar *
                  Q.lastStageComparisonBound C Cs (K.B₃ * P.aStar) (P.oldOrder n) *
                ∑ p ∈ Pl, |ζ p| * (C.spacing 0 / C.spacing (j p)) ^ 4 := by
  obtain ⟨a₀, δ, C₀, ha₀, hδ, hC₀, H⟩ :=
    hS.exists_lastStageReference_realLabelConfig hL28 hK Pn hMc hc hb hs Q
  refine ⟨a₀, δ, ha₀, hδ, fun a ha haa ↦ ?_⟩
  obtain ⟨c₁₀', cX, hc₁₀', hle, hcX, H⟩ := H a ha haa
  refine ⟨c₁₀', cX, hc₁₀', hle, hcX, ?_⟩
  intro C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V V' B hreal
  obtain ⟨W, hW, H⟩ := H C hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hPa ε hε h16 h5 hsize R V V' _ B hreal
  refine ⟨W, hW, fun F₀ F hF₀ hF ↦ ?_⟩
  obtain ⟨h, hsm, hϑ⟩ := H 0 le_rfl (P.δ'_pos n).le fun _ _ _ _ ↦ norm_zero.le
  rw [hX.realLabelConfig_depth hL 𝔫] at hF
  have hCc := Q.Cc_nonneg
  have hη : 10 * Q.Cc * (0 + Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))) *
      (2 * (Cs * (K.B₃ * (2 * P.aStar)) + 0 + 2 * (C₀ * ((C.M : ℝ) ^ 7 * ε))))) ≤
        Q.lastStageComparisonBound C Cs (K.B₃ * P.aStar) (P.oldOrder n) := by
    have := mul_le_mul_of_nonneg_left hϑ (by positivity : 0 ≤ 20 * Q.Cc *
      Real.exp (-(Q.δ₂ / 4 * (C.M * C.R (P.oldOrder n)))))
    unfold LocalisedBackgroundConstants.lastStageComparisonBound
    linarith
  have hB₃ := K.B₃_pos
  have haS := P.aStar_pos
  refine ⟨fun p hp hpX hp₂ j hj hpj ↦ ⟨?_, ?_⟩, fun Pl hPl hPl' ζ j hj ↦ ?_⟩
  · rw [← Label.plaqDev_boxReferenceField hF₀ hp]
    exact (h.abs_plaqDev_sub_le h𝔫 h𝔱 hQ hs hsm hF hp hp₂ (hX.plaqCorners_subset_boxHoleSeq_Ω hL 𝔫
      (mem_plaquettesIn.1 hp).1.ne hpX hp₂ hj hpj)).trans (by gcongr)
  · refine (h.plaqDev_le h𝔫 h𝔱 hQ hs hsm hF hp hpX hp₂ hj hpj h.α_nonneg
      (h.plaqDev_reference_le hpX)).trans ?_
    gcongr
  · have key := h.abs_action_sub_le h𝔫 h𝔱 hQ hs hsm hF hPl (fun p hp ↦ (hPl' p hp).2) ζ
      (j := j) fun p hp ↦ hX.plaqCorners_subset_boxHoleSeq_Ω hL 𝔫
        (mem_plaquettesIn.1 (hPl hp)).1.ne (hPl' p hp).1 (hPl' p hp).2 (hj p hp).1 (hj p hp).2
    rw [Label.plaquetteAction_boxReferenceField hF₀ fun p hp ↦
      ite_eq_right fun h ↦ (hp (mem_plaquettesIn.1 (hPl h)).2).elim] at key
    refine key.trans ?_
    rw [mul_right_comm (10 * Q.Cc), mul_comm _ (2 * K.B₃ * P.aStar)]
    gcongr

/-- **`eq:box-background-plaquettes` for `U^r_0`** (Core, `prop:box-background`(ii)): at a field
`V_n` at which `χ_{n,Λ}` and the test function `χ_n` of the label do not vanish
(`Label.IsBoxTested`), for `κ_s ≤ ¼`, the plaquettes of `U^r_0` in `X^{∼-1}` are at most
`(5/2 + C₁₄ M⁶ e^{-½ δ₂ dist(p, Λ_X)/a_n}) ε_n (a₀/a_n)²`. -/
theorem Label.IsBoxTested.plaqDev_boxMinimiserAt_le {C : CubeSystem} {𝔫 : StageNumbers C G} {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    {V : GField G (C.cellNum n)} (h : ℓ.IsBoxTested P X 𝔫 V)
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hS : 𝔫.MinimiserSetting K hr hG eMc)
    (h𝔱 : 𝔫.UsesMeanTransports) {Q : LocalisedBackgroundConstants} {aStar : ℝ}
    (hb : K.IsBoxPlaquetteConstants hr hG Q eMc aStar c₉ c₁₀ C₁₄) (hκ₀ : 0 < 𝔫.κs)
    (hκ : 𝔫.κs ≤ 1 / 4) (hR : 7 ≤ C.R n) {ε : ℝ} (hε₀ : 0 < ε) (hε : 𝔫.ε n = ENNReal.ofReal ε)
    (h16 : (C.M : ℝ) ^ 16 * ε ≤ c₁₀) (h5 : (C.M : ℝ) ^ 5 * C.R n * ε ≤ c₁₀)
    (hexp : 10 * Q.Cc * Q.Cs * aStar * Real.exp (-(Q.δ₂ * C.M₂ * C.R n)) ≤ ε)
    (R : SignedPerm (Fin 4)) {F₀ : GField G C.size}
    (hF₀ : SupportField.restrict ((C.pi n ℓ.ord_le).unionSites X) F₀ =
      ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) V) {p : Site C.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn ((C.pi n ℓ.ord_le).unionSites X))
    (hpX : plaqCorners p.1 p.2.1 p.2.2 ⊆
      (C.r n ℓ.ord_le).shrinkSites ((C.pi n ℓ.ord_le).unionSites X) 1) :
    (plaqDev F₀ p : ℝ) ≤
      (5 / 2 + C₁₄ * (C.M : ℝ) ^ 6 * Real.exp (-(Q.δ₂ / 2 *
        ((plaqInfDinf p (ℓ.treatedBox P.toOperationParams X)).toNat / (C.L : ℝ) ^ n)))) * ε *
          (C.spacing 0 / C.spacing n) ^ 2 := by
  have h1 := h.boxTestFactorAt_ne_zero
  have h2 := h.testProduct_ne_zero
  have ht : 𝔫.𝔱 = TransportRule.ofRetained C.toScales hr hG .mean := by
    rw [TransportRule.ofRetained_mean, h𝔱.transport_eq, hS.mean_eq]
  rw [Label.boxTestFactorAt, hε, ENNReal.toReal_ofReal hε₀.le, hS.cubeTest_eq, ht] at h1
  rw [hε, hS.cubeTest_eq] at h2
  rw [Label.boxMinimiserAt, hS.cubeTest_eq, ht] at hF₀
  have key := hb C hS.L_eq hS.eMc_le_mT hS.eMc_le_eM₂ .mean n ℓ P.toOperationParams X hX 𝔫.κs hκ₀ hκ
    hR ε hε₀ h16 h5 hexp V h1 h2 R.perm (fun μ ↦ decide (R.sign μ = 1)) p.1 p.2.1 p.2.2 hpX
  have e : (plaqDev F₀ p : ℝ) = plaqDev ((SupportField.restrict
      ((C.pi n ℓ.ord_le).unionSites X) F₀).extend 1) p := by
    rw [SupportField.plaqDev_extend_congr 1 F₀ _ hp, SupportField.extend_restrict]
  rw [e, hF₀]
  have hs := C.spacing_zero_div_sq_mul_pow n
  have hle := key.trans (mul_le_mul_of_nonneg_right (add_le_add_left (by linarith :
    2 * (1 + 𝔫.κs) ≤ 5 / 2) _) hε₀.le)
  rw [← pow_mul, mul_comm n 2, pow_mul] at hle
  have := mul_le_mul_of_nonneg_left hle (sq_nonneg (C.spacing 0 / C.spacing n))
  refine le_trans (le_of_eq ?_) (this.trans_eq (mul_comm _ _))
  rw [← mul_assoc, hs, one_mul]
  rfl

/-- **`eq:box-background-plaquettes` in the form of `eq:wilson-base-plaquettes`** (Core,
`prop:box-background`(ii)): at a field `V_n` at which `χ_{n,Λ}` and the test function `χ_n` of the
label do not vanish (`Label.DenominatorHyp`), the plaquettes of `U^r_0` in `X^{∼-1}` are at most
`(3 + C₁₄ M⁶) ε_n (a₀/a_n)²`. -/
theorem Label.DenominatorHyp.plaqDev_boxMinimiserAt_le {a : AdmissibleConstants} {γ₀ : ℝ}
    {S : ParameterSystem} {ĝ : ℕ → ℝ} {𝔫 : StageNumbers S.toCubeSystem G} {n : ℕ}
    {ℓ : Label S.toCubeSystem n} {P : ROperationParams} {X : Finset (S.pi n ℓ.ord_le).Idx}
    {V : GField G (S.cellNum n)} (h : ℓ.DenominatorHyp K hr hG eMc a γ₀ S ĝ 𝔫 P X V)
    (h𝔱 : 𝔫.UsesMeanTransports) {Q : LocalisedBackgroundConstants} {aStar : ℝ}
    (hb : K.IsBoxPlaquetteConstants hr hG Q eMc aStar c₉ c₁₀ C₁₄) (hC₁₄ : 0 ≤ C₁₄)
    (hsmall : S.IsBoxSmall c₁₀ n)
    (hexp : 10 * Q.Cc * Q.Cs * aStar * Real.exp (-(Q.δ₂ * S.M₂ * S.R n)) ≤ S.ε n)
    (R : SignedPerm (Fin 4)) {F₀ : GField G S.size}
    (hF₀ : SupportField.restrict ((S.pi n ℓ.ord_le).unionSites X) F₀ =
      ℓ.boxMinimiserAt P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) V) {p : Site S.size × Fin 4 × Fin 4}
    (hp : p ∈ plaquettesIn ((S.pi n ℓ.ord_le).unionSites X))
    (hpX : plaqCorners p.1 p.2.1 p.2.2 ⊆
      (S.r n ℓ.ord_le).shrinkSites ((S.pi n ℓ.ord_le).unionSites X) 1) :
    (plaqDev F₀ p : ℝ) ≤
      (3 + C₁₄ * (S.M : ℝ) ^ 6) * S.ε n * (S.spacing 0 / S.spacing n) ^ 2 := by
  have hε := S.ε_pos n ℓ.ord_le
  refine (h.toIsBoxTested.plaqDev_boxMinimiserAt_le h.isSmallOld h.minimiserSetting h𝔱 hb
    (h.κs_eq ▸ S.κs_pos) (h.κs_eq ▸ h.κs_le) hsmall.seven_le_R hε h.ε_eq
    hsmall.pow_sixteen_mul_ε_le hsmall.pow_five_mul_R_mul_ε_le hexp R hF₀ hp hpX).trans ?_
  have hexp1 : Real.exp (-(Q.δ₂ / 2 * ((plaqInfDinf p (ℓ.treatedBox P.toOperationParams X)).toNat /
      (S.L : ℝ) ^ n))) ≤ 1 := by
    have := Q.δ₂_pos
    exact Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (add_le_add (by norm_num)
    (mul_le_of_le_one_right (by positivity) hexp1)) hε.le) (sq_nonneg _)

end CoreLean.WilsonLoop
