module

public import CoreLean.WilsonLoop.Core.AverageDefinedGauge
public import CoreLean.WilsonLoop.Core.BodyCentres
public import CoreLean.WilsonLoop.Core.BoxPairMatchedNear
public import CoreLean.WilsonLoop.Core.ChainFirstFields
public import CoreLean.WilsonLoop.Core.ChainPairDomains
public import CoreLean.WilsonLoop.Core.LabelDataAtRealPair

/-!
# The constraint field of the first field of the chain is small — `lem:boundary-field-first`

The constraint field `𝔟 = 𝖻(𝖥^Λ[𝐔], 𝖵_𝐔)` of the field `𝐇₃` of `eq:chain-fields` is zero on the
bonds with no end in a box, and on a bond of `T^{(n)}` with an end in a box it is `a_n⁻¹E°(c)`, with
the function `E°` of the proof of `prop:first-configuration`: `F^d(c) = e^{iE°(c)}M^n(𝐔)(c)` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:boundary-field-first`, "The constraint
field").  Here `𝐔 = e^{ia₀A'}U` is a small move of a regular gauge field `U` in the components of
the domain, so that `M^n(𝐔)` is a small move of `V = M^n(U)`.

## Main definitions

* `CoreLean.WilsonLoop.Label.IsBoxArgument`: the hypotheses of `prop:first-configuration` on the
  boxes.

## Main statements

* `CoreLean.WilsonLoop.exists_isMoveOn_fieldAverage`: the averages of `e^{ia₀A}U` on a union of
  cells are defined and are `e^{iB'}M^n(U)`, `‖B'‖ ≤ C'₃ a_n‖A‖_∞`
  (`prop:relative-average-order`(vi)).
* `CoreLean.WilsonLoop.MinimiserConstants.IsFreeDataConstants.exists_firstFieldRows_le`: the
  constraint field of `𝐇₃` has values in `𝔤^c` and is at most `6400 B₈ M^p ε` in the units, on the
  bonds of the layers which begin in the domain, `p = 6` in the given coordinates of the boxes.

## References

* Core, `lem:boundary-field-first`, `prop:first-configuration` (their proofs), `def:chain-fields`,
  `prop:relative-average-order`(vi), `lem:average-domain`(ii).
-/

public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The averages of a small complex move of a gauge field on a union of cells** (Core,
`prop:relative-average-order`(vi), as the proof of `prop:first-configuration` uses it): there are
`c > 0` and `C'₃ ≥ 1`, depending on `G`, `r` and `L`, such that for a union `X` of cells of
`T^{(n)}`, a gauge field `U` whose plaquettes on the blocks of the bonds in `X` are at most
`α (a₀/a_n)²`, `α ≤ c`, and a form `A` with values in `𝔤^c` and `a_n‖A‖ ≤ t ≤ c` on the bonds in
`X`, the average `M^n(e^{ia₀A}U)` is `e^{iB'}M^n(U)` on the bonds of `T^{(n)}` in `X`, with values
of `B'` in `𝔤^c` and `‖B'‖ ≤ C'₃ t`, and it is defined there (`lem:average-domain`(ii)). -/
theorem exists_isMoveOn_fieldAverage (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {n : ℕ} {hn : n ≤ S.k}
      {X : Finset (Site S.size)}, (S.cells n hn).IsUnion X → ∀ {U : GField G S.size} {α : ℝ},
      0 ≤ α → α ≤ c → (∀ b ∈ S.bondsWithin n hn X, S.PlaqLeOnBlocks hn b U α) →
      ∀ {A : Form1 N S.size} {t : ℝ}, t ≤ c →
      (∀ b ∈ bondsIn X, A b.1 b.2 ∈ G.lieC ∧ S.spacing n * ‖A b.1 b.2‖ ≤ t) →
      ∀ {W : Config N S.size}, EqOnBondsIn X W (moveC U.toConfig ((S.spacing 0 : ℂ) • A)) →
      G.IsMoveOn (S.bondsWithin n hn X) (fieldAverage S hr n hn U).toConfig (C₃ * t)
        (S.complexAverage n hn W) ∧ ∀ b ∈ S.bondsWithin n hn X, S.IsAverageDefined n hn W b := by
  rcases Nat.eq_zero_or_pos (L / 2) with hL0 | hL0
  · refine ⟨1, one_pos, 1, le_rfl, fun {S} hS ↦ absurd S.three_le_L ?_⟩
    omega
  obtain ⟨c₁, hc₁, hreal⟩ := exists_fieldAverage_eq_complexAverage hr hL0
  obtain ⟨c₂, hc₂, K, hK, hexp⟩ := exists_isAverageExponent (N := N) G.isClosed_mats hL0
  obtain ⟨c₃, hc₃, hdef⟩ := exists_isAverageDefined_gauge_moveC (G := G) hL0
  refine ⟨min (min c₁ c₂) c₃, by positivity, K + 1, by linarith, ?_⟩
  intro S hS hmT n hn X hX U α hα hαc hU A t htc hA W hW
  simp only [le_min_iff] at hαc htc
  have hrad : S.blockRadius = L / 2 := by
    have := S.L_eq_two_mul_blockRadius_add_one
    omega
  have hbX (b) (hb : b ∈ S.bondsWithin n hn X) : S.bondCells hn b ⊆ X :=
    S.bondCells_subset hn hX (Scales.mem_bondsWithin.1 hb).1 (Scales.mem_bondsWithin.1 hb).2
  have hA' (b) (hb : b ∈ S.bondsWithin n hn X) :
      S.NormLeOnBlocks hn b ((S.spacing 0 : ℂ) • A) t :=
    Scales.normLeOnBlocks_spacing_smul_iff.2 fun ν x hx hx' ↦
      (hA (ν, x) (mem_bondsIn.2 ⟨hbX b hb hx, hbX b hb hx'⟩)).2
  have hAl (b) (hb : b ∈ S.bondsWithin n hn X) (d) (hd : d ∈ bondsIn (S.bondCells hn b)) :
      ((S.spacing 0 : ℂ) • A) d.1 d.2 ∈ G.lieC :=
    (G.lieCSubmodule hG).smul_mem _ (hA d (bondsIn_mono (hbX b hb) hd)).1
  refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have h := hexp hrad hmT hα hαc.1.2 htc.1.2 (hU b hb) (hAl b hb) (hA' b hb)
    refine ⟨_, h.mem_lieC, h.norm_le.trans ?_, ?_⟩
    · have : 0 ≤ t := (hA' b hb).nonneg
      nlinarith
    · rw [Scales.complexAverage_congr (hW.mono (hbX b hb)), h.complexAverage_eq,
        GField.toConfig_apply, hreal hrad hα hαc.1.1 (hU b hb)]
  · refine (Scales.isAverageDefined_congr (hW.mono (hbX b hb))).2 ?_
    have h := hdef hrad hmT hα hαc.2 htc.2 (hU b hb) (hAl b hb) (hA' b hb) 1 fun x _ ↦ by simp
    rwa [Config.gauge_one] at h

section Rows

variable {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {c₉ B₈ : ℝ}

/-- **The hypotheses of `prop:first-configuration` on the boxes** (Core): in every component `X ⊆ Y`
of `𝒳` the plaquettes of `M^n(U)` are at most `ε`, and `2C'₃a_n‖A'‖_∞ ≤ ε` for the form `A'` with
`𝐔 = e^{ia₀A'}U`; the box has the centre `Label.boxPairCentreAt` at the outer field `M^n(U)` and
`ε`, with the numbers `c₉`, `B₈` of `prop:free-data` and the numbers `ρ`, `B₆` of
`thm:background-field`. -/
structure Label.IsBoxArgument {C : CubeSystem} {n : ℕ} (ℓ : Label C n) (P : ROperationParams)
    (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (𝔫 : StageNumbers C G)
    (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (hr : G.IsLogRadius r)
    (c₉ B₈ ρ B₆ C₃ ε : ℝ) (Y : Finset (C.pi n ℓ.ord_le).Idx) (U : GField G C.size)
    (A : Form1 N C.size) (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G) : Prop where
  /-- The plaquettes of `M^n(U)` in the components are at most `ε`. -/
  plaq : ∀ X ∈ 𝒳, X ⊆ Y → C.PlaqSmallOn n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X) ε
    (fieldAverage C.toScales hr n ℓ.ord_le U)
  /-- The form `A'` is small in the components, `2C'₃a_n‖A'‖ ≤ ε`. -/
  norm_le : ∀ X ∈ 𝒳, X ⊆ Y → ∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites X),
    2 * C₃ * (C.spacing n * ‖A b.1 b.2‖) ≤ ε
  /-- The centres of the boxes are those at `M^n(U)` and `ε`. -/
  centre_eq : ∀ X ∈ 𝒳, X ⊆ Y → z X = ℓ.boxPairCentreAt P X 𝔫 (R X) c₉ B₈ ρ B₆ ε
    (fieldAverage C.toScales hr n ℓ.ord_le U)

omit [NeZero N] in
/-- The outer fields of the centres of the boxes are `M^n(U)`. -/
theorem Label.IsBoxArgument.outer_eq {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} {𝔫 : StageNumbers C G}
    {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {hr : G.IsLogRadius r}
    {c₉ B₈ ρ B₆ C₃ ε : ℝ} {Y : Finset (C.pi n ℓ.ord_le).Idx} {U : GField G C.size}
    {A : Form1 N C.size} {z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G}
    (h : ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U A z)
    {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ 𝒳) (hXY : X ⊆ Y) :
    (z X).outer = fieldAverage C.toScales hr n ℓ.ord_le U := by
  rw [h.centre_eq X hX hXY]
  rfl

/-- **The averages of `𝐔` and the data `𝖥^Λ[𝐔]` in the boxes** (Core, the proof of
`prop:first-configuration`), with the hypotheses of
`MinimiserConstants.IsFreeDataConstants.exists_firstFieldRows_le`: in every component `X ⊆ Y` the
average `M^n(𝐔)` is defined and is `e^{iB'}M^n(U)` with values of `B'` in `𝔤^c` and `‖B'‖ ≤ ε`, and
on the bonds of the box `𝖥^Λ[𝐔]` is a small move of the averages of `𝐔`:
`e^{iE°(c)} = F^d(c)M^n(𝐔)(c)⁻¹`, `‖E°(c)‖ ≤ 4B₈M⁶ε` in the Core. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_isMoveOn_and_matchedBoxData_eq
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∀ (C : CubeSystem) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
        (hL : 28 ≤ C.L) (Y : Finset (C.pi n ℓ.ord_le).Idx),
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ (U : GField G C.size) (α : ℝ), 0 ≤ α → α ≤ c →
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) U ∈
        regularFields (h𝒳.chainNewSeq hL)
          ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) hG α →
      ∀ A : Form1 N C.size, (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)),
        A b.1 b.2 ∈ G.lieC) →
      ∀ W : Config N C.size,
        EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) W
        (moveC U.toConfig ((C.spacing 0 : ℂ) • A)) →
      ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (ρ B₆ : ℝ)
        (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G),
      ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U A z → ∀ X ∈ 𝒳, X ⊆ Y →
      G.IsMoveOn (C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X))
        (fieldAverage C.toScales hr n ℓ.ord_le U).toConfig ε (C.complexAverages W n) ∧
      (∀ b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X),
        C.IsAverageDefined n ℓ.ord_le W b) ∧
      ∀ p : ℕ, 6 ≤ p → (p = 6 → R X = 1) → ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n →
      ∀ b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X),
      ∃ E ∈ G.lieC, ‖E‖ ≤ 6400 * B₈ * (C.M : ℝ) ^ p * ε ∧ ‖E‖ < Real.log 2 ∧
        ℓ.matchedBoxData P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z W i b.1 b.2 =
          expU (Complex.I • E) * C.complexAverages W i b.1 b.2 := by
  have hB₈ := hc.one_le
  obtain ⟨c₁, hc₁, hbox⟩ := hc.exists_isMoveOn_boxPairMatchedField
  obtain ⟨c₂, hc₂, C₃, hC₃, hav⟩ := exists_isMoveOn_fieldAverage hr hG L
  rcases Nat.eq_zero_or_pos L with hL0 | hL0
  · refine ⟨1, one_pos, 1, le_rfl, fun C 𝔫 h𝔫 ↦ absurd C.L_pos ?_⟩
    rw [h𝔫.L_eq, hL0]
    exact lt_irrefl 0
  have hLp : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hL1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hL0)
  refine ⟨min (min c₁ (c₂ / (L : ℝ) ^ 2)) (1 / (12800 * B₈)), by positivity, C₃, hC₃, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y ε hε h16 h5 U α hα hαc hU A hA W hW R ρ B₆ z hbA X hX hXY
  obtain ⟨⟨hm₁, hm₂⟩, hm₃⟩ := And.imp_left le_min_iff.1 (le_min_iff.1 (le_refl
    (min (min c₁ (c₂ / (L : ℝ) ^ 2)) (1 / (12800 * B₈)))))
  set c := min (min c₁ (c₂ / (L : ℝ) ^ 2)) (1 / (12800 * B₈))
  have hM : (1 : ℝ) ≤ C.M := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 (pow_pos C.L_pos _).ne')
  have hav₀ := h𝔫.L_eq
  -- the pair is given in the component
  have hXT : (C.pi n ℓ.ord_le).unionSites X ⊆
      (C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳) :=
    subset_inter (CubeGrid.unionSites_mono hXY)
      fun x hx ↦ mem_union_right _ (Label.mem_treatedRegion.2 ⟨X, hX, hx⟩)
  -- the averages of `𝐔` are a small move of those of `U` in the component
  have hXu := Label.isUnion_cells_unionSites ℓ X
  have hεc : ε ≤ c := (le_mul_of_one_le_left hε.le (one_le_pow₀ hM)).trans h16
  have hmove := hav (S := C.toScales) hav₀
    (by have := C.eM₂_add_two_le; have := C.eM_le_mT; omega) hXu (U := U)
    (α := (C.L : ℝ) ^ 2 * α) (by positivity)
    (by rw [hav₀]; exact (le_div_iff₀' hLp).1 (hαc.trans hm₂))
    (fun d hd ↦ by
      have h₁ := Scales.mem_bondsWithin.1 hd
      have := (h𝒳.chainNewSeq hL).plaqLeOnBlocks_extend_of_mem_regularFields (by
        have : C.L ≤ C.L ^ C.eM := Nat.le_self_pow (by have := C.eM₂_add_two_le; omega) _
        omega) hα hU U ℓ.ord_le (Scales.mem_bondsMeeting.2
          (.inl (h𝒳.unionSites_subset_chainNewSeq_Ω hL hX h₁.1)))
        ((C.bondCells_subset ℓ.ord_le hXu h₁.1 h₁.2).trans hXT)
      rwa [SupportField.extend_restrict] at this)
    (A := A) (t := ε / (2 * C₃)) (by
      have h₂ : c₂ / (L : ℝ) ^ 2 ≤ c₂ := div_le_self hc₂.le hL1
      exact (div_le_self hε.le (by linarith)).trans (hεc.trans (hm₂.trans h₂)))
    (fun d hd ↦ ⟨hA d (bondsIn_mono hXT hd), by
      rw [le_div_iff₀' (by positivity)]
      exact hbA.norm_le X hX hXY d hd⟩) fun d hd ↦
      hW d (bondsIn_mono hXT hd)
  have hmove' := hmove.1.mono subset_rfl (ε' := ε) (by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith)
  refine ⟨by rw [Scales.complexAverages_of_le _ ℓ.ord_le]; exact hmove', hmove.2, ?_⟩
  intro p hp hpR i hi hin b hb
  have hB₀ : 0 ≤ 6400 * B₈ * (C.M : ℝ) ^ p * ε := by positivity
  rcases eq_or_ne i n with rfl | hne
  · -- the matched field, with the exponent `6` or `7`
    obtain ⟨E, hE, hEn, hEe⟩ := hbox C 𝔫 h𝔫 hM₂ i ℓ P X (h𝒳 X hX) ε hε (h16.trans hm₁)
      (h5.trans hm₁) _ (hbA.plaq X hX hXY) (R X) ρ B₆ _ hmove' (min p 7) (by omega)
      (fun h ↦ hpR (by omega)) b ((h𝒳 X hX).bondsMeeting_treatedBox_subset_bondsWithin hi hin hb)
    have hpow : (C.M : ℝ) ^ min p 7 ≤ (C.M : ℝ) ^ p := pow_le_pow_right₀ hM (min_le_left _ _)
    have hpow' : (C.M : ℝ) ^ min p 7 ≤ (C.M : ℝ) ^ 16 := pow_le_pow_right₀ hM (by omega)
    refine ⟨E, hE, hEn.trans (by gcongr), ?_, ?_⟩
    · have h₁ : 6400 * B₈ * (C.M : ℝ) ^ min p 7 * ε ≤ 1 / 2 := by
        calc _ = 6400 * B₈ * ((C.M : ℝ) ^ min p 7 * ε) := by ring
          _ ≤ 6400 * B₈ * (1 / (12800 * B₈)) := by
              gcongr
              exact ((mul_le_mul_of_nonneg_right hpow' hε.le).trans h16).trans hm₃
          _ = 1 / 2 := by field_simp; norm_num
      linarith [Real.log_two_gt_d9]
    · rw [h𝒳.matchedBoxData_apply_of_mem hX hb, hbA.centre_eq X hX hXY,
        Scales.complexAverages_of_le _ hi]
      exact hEe
  · refine ⟨0, (G.lieCSubmodule hG).zero_mem, by rwa [norm_zero], by
      rw [norm_zero]; exact Real.log_pos one_lt_two, ?_⟩
    rw [Label.matchedBoxData_apply_of_ne hne _ hi, smul_zero, expU_zero, one_mul]

/-- **The data `𝖥^Λ[𝐔]` are a small move of the averages of `𝐔` on the bonds of the boxes** (Core,
the proof of `prop:first-configuration`: `e^{iE°(c)} = F^d(c)M^n(𝐔)(c)⁻¹`, `‖E°(c)‖ ≤ 4B₈M⁶ε`), with
the hypotheses of `MinimiserConstants.IsFreeDataConstants.exists_firstFieldRows_le`. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_matchedBoxData_eq
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∀ (C : CubeSystem) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
        (hL : 28 ≤ C.L) (Y : Finset (C.pi n ℓ.ord_le).Idx),
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ (U : GField G C.size) (α : ℝ), 0 ≤ α → α ≤ c →
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) U ∈
        regularFields (h𝒳.chainNewSeq hL)
          ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) hG α →
      ∀ A : Form1 N C.size, (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)),
        A b.1 b.2 ∈ G.lieC) →
      ∀ W : Config N C.size,
        EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) W
        (moveC U.toConfig ((C.spacing 0 : ℂ) • A)) →
      ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (ρ B₆ : ℝ)
        (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G),
      ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U A z → ∀ X ∈ 𝒳, X ⊆ Y →
      ∀ p : ℕ, 6 ≤ p → (p = 6 → R X = 1) → ∀ (i : ℕ) (hi : i ≤ C.k), i ≤ n →
      ∀ b ∈ C.bondsMeeting i hi (ℓ.treatedBox P.toOperationParams X),
      ∃ E ∈ G.lieC, ‖E‖ ≤ 6400 * B₈ * (C.M : ℝ) ^ p * ε ∧ ‖E‖ < Real.log 2 ∧
        ℓ.matchedBoxData P 𝒳 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z W i b.1 b.2 =
          expU (Complex.I • E) * C.complexAverages W i b.1 b.2 := by
  obtain ⟨c, hc₀, C₃, hC₃, H⟩ := hc.exists_isMoveOn_and_matchedBoxData_eq
  exact ⟨c, hc₀, C₃, hC₃, fun C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y ε hε h16 h5 U α hα hαc hU A hA W hW R ρ
    B₆ z hbA X hX hXY ↦ (H C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y ε hε h16 h5 U α hα hαc hU A hA W hW R ρ
      B₆ z hbA X hX hXY).2.2⟩

open scoped Label

/-- **The constraint field of `𝐇₃` is small** (Core, the proof of `lem:boundary-field-first`, "The
constraint field": `a_n‖𝔟(c)‖ ≤ 4B₈M⁶ε`): let `c₉`, `B₈` be numbers of `prop:free-data`.  There are
`c > 0` and `C'₃ ≥ 1`, depending on `L` and `G` only, such that for a domain `Y` which contains
every component of `𝒳` which it meets, the hypotheses of `prop:first-configuration` on the boxes in
`Y` give the bound of the constraint field in the units, and values in `𝔤^c`, at the bonds of the
layers which begin in `Y`:

* `ε > 0` satisfies `eq:box-general-smallness` with `c`;
* `U` is a gauge field with `eq:argument-regular` on `Y`, for the new sequence, with `α ≤ c`;
* `𝐔 = e^{ia₀A'}U` on `Y`, with values of `A'` in `𝔤^c`;
* the hypotheses on the boxes hold in `Y` (`Label.IsBoxArgument`).

The bound is `6400 B₈ M^p ε`, with `p = 6` as in the Core if the boxes in `Y` have the given
coordinates (`R = 1`), and `p = 7` in general, see
`MinimiserConstants.IsFreeDataConstants.exists_isMoveOn_boxPairMatchedField`. -/
theorem MinimiserConstants.IsFreeDataConstants.exists_firstFieldRows_le
    (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) :
    ∃ c > (0 : ℝ), ∃ C₃ ≥ (1 : ℝ), ∀ (C : CubeSystem) (𝔫 : StageNumbers C G),
      𝔫.UsesMinimiserConstants K hr hG eMc → eMc ≤ C.eM₂ →
      ∀ (n : ℕ) (ℓ : Label C n) (P : ROperationParams)
        (𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
        (hL : 28 ≤ C.L) (Y : Finset (C.pi n ℓ.ord_le).Idx),
      Cubes.IsUnionOfComponents 𝒳 Y →
      ∀ ε : ℝ, 0 < ε → (C.M : ℝ) ^ 16 * ε ≤ c → (C.M : ℝ) ^ 5 * C.R n * ε ≤ c →
      ∀ (U : GField G C.size) (α : ℝ), 0 ≤ α → α ≤ c →
      SupportField.restrict ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) U ∈
        regularFields (h𝒳.chainNewSeq hL)
          ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) hG α →
      ∀ A : Form1 N C.size, (∀ b ∈ bondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)),
        A b.1 b.2 ∈ G.lieC) →
      ∀ W : Config N C.size,
        EqOnBondsIn ((C.pi n ℓ.ord_le).unionSites Y ∩ (ℓ.support ∪ ℓ.treatedRegion 𝒳)) W
        (moveC U.toConfig ((C.spacing 0 : ℂ) • A)) →
      ∀ (R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)) (ρ B₆ : ℝ)
        (z : Finset (C.pi n ℓ.ord_le).Idx → BoxPairCentre C n G),
      ℓ.IsBoxArgument P 𝒳 𝔫 R hr c₉ B₈ ρ B₆ C₃ ε Y U A z →
      ∀ p : ℕ, 6 ≤ p → (p = 6 → ∀ X ∈ 𝒳, X ⊆ Y → R X = 1) →
      ∀ (eW : ℕ) (hw : eW ≤ C.eM) (c : LBond newWalkSeq[h𝒳, hL, hw].toSeqDom),
      (C.cells c.scale c.2.1).centre (newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈
        (C.pi n ℓ.ord_le).unionSites Y →
      h𝒳.firstFieldRows hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z hw W c ∈ G.lieC ∧
        c.ac * ‖h𝒳.firstFieldRows hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z hw W c‖ ≤
          6400 * B₈ * (C.M : ℝ) ^ p * ε := by
  obtain ⟨c₀, hc₀, C₃, hC₃, H⟩ := hc.exists_matchedBoxData_eq
  refine ⟨c₀, hc₀, C₃, hC₃, ?_⟩
  intro C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y hY ε hε h16 h5 U α hα hαc hU A hA W hW R ρ B₆ z hbA p hp hpR
    eW hw c hcY
  have hB₈ := hc.one_le
  by_cases hcΛ : (c.1.2.2, newWalkSeq[h𝒳, hL, hw].lbondSite c) ∈
      C.bondsMeeting c.scale c.2.1 (ℓ.treatedBoxRegion P.toOperationParams 𝒳)
  · have hin := DomainSeq.le_of_mem_layerBonds (D := newWalkSeq[h𝒳, hL, hw])
      (Label.AreSmallOld.chainNewSeq_Ω_succ (h𝒳 := h𝒳) (hL := hL))
      (newWalkSeq[h𝒳, hL, hw].mem_layerBonds_lbondSite c)
    obtain ⟨X, hX, hXY, hbX, -⟩ := h𝒳.exists_mem_bondsWithin hY hin hcΛ hcY
    obtain ⟨E, hE, hEn, hE₂, hEe⟩ := H C 𝔫 h𝔫 hM₂ n ℓ P 𝒳 h𝒳 hL Y ε hε h16 h5 U α hα hαc hU A hA
      W hW R ρ B₆ z hbA X hX hXY p hp (fun h ↦ hpR h X hX hXY) c.scale c.2.1 hin _ hbX
    have hrow : h𝒳.firstFieldRows hL 𝔫 R (c₉ * (C.M : ℝ)⁻¹ ^ 10) z hw W c =
        (c.ac : ℂ)⁻¹ • E := by
      have hIE : ‖Complex.I • E‖ < Real.log 2 := by rwa [norm_smul, Complex.norm_I, one_mul]
      refine (RetainedGauge.principalConstraintField_eq_smul_layerRows (fun b hb hbc ↦
        Label.AreSmallOld.matchedBoxData_toLayer_eq_of_uses (𝔫 := 𝔫) hb hbc) ?_).trans
          (congrArg _ (layerRows_eq_of_eq_expU_mul hE₂ hEe))
      have h := eq_mul_inv_of_mul_eq hEe.symm
      exact (congrArg (fun u : (Matrix (Fin N) (Fin N) ℂ)ˣ ↦ ‖(u : Mat) - 1‖) h).symm.trans_lt
        (norm_exp_sub_one_lt_one hIE)
    rw [hrow]
    have hac : 0 < c.ac := c.ac_pos
    refine ⟨(G.lieCSubmodule hG).smul_mem _ hE, ?_⟩
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hac.le,
      mul_inv_cancel_left₀ hac.ne']
    exact hEn
  · rw [Label.AreSmallOld.firstFieldRows_eq_zero hcΛ, norm_zero, mul_zero]
    exact ⟨(G.lieCSubmodule hG).zero_mem, by positivity⟩

end Rows

end CoreLean.WilsonLoop
