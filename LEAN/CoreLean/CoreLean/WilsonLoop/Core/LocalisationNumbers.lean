module

public import CoreLean.WilsonLoop.Core.SummationNumbers
public import CoreLean.WilsonLoop.Core.NewDataConstant
public import CoreLean.WilsonLoop.Core.StepCoordinatePoint
public import CoreLean.WilsonLoop.Core.StepLocalisationField

@[expose] public section

/-!
# The numbers of the localisation expansion and the existence of its field

The field `𝐇` of the localisation expansion of a step (`IsLocalisationField`,
`Core/StepLocalisationField.lean`; [WL] `sec:localisation-expansion` (a)–(c)) is given by Core
`prop:parameter-field`, `lem:step-field` and `prop:action-fluctuation`, with radii and a constant
formed from numbers of the Core: the rates of `def:block-size`, the numbers `c₁₂`, `C₁₉` of
`prop:parameter-field` and the number `c₁` of `lem:summation`.  This file collects these numbers in
a structure, states the existence of the field for them as the Core states it (cited, `sorry`), and
discharges the coordinate setting of the step in the setting of the localisation expansion.

## Main definitions

* `summationC1 L α δ`: the number `c₁(α, δ) = 2²¹L⁸e^{2αδ}(αδ)⁻⁴` of Core `lem:summation`
  (`summationC1_eq_c1`).
* `LocalisationNumbers G r L`: the numbers of the localisation expansion (the rates of the block
  size, `c₁₂`, `C₁₉`, and the data of the block size and the threshold of the setting for the
  numbers `K` of `thm:minimiser` and `M_c`), with the radius `LocalisationNumbers.fieldRadius` and
  the constant `LocalisationNumbers.fieldConst` of the field;
  `LocalisationNumbers.capThreshold`: the same numbers with a smaller threshold.
* `LocalisationNumbers.Holds`: the field of the localisation expansion exists for them.
* `LocalisationNumbers.IsCoordinateThreshold`: their threshold gives the coordinate setting of the
  step.

## Main statements

* `exists_stepLocalisationField`: Core `prop:parameter-field`, `lem:step-field` and
  `prop:action-fluctuation`, in the form [WL] uses them: there are numbers of the localisation
  expansion for which the field exists (cited, `sorry`).
* `exists_isCoordinateStep_of_isLocalisationSetting`: in the setting of the localisation expansion
  a step is in the coordinate setting (`IsCoordinateStep`) for `ε₁ ≤ ε' ≤ c`, with `c` depending on
  the numbers of `thm:minimiser` only; `exists_localisationNumbers_isCoordinateThreshold`: there
  are numbers for which the field exists and whose threshold gives the coordinate setting.
* `LocalisationNumbers.IsCoordinateThreshold.isCoordinateStep_div`: a step in the setting is in
  the coordinate setting at `ε̂ = ε₁/(2L²(1 + κ_s))`, through `HistoryTests.newDataConstant_div_eq`
  (`ε' = 2L²(1 + κ_s)ε̂` takes every value, `Core/NewDataConstant.lean`).

## Implementation notes

* **The numbers.**  The rates `δ_D`, `δ₅` and the other numbers of Core `def:block-size` are not
  located in the Lean; they enter through upstream's `RetainedSmallField.BlockSizeData`, whose
  rates are parameters, and are existential in `exists_stepLocalisationField`
  (`LocalisationNumbers`), with
  `δ₅ = 2⁻²¹δ_D` (Core `prop:parameter-field`) and the number `M_c = L^{eMc}` of the cube tests.
  As in the Core, the rates and the numbers `c₁₂`, `C₁₉` depend on the group and `L` only, and come
  before the numbers `K` of `thm:minimiser` and `M_c`; the other data of the block size and the
  threshold `c` of the setting may depend on `K` and `M_c`.  The exponent `β = β_d` of Core
  `def:block-bounds` is fixed by the Core and does not appear.  The scale factor is `L ≥ 28`, which
  the Core assumes from `def:walk-cubes` on and `lem:parameter-walks` uses; for `L < 3` there are no
  data of the block size at all.
* **The ball.**  The source's condition `e^{112κ₁}|B'|_∞ ≤ c₁₂` is closed and the field's domain
  `‖B'‖ < ε` open.  Nothing is lost: `c₁₂` is existential, and the conclusion for `c₁₂` follows
  from the Core's for any larger number.  The number `a₈` of `prop:action-fluctuation`
  depends on `K` through `eq:coordinates-constant`, so it is a number of its own and bounds only the
  radius `εᵣ` of the identification (a′).

## References

* [WL], `sec:localisation-expansion`: (a)–(c).
* Core (`BALABAN_CORE.tex`): `def:step-setting`, `def:block-size`, `lem:summation`,
  `lem:old-tests`, `prop:parameter-field`, `lem:step-field`, `prop:action-fluctuation`,
  `thm:background-field`, `thm:fluctuation-coordinates`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

/-! ### The summation constant -/

/-! ### The numbers of the localisation expansion -/

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The numbers of the localisation expansion** (Core `def:block-size`, `prop:parameter-field`),
for the group `G`, the radius `r` and the scale factor `L`: the rates `ρ` of `def:block-size` with
`δ₅ = 2⁻²¹δ_D`, the numbers `c₁₂ > 0` and `C₁₉ ≥ 0` of `prop:parameter-field`, which depend on `L`
and the group only, and for the numbers `K` of `thm:minimiser` and the block size `M_c = L^{eMc}`
of the cube tests the data `D(K, eMc)` of the block size with these rates (the numbers of the
theorems which `def:block-size` cites) and a threshold `c(K, eMc) > 0` of the setting
(`HistoryTests.BoundaryChangeStep.IsLocalisationSetting`).  That the field of the localisation
expansion exists for them is `LocalisationNumbers.Holds`. -/
structure LocalisationNumbers (G : GaugeGroup N) [CompactSpace G.carrier] [NeZero N] (r : ℝ)
    (L : ℕ) where
  /-- The rates `ρ` of `def:block-size`. -/
  rates : RetainedSmallField.BlockSizeRates
  /-- The number `c₁₂` of `prop:parameter-field`. -/
  c₁₂ : ℝ
  /-- The number `C₁₉` of `prop:parameter-field`. -/
  C₁₉ : ℝ
  /-- `δ₅ = 2⁻²¹δ_D`. -/
  δ₅_eq : rates.δ₅ = 2⁻¹ ^ 21 * rates.δD
  c₁₂_pos : 0 < c₁₂
  C₁₉_nonneg : 0 ≤ C₁₉
  /-- The data `D(K, eMc)` of the block size. -/
  data : MinimiserConstants G r L → ℕ → RetainedSmallField.BlockSizeData
  /-- The threshold `c(K, eMc)` of the setting. -/
  threshold : MinimiserConstants G r L → ℕ → ℝ
  data_rates (K : MinimiserConstants G r L) (eMc : ℕ) : (data K eMc).rates = rates
  data_L (K : MinimiserConstants G r L) (eMc : ℕ) : (data K eMc).L = L
  data_Mc (K : MinimiserConstants G r L) (eMc : ℕ) : (data K eMc).Mc = (L : ℝ) ^ eMc
  threshold_pos (K : MinimiserConstants G r L) (eMc : ℕ) : 0 < threshold K eMc
  /-- The radius `a₈` of the identification of the moved background with the minimal configuration
  at the block field (Core `prop:action-fluctuation`).  By `eq:coordinates-constant` it depends on
  `K`, whose `a₁v` enters. -/
  actionFluctuationRadius : MinimiserConstants G r L → ℝ
  actionFluctuationRadius_pos (K : MinimiserConstants G r L) : 0 < actionFluctuationRadius K

namespace LocalisationNumbers

variable [NeZero N] {r : ℝ} {L : ℕ} (P : LocalisationNumbers G r L)

/-- The radius `ε = c₁₂e^{-112κ₁}` of the fields of the localisation expansion. -/
def fieldRadius (κ₁ : ℝ) : ℝ :=
  P.c₁₂ * Real.exp (-(112 * κ₁))

/-- The radius `εᵣ = min(ε, a₈(K))` of the identification (a′) in [WL]
`sec:localisation-expansion`: the ball of the field, cut with the ball of Core
`prop:action-fluctuation`. -/
def moveRadius (K : MinimiserConstants G r L) (κ₁ : ℝ) : ℝ :=
  min (P.fieldRadius κ₁) (P.actionFluctuationRadius K)

theorem moveRadius_pos (K : MinimiserConstants G r L) (κ₁ : ℝ) : 0 < P.moveRadius K κ₁ :=
  lt_min (mul_pos P.c₁₂_pos (Real.exp_pos _)) (P.actionFluctuationRadius_pos K)

theorem moveRadius_le_fieldRadius (K : MinimiserConstants G r L) (κ₁ : ℝ) :
    P.moveRadius K κ₁ ≤ P.fieldRadius κ₁ :=
  min_le_left _ _

/-- The constant `C_𝐇 = 4C₁₉c₁(½, δ₅)e^{112κ₁}` of the bound of the field. -/
def fieldConst (κ₁ : ℝ) : ℝ :=
  4 * P.C₁₉ * summationC1 L (1 / 2) P.rates.δ₅ * Real.exp (112 * κ₁)

/-- **The field of the localisation expansion exists for the numbers `P`** (Core
`prop:parameter-field`, `lem:step-field`, `prop:action-fluctuation`; [WL]
`sec:localisation-expansion` (a)–(c)): in the setting of the localisation expansion with the data
`D(K, eMc)` and the threshold `c(K, eMc)` at any step whose support has the numbers `M₁`, `R₂` of
`K`, there is a field `F` (in [WL] `𝐇`) of the localisation expansion of the step with the radii
`R = e^{κ₁}`, `ε = c₁₂e^{-112κ₁}`, `εᵣ = min(ε, a₈(K))` and the constant
`C_𝐇 = 4C₁₉c₁(½, δ₅)e^{112κ₁}`
(`HistoryTests.BoundaryChangeStep.IsLocalisationField`). -/
def Holds (hr : G.IsLogRadius r) (hG : G.LieInput) : Prop :=
  ∀ (K : MinimiserConstants G r L) (eMc : ℕ) {C : CubeSystem} {H : HistoryTests C G} {n : ℕ}
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ)
    {κ₁ ε₁ : ℝ}, S.IsLocalisationSetting K hr hG eMc (P.data K eMc) (P.threshold K eMc) κ₁ ε₁ →
      ∃ F, S.IsLocalisationField (Real.exp κ₁) (P.fieldRadius κ₁) (P.moveRadius K κ₁)
        (P.fieldConst κ₁) F

/-- **The threshold of `P` gives the coordinate setting** (Core `def:step-setting`(iii),
`thm:fluctuation-coordinates`, the case of a step): in the setting of the localisation expansion
with the numbers `P`, the step is in the coordinate setting at `a_8` for every number `ε̂` with
`ε₁ ≤ ε' = 2L²(1 + κ_s)ε̂ ≤ c(K, eMc)` and every `a_8` with `(2 + 4L³C_ul)a_8 ≤ a_7`
(`HistoryTests.BoundaryChangeStep.IsCoordinateStep`).  Numbers with this property and
`LocalisationNumbers.Holds` exist (`exists_localisationNumbers_isCoordinateThreshold`). The numbers
`M₁`, `R₂` of `K` have lower bounds `L^{e₀}`, `R₀`. -/
def IsCoordinateThreshold (hr : G.IsLogRadius r) (hG : G.LieInput) (e₀ R₀ : ℕ) : Prop :=
  ∀ (K : MinimiserConstants G r L), e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∀ (eMc : ℕ) {C : CubeSystem} {H : HistoryTests C G} {n : ℕ}
    {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ)
    {κ₁ ε₁ : ℝ}, S.IsLocalisationSetting K hr hG eMc (P.data K eMc) (P.threshold K eMc) κ₁ ε₁ →
      ∀ ⦃ε a₈ : ℝ⦄, ε₁ ≤ H.newDataConstant ε → H.newDataConstant ε ≤ P.threshold K eMc →
        (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤ unitFixedRadius H.cubeTest.r C.L →
        S.IsCoordinateStep ε a₈

/-- **The numbers `P` with the threshold `min (c(K, eMc), c'(K))`**, for positive numbers `c'(K)`:
the setting with the smaller threshold is a setting with the threshold of `P`
(`IsLocalisationSetting.mono`, `Holds.capThreshold`). -/
@[simps! data threshold]
def capThreshold (c : MinimiserConstants G r L → ℝ) (hc : ∀ K, 0 < c K) :
    LocalisationNumbers G r L :=
  { P with
    threshold := fun K eMc ↦ min (P.threshold K eMc) (c K)
    threshold_pos := fun K eMc ↦ lt_min (P.threshold_pos K eMc) (hc K) }

variable {P} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- The field of the localisation expansion exists for the numbers with a smaller threshold. -/
theorem Holds.capThreshold (h : P.Holds hr hG) {c : MinimiserConstants G r L → ℝ}
    (hc : ∀ K, 0 < c K) : (P.capThreshold c hc).Holds hr hG :=
  fun K eMc _ _ _ _ _ _ S _ _ hS ↦ h K eMc S (hS.mono (min_le_left _ _))

variable {K : MinimiserConstants G r L} {eMc : ℕ} {C : CubeSystem} {H : HistoryTests C G}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
  {S : H.BoundaryChangeStep K.eM₁ K.R₂ σ} {κ₁ ε₁ : ℝ}

/-- **The field of the localisation expansion of a step in the setting** (`Holds`). -/
theorem Holds.exists_isLocalisationField (h : P.Holds hr hG)
    (hS : S.IsLocalisationSetting K hr hG eMc (P.data K eMc) (P.threshold K eMc) κ₁ ε₁) :
    ∃ F, S.IsLocalisationField (Real.exp κ₁) (P.fieldRadius κ₁) (P.moveRadius K κ₁)
        (P.fieldConst κ₁) F :=
  h K eMc S hS

/-- **A step in the setting is in the coordinate setting** (`IsCoordinateThreshold`). -/
theorem IsCoordinateThreshold.isCoordinateStep {e₀ R₀ : ℕ} (h : P.IsCoordinateThreshold hr hG e₀ R₀)
    (hKe : e₀ ≤ K.eM₁) (hKR : R₀ ≤ K.R₂)
    (hS : S.IsLocalisationSetting K hr hG eMc (P.data K eMc) (P.threshold K eMc) κ₁ ε₁) {ε a₈ : ℝ}
    (hε₁ : ε₁ ≤ H.newDataConstant ε) (hε : H.newDataConstant ε ≤ P.threshold K eMc)
    (ha₈ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤ unitFixedRadius H.cubeTest.r C.L) :
    S.IsCoordinateStep ε a₈ :=
  h K hKe hKR eMc S hS hε₁ hε ha₈

/-- **A step in the setting is in the coordinate setting at the number `ε̂ = ε₁/(2L²(1 + κ_s))`**
(`HistoryTests.newDataFactor`), for which `ε' = ε₁` (`HistoryTests.newDataConstant_div_eq`, with
`κ_s ≥ 0`), below the threshold
(`IsLocalisationSetting.le_threshold`): in the Core the data are regular with the constant
`ε₁ = ε'` of `lem:old-tests`. -/
theorem IsCoordinateThreshold.isCoordinateStep_div {e₀ R₀ : ℕ} (h : P.IsCoordinateThreshold hr hG e₀ R₀)
    (hKe : e₀ ≤ K.eM₁) (hKR : R₀ ≤ K.R₂)
    (hS : S.IsLocalisationSetting K hr hG eMc (P.data K eMc) (P.threshold K eMc) κ₁ ε₁) {a₈ : ℝ}
    (ha₈ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤ unitFixedRadius H.cubeTest.r C.L) :
    S.IsCoordinateStep (ε₁ / H.newDataFactor) a₈ :=
  have he := H.newDataConstant_div_eq (by linarith [hS.κs_nonneg]) ε₁
  h.isCoordinateStep hKe hKR hS he.ge (he.trans_le (hS.le_threshold (P.threshold_pos K eMc).le)) ha₈

end LocalisationNumbers

/-! ### The existence of the field -/

/-- **The field of the localisation expansion of a step exists** (Core `prop:parameter-field`,
`lem:step-field`, `prop:action-fluctuation` and `thm:background-field`(iii), in the form of [WL]
`sec:localisation-expansion` (a)–(c)).  For the scale factor `L ≥ 28` (Core `def:walk-cubes`, used
by `lem:parameter-walks`) there are numbers of the localisation expansion (`LocalisationNumbers`:
rates `ρ` of Core `def:block-size` with `δ₅ = 2⁻²¹δ_D` and numbers `c₁₂ > 0`, `C₁₉ ≥ 0` of Core
`prop:parameter-field`, which depend on `L` and the group only, and for the numbers `K` of
`thm:minimiser` and the block size `M_c = L^{eMc}` of the cube tests data `D` of the block size
with these rates and a threshold `c > 0`) for which, in the setting of the localisation expansion
at any step `S` of the order `n` whose support has the numbers `M₁`, `R₂` of `K`
(`HistoryTests.BoundaryChangeStep.IsLocalisationSetting`), there is a field `F` (in [WL] `𝐇`) of
the localisation expansion of the step with the radii `R = e^{κ₁}`, `ε = c₁₂e^{-112κ₁}` and the
constant `C_𝐇 = 4C₁₉c₁(½, δ₅)e^{112κ₁}` (`LocalisationNumbers.Holds`).

The proof is cited from the Core: (b) is `prop:parameter-field`(iii), (iv); (c) and the bounds are
`lem:step-field`(i), (ii) at the top layer, applied by (b) to the restriction of `𝔟` to a
component; the field reads `B'` through `𝔟` only; (a′) is (a), `prop:action-fluctuation` and
`thm:background-field`(iii), with `V^{(n)} = V_n` off `𝖻(Ω_{n+1})`
(`HistoryTests.BoundaryChangeStep.evaluationField_apply_of_notMem`).  At `n = 0`,
`lem:step-field`(ii) does not apply (it asks points of scale `j(y) ≥ 1`): there the field is
[WL]'s order-zero field `s(Δ_b)B'(b)` restricted to `𝖻(Ω_1)`, whose bounds are elementary
(`C_𝐇 ≥ 2e^{κ₁}`, i.e. `C₁₉ ≥ ½`), with `u = 1` in (a′); [WL] drops the difference bounds at
`k = 0`. -/
theorem exists_stepLocalisationField [NeZero N] [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ P : LocalisationNumbers G r L, P.Holds hr hG := by
  sorry

/-- **In the setting of the localisation expansion a step is in the coordinate setting** (Core,
`def:step-setting`(iii) and `thm:fluctuation-coordinates`, the case of a step, at `W = M(V_n)` and
`V^{out}_n = V_n`): for the numbers `K` of `thm:minimiser` there is a number `c > 0`, depending on
`K` only (that of `exists_isCoordinateStep`), such that in the setting of the localisation
expansion at a step whose support has the numbers `M₁`, `R₂` of `K`
(`HistoryTests.BoundaryChangeStep.IsLocalisationSetting`, with any threshold), the step is in the
coordinate setting at `a_8` for every number `ε̂` with `ε₁ ≤ ε' = 2L²(1 + κ_s)ε̂ ≤ c` and every
`a_8` with `(2 + 4L³C_ul)a_8 ≤ a_7` (`HistoryTests.BoundaryChangeStep.IsCoordinateStep`).  The
setting has the setting of `thm:minimiser` and the mean transports, which give the case of a step
(`exists_isCoordinateStep`), and the data after the step are regular with the constant `ε₁`
(`def:step-setting`(iii)), hence `M(V_n) ∈ 𝒲`
(`HistoryTests.BoundaryChangeStep.coarseField_mem_stepRegularSet_of_isStepSetting`). -/
theorem exists_isCoordinateStep_of_isLocalisationSetting [NeZero N] [ConnectedSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) :
    ∃ e₀ R₀ : ℕ, ∀ K : MinimiserConstants G r L, ∃ c > (0 : ℝ), e₀ ≤ K.eM₁ → R₀ ≤ K.R₂ → ∀ {eMc : ℕ} {D : RetainedSmallField.BlockSizeData} {C : CubeSystem}
      {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
      (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {c' κ₁ ε₁ : ℝ},
      S.IsLocalisationSetting K hr hG eMc D c' κ₁ ε₁ → ∀ ⦃ε a₈ : ℝ⦄, ε₁ ≤ H.newDataConstant ε →
        H.newDataConstant ε ≤ c →
        (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤ unitFixedRadius H.cubeTest.r C.L →
        S.IsCoordinateStep ε a₈ := by
  obtain ⟨e₀, R₀, h⟩ := HistoryTests.exists_isCoordinateStep hr hG L
  refine ⟨e₀, R₀, fun K ↦ ?_⟩
  obtain ⟨c, hc, hS⟩ := h K
  refine ⟨c, hc, fun he hR {eMc _ C H n _ _ _} S _ _ _ hset ε a₈ hε₁ hε ha₈ ↦ ?_⟩
  exact hS he hR H hset.minimiserSetting hset.usesMeanTransports S hε
    (S.coarseField_mem_stepRegularSet_iff.1
      (S.coarseField_mem_stepRegularSet_of_isStepSetting hset.isStepSetting hε₁)) ha₈

/-- **Numbers of the localisation expansion whose threshold gives the coordinate setting**
(`exists_stepLocalisationField` and `exists_isCoordinateStep_of_isLocalisationSetting`, with the
smaller of the two thresholds, `LocalisationNumbers.capThreshold`; Core `prop:parameter-field`,
`lem:step-field`, `prop:action-fluctuation`, `def:step-setting`(iii) and
`thm:fluctuation-coordinates`): for `L ≥ 28` there are numbers of the localisation expansion for
which the field exists (`LocalisationNumbers.Holds`) and whose threshold gives the coordinate
setting (`LocalisationNumbers.IsCoordinateThreshold`). -/
theorem exists_localisationNumbers_isCoordinateThreshold [NeZero N] [ConnectedSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ (P : LocalisationNumbers G r L) (e₀ R₀ : ℕ), P.Holds hr hG ∧ P.IsCoordinateThreshold hr hG e₀ R₀ := by
  obtain ⟨P, hP⟩ := exists_stepLocalisationField hr hG hL
  obtain ⟨e₀, R₀, h⟩ := exists_isCoordinateStep_of_isLocalisationSetting hr hG L
  choose c hc hcoord using h
  exact ⟨P.capThreshold c hc, e₀, R₀, hP.capThreshold hc, fun K he hR _ _ _ _ _ _ _ S _ _ hS _ _ hε₁ hε ha₈ ↦
    hcoord K he hR S hS hε₁ (hε.trans (min_le_right _ _)) ha₈⟩

end WilsonLoop

end CoreLean
