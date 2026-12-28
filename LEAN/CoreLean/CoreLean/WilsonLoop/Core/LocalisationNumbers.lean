module

public import CoreLean.WilsonLoop.Core.BackgroundField
public import CoreLean.WilsonLoop.Core.NewDataConstant
public import CoreLean.WilsonLoop.Core.StepCoordinatePoint
public import CoreLean.WilsonLoop.Core.StepLocalisationOrbit
public import CoreLean.WilsonLoop.Core.StepLocalisationZero
public import CoreLean.WilsonLoop.Core.SummationNumbers

/-!
# The numbers of the localisation expansion and the existence of its field

The field `𝐇` of the localisation expansion of a step (`IsLocalisationField`,
`Core/StepLocalisationField.lean`; [WL] `sec:localisation-expansion` (a)–(c)) is given by Core
`prop:parameter-field`, `lem:step-field` and `prop:action-fluctuation`, with radii and a constant
formed from numbers of the Core: the rates of `def:block-size`, the numbers `c₁₂`, `C₁₉` of
`prop:parameter-field` and the number `c₁` of `lem:summation` (`summationC1`,
`Core/SummationNumbers.lean`).  This file collects the numbers, extends the
bounds to the full matrix ball and discharges the coordinate setting of the step in the
setting of the localisation expansion.

## Main definitions

* `LocalisationNumbers G r L`: the numbers of the localisation expansion (the rates of the block
  size, `c₁₂`, `C₁₉`, and the data of the block size and the threshold of the setting for the
  numbers `K` of `thm:minimiser` and `M_c`), with the radius `LocalisationNumbers.fieldRadius` and
  the constant `LocalisationNumbers.fieldConst` of the field;
  `LocalisationNumbers.moveRadius` intersects the field ball with the real ball for `K`.
  `LocalisationNumbers.capThreshold` keeps both radii and lowers the threshold.
* `LocalisationNumbers.forMatrices` adjusts the numbers for the projection to `𝔤^c` and
  the order-zero difference estimate.
* `LocalisationNumbers.Holds`: the field of the localisation expansion exists for them.
* `LocalisationNumbers.IsCoordinateThreshold`: their threshold gives the coordinate setting of the
  step.

## Main statements

* `exists_realisesBlockField` gives the uniform radius of (a′) at the common exponent.
* `exists_stepLocalisationChart` combines it with the analytic chart at the background.
* `exists_stepLocalisationField`: Core `prop:parameter-field`, `lem:step-field` and
  `prop:action-fluctuation`, in the form [WL] uses them: there are numbers of the localisation
  expansion for which the field exists, by the chart and the order-zero construction.
* `exists_isCoordinateStep_of_isLocalisationSetting`: in the setting of the localisation expansion
  a step is in the coordinate setting (`IsCoordinateStep`) for `ε₁ ≤ ε' ≤ c`, with `c` depending on
  the numbers of `thm:minimiser` only; `exists_localisationNumbers_isCoordinateThreshold`: there
  are numbers for which the field exists and whose threshold gives the coordinate setting.
* `LocalisationNumbers.IsCoordinateThreshold.isCoordinateStep_div`: a step in the setting is in
  the coordinate setting at `ε̂ = ε₁/(2L²(1 + κ_s))`, through `HistoryTests.newDataConstant_div_eq`
  (`ε' = 2L²(1 + κ_s)ε̂` takes every value, `Core/NewDataConstant.lean`).

## Implementation notes

* **The numbers.**  The rates `δ_D`, `δ₅` and the other numbers of Core `def:block-size` enter
  through upstream's `RetainedSmallField.BlockSizeData`, whose
  rates are parameters, and are existential in `exists_stepLocalisationField`
  (`LocalisationNumbers`), with
  `δ₅ = 2⁻²¹δ_D` (Core `prop:parameter-field`) and the number `M_c = L^{eMc}` of the cube tests.
  As in the Core, the rates and the numbers `c₁₂`, `C₁₉` depend on the group and `L` only, and come
  before the numbers `K` of `thm:minimiser` and `M_c`; the other data of the block size and the
  threshold `c` of the setting may depend on `K` and `M_c`.  The exponent `β = β_d` of Core
  `def:block-bounds` is fixed by the Core and does not appear.  The scale factor is `L ≥ 28`, which
  the Core assumes from `def:walk-cubes` on and `lem:parameter-walks` uses; for `L < 3` there are no
  data of the block size at all.
* **The ball.**  The norm of the extension of the row map is bounded by `√N`. We divide
  `c₁₂` by this factor and multiply `C₁₉` by it in `LocalisationNumbers.forMatrices`.
  The analytic ball then satisfies the closed smallness condition of the Core.
  For the real move (a′) we also require `‖B'‖ < a₈(K)` by `prop:action-fluctuation`.
  In particular `16√N a₈ ≤ a₁v` in `eq:coordinates-constant` involves the chosen `K`.
  The threshold on the regularity of the step data does not control `B'`.

## References

* [WL], `sec:localisation-expansion`: (a)–(c).
* Core (`BALABAN_CORE.tex`): `def:step-setting`, `def:block-size`, `lem:summation`,
  `lem:old-tests`, `prop:parameter-field`, `lem:step-field`, `prop:action-fluctuation`,
  `thm:background-field`, `thm:fluctuation-coordinates`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

/-! ### The numbers of the localisation expansion -/

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The numbers of the localisation expansion** (Core `def:block-size`, `prop:parameter-field`),
for the group `G`, the radius `r` and the scale factor `L`: the rates `ρ` of `def:block-size` with
`δ₅ = 2⁻²¹δ_D`, the numbers `c₁₂ > 0` and `C₁₉ ≥ 0` of `prop:parameter-field`, which depend on `L`
and the group only, a real radius for the numbers `K` of `thm:minimiser`, and for `K` and
the block size `M_c = L^{eMc}` of the cube tests the block-size data `D(K, eMc)` with these
rates and a threshold `c(K, eMc) > 0` for `HistoryTests.BoundaryChangeStep.IsLocalisationSetting`.
`LocalisationNumbers.Holds` asserts that the field exists for these numbers. -/
structure LocalisationNumbers (G : GaugeGroup N) [CompactSpace G.carrier] [NeZero N] (r : ℝ)
    (L : ℕ) where
  /-- Rates for the localisation field in Core `def:block-size`, as in
  `LocalisationWalkConstants.rates`. -/
  rates : RetainedSmallField.BlockSizeRates
  /-- The radius coefficient of Core `prop:parameter-field`, divided by `√N` in
  `forMatrices` for the projection onto `𝔤^c`. -/
  c₁₂ : ℝ
  /-- The bound of Core `prop:parameter-field`. In `forMatrices` we multiply it by `√N`
  and take the maximum with `2/(4c₁)` for the order-zero differences. -/
  C₁₉ : ℝ
  /-- `δ₅ = 2⁻²¹δ_D`. -/
  δ₅_eq : rates.δ₅ = 2⁻¹ ^ 21 * rates.δD
  c₁₂_pos : 0 < c₁₂
  C₁₉_nonneg : 0 ≤ C₁₉
  /-- The radius `a₈` for the real identification in Core `prop:action-fluctuation`.
  In the Core `a₈` satisfies `eq:coordinates-constant`, in particular `16√N a₈ ≤ a₁v`
  and `a₈ ≤ C_pf a₁v`. Only positivity is recorded here. The identification (a′) on a
  smaller ball is weaker, and the run uses only positivity. -/
  actionFluctuationRadius : MinimiserConstants G r L → ℝ
  actionFluctuationRadius_pos (K : MinimiserConstants G r L) : 0 < actionFluctuationRadius K
  /-- The data `D(K, eMc)` of the block size. -/
  data : MinimiserConstants G r L → ℕ → RetainedSmallField.BlockSizeData
  /-- The threshold `c(K, eMc)` of the setting. -/
  threshold : MinimiserConstants G r L → ℕ → ℝ
  data_rates (K : MinimiserConstants G r L) (eMc : ℕ) : (data K eMc).rates = rates
  data_L (K : MinimiserConstants G r L) (eMc : ℕ) : (data K eMc).L = L
  data_Mc (K : MinimiserConstants G r L) (eMc : ℕ) : (data K eMc).Mc = (L : ℝ) ^ eMc
  threshold_pos (K : MinimiserConstants G r L) (eMc : ℕ) : 0 < threshold K eMc

namespace LocalisationNumbers

variable [NeZero N] {r : ℝ} {L : ℕ} (P : LocalisationNumbers G r L)

/-- The radius `ε = c₁₂e^{-112κ₁}` of the fields of the localisation expansion. -/
def fieldRadius (κ₁ : ℝ) : ℝ :=
  P.c₁₂ * Real.exp (-(112 * κ₁))

/-- The ball for (a′) in [WL] `sec:localisation-expansion` is the intersection of the
analytic ball with the ball of Core `prop:action-fluctuation`. -/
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

/-- The numbers for the extension in Core `lem:step-field` to the full matrix ball.
The Lie projection costs `√N` both in the input radius and in the bound. Increase the bound
also to cover the order-zero field of [WL] `sec:localisation-expansion`. -/
@[simps c₁₂ C₁₉]
def forMatrices : LocalisationNumbers G r L :=
  { P with
    c₁₂ := P.c₁₂ / Real.sqrt N
    c₁₂_pos := div_pos P.c₁₂_pos (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N))
    C₁₉ := max (P.C₁₉ * Real.sqrt N) (2 / (4 * summationC1 L (1 / 2) P.rates.δ₅))
    C₁₉_nonneg := le_max_of_le_left (mul_nonneg P.C₁₉_nonneg (Real.sqrt_nonneg _)) }

/-- The bound for the order-zero differences in [WL] `sec:localisation-expansion` follows
from the choice of `C₁₉` in `forMatrices`. -/
theorem two_mul_exp_le_forMatrices_fieldConst (hL : 1 ≤ L) {κ : ℝ} (hκ : 0 ≤ κ) :
    2 * Real.exp κ ≤ P.forMatrices.fieldConst κ := by
  have hδ := P.rates.δ₅_pos
  have hc := summationC1_pos hL (by positivity : 0 < 1 / 2 * P.rates.δ₅)
  rw [fieldConst, forMatrices_C₁₉]
  refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (show κ ≤ 112 * κ by linarith)) (by norm_num : (0 : ℝ) ≤ 2)) ?_
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  rw [mul_right_comm, mul_comm]
  exact (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hc)).mp (le_max_right _ _)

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
`LocalisationNumbers.Holds` exist (`exists_localisationNumbers_isCoordinateThreshold`). -/
def IsCoordinateThreshold (hr : G.IsLogRadius r) (hG : G.LieInput) : Prop :=
  ∀ (K : MinimiserConstants G r L) (eMc : ℕ) {C : CubeSystem} {H : HistoryTests C G} {n : ℕ}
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
theorem IsCoordinateThreshold.isCoordinateStep (h : P.IsCoordinateThreshold hr hG)
    (hS : S.IsLocalisationSetting K hr hG eMc (P.data K eMc) (P.threshold K eMc) κ₁ ε₁) {ε a₈ : ℝ}
    (hε₁ : ε₁ ≤ H.newDataConstant ε) (hε : H.newDataConstant ε ≤ P.threshold K eMc)
    (ha₈ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤ unitFixedRadius H.cubeTest.r C.L) :
    S.IsCoordinateStep ε a₈ :=
  h K eMc S hS hε₁ hε ha₈

/-- **A step in the setting is in the coordinate setting at the number `ε̂ = ε₁/(2L²(1 + κ_s))`**
(`HistoryTests.newDataFactor`), for which `ε' = ε₁` (`HistoryTests.newDataConstant_div_eq`, with
`κ_s ≥ 0`), below the threshold
(`IsLocalisationSetting.le_threshold`): in the Core the data are regular with the constant
`ε₁ = ε'` of `lem:old-tests`. -/
theorem IsCoordinateThreshold.isCoordinateStep_div (h : P.IsCoordinateThreshold hr hG)
    (hS : S.IsLocalisationSetting K hr hG eMc (P.data K eMc) (P.threshold K eMc) κ₁ ε₁) {a₈ : ℝ}
    (ha₈ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤ unitFixedRadius H.cubeTest.r C.L) :
    S.IsCoordinateStep (ε₁ / H.newDataFactor) a₈ :=
  have he := H.newDataConstant_div_eq (by linarith [hS.κs_nonneg]) ε₁
  h.isCoordinateStep hS he.ge (he.trans_le (hS.le_threshold (P.threshold_pos K eMc).le)) ha₈

/-- Numerical data for the vacuous case of an even scale factor. No cube system has
this scale factor, so only the identities of Core `def:block-size` are needed. -/
private def forEmptySetting (hL : 3 ≤ L) : LocalisationNumbers G r L :=
  let ρ : RetainedSmallField.BlockSizeRates := {
    δ₀ := 1, δ₂ := 1, δ₆ := 1, δac := 1, δD := 1, θΓ := 1, δU := 1, θU := 1, δI := 1
    δ₅ := 2⁻¹ ^ 21 * 1
    δ₀_pos := one_pos, δ₂_pos := one_pos, δ₆_pos := one_pos, δac_pos := one_pos
    δD_pos := one_pos, θΓ_pos := one_pos, δU_pos := one_pos, θU_pos := one_pos
    δI_pos := one_pos, δ₅_pos := by positivity }
  { rates := ρ, c₁₂ := 1, C₁₉ := 1, δ₅_eq := rfl, c₁₂_pos := one_pos
    C₁₉_nonneg := zero_le_one
    actionFluctuationRadius := fun _ ↦ 1, actionFluctuationRadius_pos := fun _ ↦ one_pos
    data := fun _ eMc ↦ ⟨L, hL, ρ, 200 * L, 1, 1, (L : ℝ) ^ eMc⟩
    threshold := fun _ _ ↦ 1
    data_rates := fun _ _ ↦ rfl, data_L := fun _ _ ↦ rfl, data_Mc := fun _ _ ↦ rfl
    threshold_pos := fun _ _ ↦ one_pos }

end LocalisationNumbers

/-! ### The existence of the field -/

/-- **Uniform real radius at the common scale** (Core `eq:coordinates-constant`,
`prop:action-fluctuation`). The chosen exponent and separation come from the
starting chart of `lem:nearby-critical`. Its output regularity can be made as
small as `K.a₀v` after `K` has been fixed. -/
theorem exists_realisesBlockField [NeZero N] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (W : LocalisationWalkConstants L)
    {ρ : ℝ} (hs : HasCriticalBalls hG L W.w ρ) (K : MinimiserConstants G r L) :
    ∃ a₈ c : ℝ, 0 < a₈ ∧ 0 < c ∧
      ∀ (eMc : ℕ) {C : CubeSystem} {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n}
        {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ)
        {κ ε₁ : ℝ}, 1 ≤ n →
        S.IsLocalisationSetting K hr hG eMc (W.criticalData ρ eMc) c κ ε₁ →
        ∀ D : StepLocalisationChart S hG κ, D.AtBackground W →
          D.RealisesBlockField (min (W.c₁₂ / Real.sqrt N * Real.exp (-(112 * κ))) a₈) := by
  obtain ⟨a, ha, ball⟩ := hs K.a₀v K.a₀v_pos
  let a₈ := min a (min (Real.log 2) (K.a₁v / 16))
  let c := min a (K.a₁v / 4) / K.B₃
  have hN := NeZero.pos N
  have hp : 0 < Real.sqrt N := by positivity
  have := K.a₁v_pos
  have := K.B₃_pos
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨a₈, c, by unfold a₈; positivity, hc, ?_⟩
  intro eMc C H n ℓ hk σ S κ ε₁ hn h D hd
  have he := (le_div_iff₀ K.B₃_pos).mp (h.le_threshold hc.le)
  rw [mul_comm ε₁] at he
  obtain ⟨A⟩ := hd.criticalBall ball h hn (he.trans (min_le_left _ _))
  have hb : 16 * a₈ ≤ K.a₁v :=
    (le_div_iff₀' (by norm_num)).1 ((min_le_right _ _).trans (min_le_right _ _))
  refine realisesBlockField_of_criticalBall h hn (by linarith [(le_min_iff.mp he).2]) hb
    ((min_le_right _ _).trans (min_le_left _ _)) (min_le_left _ _) hd A ?_
  intro B hB hb'
  refine hd.field_one (lt_of_lt_of_le zero_lt_one h.one_le_κ₁) A
    (ε := W.c₁₂ / Real.sqrt N * Real.exp (-(112 * κ))) ?_
    (fun μ x ↦ G.lie_subset_lieC (hB μ x)) (hb'.trans_le (min_le_min le_rfl (min_le_left _ _)))
  rw [hd.radius, Real.exp_neg]
  exact le_of_eq (by field_simp)

/-- **The chart at positive order** ([WL] `sec:localisation-expansion` (a′),
Core `prop:parameter-field`, `prop:action-fluctuation`, `thm:background-field`(iii)).
Upstream's `parameter_field` gives `c₁₂`, `C₁₉` only after the walk exponent `mM` is fixed.
Choose the critical exponent above the cutoff of `exists_analyticLocalisationChart`
before `K`, `eMc` and the step. The data also ensure the separation for that exponent.
The block-size data and threshold may depend on `K` and `eMc`.

The grid is that of the full old sequence. The families give expansions of the
three operators at the background. The comparisons of the constants are on the
Lie algebra. The real identification at one is required only within the matrix ball
and the radius for `K` of Core `eq:coordinates-constant`. -/
theorem exists_stepLocalisationChart [NeZero N] [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ P : LocalisationNumbers G r L,
      ∀ (K : MinimiserConstants G r L) (eMc : ℕ) {C : CubeSystem} {H : HistoryTests C G} {n : ℕ}
        {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
        (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {κ₁ ε₁ : ℝ}, 1 ≤ n →
        S.IsLocalisationSetting K hr hG eMc (P.data K eMc) (P.threshold K eMc) κ₁ ε₁ →
          ∃ D : StepLocalisationChart S hG κ₁, D.θ / 2 = P.rates.δ₅ ∧ P.c₁₂ ≤ D.c₁₂ ∧
            D.C₁₉ ≤ P.C₁₉ ∧ D.RealisesBlockField (P.forMatrices.moveRadius K κ₁) := by
  by_cases hodd : Odd L
  · let R₀ := Lattices.SeqDom.torus L hodd (by omega)
    obtain ⟨w₀, hw₀⟩ := exists_analyticLocalisationChart hr hG R₀ hL
    obtain ⟨w, ρ, hw, hs⟩ := exists_criticalBall hG L w₀
    obtain ⟨W, c, rfl, hc, hchart⟩ := hw₀ w hw
    choose a₈ d ha₈ hd hrealise using exists_realisesBlockField hr hG W hs
    let P : LocalisationNumbers G r L := {
      rates := W.rates, c₁₂ := W.c₁₂, C₁₉ := W.C₁₉
      δ₅_eq := W.δ₅_eq, c₁₂_pos := W.c₁₂_pos, C₁₉_nonneg := W.C₁₉_nonneg
      actionFluctuationRadius := a₈, actionFluctuationRadius_pos := ha₈
      data := fun _ ↦ W.criticalData ρ, threshold := fun K _ ↦ min (W.threshold c K) (d K)
      data_rates := fun _ _ ↦ rfl, data_L := fun _ _ ↦ rfl, data_Mc := fun _ _ ↦ rfl
      threshold_pos := fun K eMc ↦ lt_min (W.threshold_pos hc K) (hd K) }
    refine ⟨P, ?_⟩
    intro K eMc C H n ℓ hk σ S κ₁ ε₁ hn h
    have h' : S.IsLocalisationSetting K hr hG eMc (W.data eMc) (P.threshold K eMc) κ₁ ε₁ :=
      { h with isBlockSize := (LocalisationWalkConstants.criticalData_spec
          (W := W) (ρ := ρ) h.isBlockSize).1 }
    obtain ⟨D, hD⟩ := hchart K eMc S hn (h'.mono (min_le_left _ _))
    exact ⟨D, congrArg (· / 2) hD.rate, hD.radius.ge, hD.bound.le,
      hrealise K eMc S hn (h.mono (min_le_right _ _)) D hD⟩
  refine ⟨LocalisationNumbers.forEmptySetting (by omega), ?_⟩
  intro K eMc C H n ℓ hk σ S κ₁ ε₁ hn hS
  exact (hodd (hS.minimiserSetting.L_eq ▸ C.odd_L)).elim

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
the localisation expansion of the step with the radii `R = e^{κ₁}`, `ε = c₁₂e^{-112κ₁}`,
`εᵣ = min(ε, a₈(K))` and the constant `C_𝐇 = 4C₁₉c₁(½, δ₅)e^{112κ₁}` (`LocalisationNumbers.Holds`).

Only (a′) uses `εᵣ` (Core `eq:coordinates-constant`). The earlier one-radius statement
was false for U(1) at order one, since shrinking `a₁v` makes the minimiser jump to
the default configuration along a single bond perturbation inside the ball.

The choice of chart and (a′) at positive order are in `exists_stepLocalisationChart`.
`StepLocalisationChart.exists_isLocalisationField` gives (b), (c) from the chart. At order
zero `lem:step-field`(ii) requires a higher scale, so we use the explicit field of [WL].
The same numbers work in both cases by `LocalisationNumbers.forMatrices`. -/
theorem exists_stepLocalisationField [NeZero N] [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ P : LocalisationNumbers G r L, P.Holds hr hG := by
  obtain ⟨P, hchart⟩ := exists_stepLocalisationChart hr hG hL
  refine ⟨P.forMatrices, ?_⟩
  intro K eMc C H n ℓ hk σ S κ₁ ε₁ hS
  have hε : 0 < P.forMatrices.fieldRadius κ₁ :=
    mul_pos P.forMatrices.c₁₂_pos (Real.exp_pos _)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact hS.exists_isLocalisationField_zero hε
      (P.two_mul_exp_le_forMatrices_fieldConst (by omega) (zero_le_one.trans hS.one_le_κ₁))
  obtain ⟨D, hδ, hc, hC, hmove⟩ := hchart K eMc S hn hS
  have he : Real.sqrt N * P.forMatrices.fieldRadius κ₁ = P.fieldRadius κ₁ := by
    rw [LocalisationNumbers.fieldRadius, LocalisationNumbers.forMatrices_c₁₂, ← mul_assoc,
      mul_div_cancel₀ _ (Real.sqrt_pos.2 (by exact_mod_cast NeZero.pos N)).ne']
    rfl
  refine D.exists_isLocalisationField ?_ ?_ (zero_lt_one.trans_le hS.one_le_κ₁) hε hmove
  · rw [he, LocalisationNumbers.fieldRadius, Real.exp_neg, mul_left_comm,
      mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
    exact hc
  · have heq : D.T.toContSeq.c1 (1 / 2) (D.θ / 2) = summationC1 L (1 / 2) P.rates.δ₅ := by
      rw [← summationC1_eq_c1, show D.T.toContSeq.L = L from
        D.L_eq.trans hS.minimiserSetting.L_eq, hδ]
    rw [heq, mul_right_comm, mul_right_comm (4 * D.C₁₉), mul_assoc 4]
    have hC' : D.C₁₉ * Real.sqrt N ≤ P.forMatrices.C₁₉ :=
      le_max_of_le_left (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC' (by norm_num)) (summationC1_nonneg _ _ _))
        (Real.exp_pos _).le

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
    {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ c > (0 : ℝ), ∀ {eMc : ℕ} {D : RetainedSmallField.BlockSizeData} {C : CubeSystem}
      {H : HistoryTests C G} {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
      (S : H.BoundaryChangeStep K.eM₁ K.R₂ σ) {c' κ₁ ε₁ : ℝ},
      S.IsLocalisationSetting K hr hG eMc D c' κ₁ ε₁ → ∀ ⦃ε a₈ : ℝ⦄, ε₁ ≤ H.newDataConstant ε →
        H.newDataConstant ε ≤ c →
        (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤ unitFixedRadius H.cubeTest.r C.L →
        S.IsCoordinateStep ε a₈ := by
  obtain ⟨c, hc, hS⟩ := HistoryTests.exists_isCoordinateStep K hr hG
  refine ⟨c, hc, fun {eMc _ C H n _ _ _} S _ _ _ hset ε a₈ hε₁ hε ha₈ ↦ ?_⟩
  exact hS H hset.minimiserSetting hset.usesMeanTransports S hε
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
    ∃ P : LocalisationNumbers G r L, P.Holds hr hG ∧ P.IsCoordinateThreshold hr hG := by
  obtain ⟨P, hP⟩ := exists_stepLocalisationField hr hG hL
  choose c hc hcoord using fun K : MinimiserConstants G r L ↦
    exists_isCoordinateStep_of_isLocalisationSetting K hr hG
  exact ⟨P.capThreshold c hc, hP.capThreshold hc, fun K _ _ _ _ _ _ _ S _ _ hS _ _ hε₁ hε ha₈ ↦
    hcoord K S hS hε₁ (hε.trans (min_le_right _ _)) ha₈⟩

end WilsonLoop

end CoreLean
