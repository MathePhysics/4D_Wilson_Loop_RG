module

public import CoreLean.WilsonLoop.Core.BoxBackground
public import CoreLean.WilsonLoop.Core.FreeDataExistence
public import CoreLean.WilsonLoop.Core.StepConstants
public import CoreLean.WilsonLoop.Core.TreatedBoxRegion
public import CoreLean.WilsonLoop.Proof.HistoryDensity

/-!
# The numbers of the operation of the run: `s = c₉ M^{-10}`, `M₀`, `β = 3/80`

The data of the `𝐑`-operation of a run (`RunData.op`, `ROperationParams`) and the smallness `s`
of the critical sets of the box measures (`RunData.s`) are numbers which the Core fixes from
the numbers of its propositions on the box of a treated component:

* the smallness `s = c₉ M^{-10}` of the extensions of `prop:free-data`, at which the critical
  fields of the box form a closed set (`MinimiserConstants.IsCriticalClosedConstants`) and the
  backgrounds `V^r_Λ` of `prop:box-general` are defined (for the number `c₉` see the
  implementation notes);
* `M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}` (Core, the remark after `lem:box-cutoffs`), at which
  the cut-offs of `eq:box-weight` equal one in a component of the first class, with the number
  `B₈` of `prop:free-data`, the number `C₁₄` of `prop:box-general` and the size `𝗇` of the
  matrices of `G`;
* the constant `β` of the thresholds of the cascade (`def:cascade`), `β = 3/80` ([WL]
  `app:constants`, stage 0; Core `sec:constants`).

This file names these numbers and the predicate which pins them in run data.

## Main definitions

* `MinimiserConstants.BoxConstants`: numbers `c₉`, `B₈` of `prop:free-data` (with an admissible
  `c₉`, see the implementation notes) at which the critical small fields form a closed set, with
  numbers `c₁₀`, `C₁₄` of `prop:box-general` for them;
  `BoxConstants.smallness` (`c₉ M^{-10}`) and `BoxConstants.cutoffScale` (`M₀`).
* `wlCascadeBeta`: the constant `β = 3/80` of the cascade.
* `ROperationParams.witness`: data of the operation with given width and `a_⋆` and with
  `β = 3/80`; its depth, thresholds and `M₀` are placeholders.
* `RunNumbers`, `RunData.HasRunNumbers`: the numbers of a run which the conditions on the smallness
  of `γ` in the existence of the run data do not read, and that run data have them.
* `RunData.HasCoreNumbers`: the run data have `s = c₉ M^{-10}`, `M₀` and `β = 3/80` at every order,
  for numbers of the box of their numbers of `thm:minimiser`.
* `RunData.withCoreNumbers`: the run data with these numbers in place of their own.

## Main statements

* `MinimiserConstants.eventually_nonempty_boxConstants`: the numbers of the box exist
  (from `exists_isFreeDataConstants_isCriticalClosedConstants` and `box_general`) for the numbers of
  `thm:minimiser` beyond some thresholds and every large block size `M_c`;
  `ZeroCouplingSetting.exists_eventually_nonempty_boxConstants`: so they do at the settings of the
  construction, for `M_c` beyond a function of these numbers.
* `RunData.hasCoreNumbers_withCoreNumbers`,
  `ParameterConstants.TubeSetting.IsRunData.withCoreNumbers`,
  `RunData.isStepNumbers_withCoreNumbers_iff`: the run data with these numbers have them, and are
  run data of the tube with the Core's hypotheses of the steps whenever the given ones are: the
  pin costs nothing, since neither `IsRunData` nor `IsStepNumbers` reads `s`, `M₀` or `β`.
* `RunData.HasCoreNumbers.isBoxWeightMeasurable`: at the pinned `s`, the measures of the box of
  every small and old component are Borel in the outer field
  (one of the hypotheses of `lem:r-integrals`,
  `CoreTerm.IsRIntegralsSetting.isBoxWeightMeasurable`).

## Implementation notes

* **The numbers of the box are characterised, not computed.**  The Core's `c₉`, `B₈`, `c₁₀`, `C₁₄`
  are numbers whose existence its proofs give; here they are any numbers with the properties of
  `prop:free-data` (with the closedness of the critical fields) and `prop:box-general`, which may
  depend on the numbers `K` of `thm:minimiser` and on the block size `M_c` (the Core fixes them as
  functions of `L` and `G`).
* **The number `c₉` is an admissible one, not the Core's.**  The `c₉` of
  `MinimiserConstants.IsFreeDataConstants` plays two parts: the constant `c_box` of
  `prop:free-data` (`eq:free-data-smallness`) and the explicit
  `c₉ = min {1/(4L⁴), r_G/4, r_G/(32πL⁴(2 + K₁)), 1/(π²L⁴(C_Ψ + 4))}` of `lem:central-bond`,
  which bounds the small extensions.  Its admissible values are closed downwards, so the pin
  `s = c₉ M^{-10}` fixes only `0 < s ≤ c_max M^{-10}`, for the largest admissible `c_max`, not the
  Core's value of `s`.  The lemma is `exists_norm_unitCentralBond_sub_one_le`
  (`Core/CentralBondAverage.lean`); its `c₉` too is given by an existence statement, so that it does
  not pin the number to the explicit formula.
* **`β = 3/80` is the `β` of the cascade.**  [WL] `app:constants` (stage 0) fixes the constant of
  the layer factors `1 - β(1 - 2^{-(j-n)})` of the pairs of several scales (Core
  `def:evaluation-pairs`) to `3/80`; the Core's table of constants (`sec:constants`) lists this `β`
  as the number `0 < β ≤ 1/4` of the operation (`sec:r-operation`), which is the `β` of the
  thresholds `1 - β(1 - 2^{-(j-i+1)})` of `def:cascade`.  The two are one number.

## References

* Core `prop:free-data`, `prop:box-general`, `lem:box-cutoffs` and the remark after it,
  `def:cascade`, `def:box-weight`, `lem:r-integrals`, `sec:constants`.
* [WL] `app:constants` (stage 0), `def:construction`.
-/

@[expose] public section

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The numbers of the box -/

namespace MinimiserConstants

variable {r : ℝ} {L : ℕ} (K : MinimiserConstants G r L) (hr : G.IsLogRadius r) (hG : G.LieInput)
  (eMc : ℕ)

/-- **The numbers of the box of a treated component** (Core `prop:free-data`, `prop:box-general`),
at the numbers `K` of `thm:minimiser` and the block size `M_c = L^{eMc}`: numbers `c₉ > 0`,
`B₈ ≥ 1` of `prop:free-data` at which the critical small fields form a closed set
(`IsCriticalClosedConstants`), and numbers `c₁₀ > 0`, `C₁₄` of `prop:box-general` for them. -/
structure BoxConstants where
  /-- An admissible number `c₉` of `prop:free-data` (`c_box` and the `c₉` of `lem:central-bond`
  at once; admissible values are closed downwards). -/
  c₉ : ℝ
  /-- The number `B₈` of `prop:free-data`. -/
  B₈ : ℝ
  /-- The number `c₁₀` of `prop:box-general`. -/
  c₁₀ : ℝ
  /-- The number `C₁₄` of `prop:box-general`. -/
  C₁₄ : ℝ
  isFreeDataConstants : K.IsFreeDataConstants hr hG eMc c₉ B₈
  isCriticalClosedConstants : K.IsCriticalClosedConstants hr hG eMc c₉
  isBoxGeneralConstants : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄

variable {K hr hG eMc}

/-- **The numbers of the box exist** for the numbers `K` of `thm:minimiser` beyond some thresholds
(`orbitRegime`) and every block size `M_c` which is large in terms of `K`
(`exists_isFreeDataConstants_isCriticalClosedConstants`, `box_general`). -/
theorem eventually_nonempty_boxConstants [ConnectedSpace G.carrier] (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∀ᶠ eMc in Filter.atTop,
      Nonempty (K.BoxConstants hr hG eMc) := by
  filter_upwards [exists_isFreeDataConstants_isCriticalClosedConstants hr hG hL,
    eventually_isMinimalOrbit] with K h hK
  filter_upwards [h, K.eventually_le_blockSize (K.R₂ * K.M₁)] with eMc ⟨_, _, h₁, h₂⟩ hMc
  obtain ⟨_, _, h₃⟩ := box_general hr hG K hK eMc hMc h₁
  exact ⟨⟨_, _, _, _, h₁, h₂, h₃⟩⟩

namespace BoxConstants

variable (b : K.BoxConstants hr hG eMc)

theorem c₉_pos : 0 < b.c₉ :=
  b.isFreeDataConstants.pos

theorem one_le_B₈ : 1 ≤ b.B₈ :=
  b.isFreeDataConstants.one_le

theorem c₁₀_pos : 0 < b.c₁₀ :=
  b.isBoxGeneralConstants.pos

/-- **The smallness `s = c₉ M^{-10}`** of the extensions of `prop:free-data` at the block size
`M`, the smallness of the critical sets of the box measures (Core `def:box-background`,
`def:box-weight`), for the admissible number `c₉` of the box (not the Core's explicit value, see
the module docstring). -/
def smallness (M : ℝ) : ℝ :=
  b.c₉ * M⁻¹ ^ 10

theorem smallness_pos {M : ℝ} (hM : 0 < M) : 0 < b.smallness M :=
  mul_pos b.c₉_pos (by positivity)

/-- **The number `M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}` of the operation** (Core, the remark
after `lem:box-cutoffs`), for matrices of size `𝗇` and the block size `M`: with it the cut-offs of
`eq:box-weight` equal one in a component of the first class. -/
def cutoffScale (n : ℕ) (M : ℝ) : ℝ :=
  max (4 * b.C₁₄ * M ^ 7) (4.4 * 10 ^ 8 * √n * b.B₈ * M ^ 9)

theorem le_cutoffScale_left (n : ℕ) (M : ℝ) : 4 * b.C₁₄ * M ^ 7 ≤ b.cutoffScale n M :=
  le_max_left _ _

theorem le_cutoffScale_right (n : ℕ) (M : ℝ) :
    4.4 * 10 ^ 8 * √n * b.B₈ * M ^ 9 ≤ b.cutoffScale n M :=
  le_max_right _ _

theorem cutoffScale_pos {n : ℕ} (hn : 0 < n) {M : ℝ} (hM : 0 < M) : 0 < b.cutoffScale n M := by
  have := b.one_le_B₈
  refine lt_of_lt_of_le ?_ (b.le_cutoffScale_right n M)
  have : (0 : ℝ) < √n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  positivity

end BoxConstants

end MinimiserConstants

/-- **The numbers of the box exist at the settings of the construction** ([WL] `app:constants`,
stage 2) for every block size `M_c` beyond a function `f` of the log radius and the numbers of
`thm:minimiser`. The block size of the results of the Core on a step can be chosen beyond `f`
(`ZeroCouplingSetting.eventually_exists_fitsStepConstants`). -/
theorem ZeroCouplingSetting.exists_eventually_nonempty_boxConstants (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (L : ℕ) :
    ∃ f : (Σ r, MinimiserConstants G r L) → ℕ, ∀ᶠ P in wlRegime G L, ∀ eMc ≥ f ⟨P.r, P.K⟩,
      Nonempty (P.K.BoxConstants P.isLogRadius G.lieInput_of_compactSpace eMc) := by
  by_cases hL : 28 ≤ L
  · exact exists_eventually_of_orbitRegime fun _ _ ↦
      MinimiserConstants.eventually_nonempty_boxConstants hL
  · exact ⟨0, .of_forall fun P ↦ absurd P.twentyEight_le_L hL⟩

/-! ### The constant of the cascade -/

/-- **The constant `β = 3/80` of the cascade** ([WL] `app:constants`, stage 0: the constant of the
layer factors `1 - β(1 - 2^{-(j-n)})`; Core `sec:constants`, where it is the number `β` of the
operation and of `def:cascade`): the largest value with `(1 + 4β) κ ≤ 23κ/20`, the rate which a
step gives to the terms it creates. -/
def wlCascadeBeta : ℝ :=
  3 / 80

theorem wlCascadeBeta_pos : 0 < wlCascadeBeta := by
  norm_num [wlCascadeBeta]

/-- `β = 3/80 ≤ 1/4`, the condition of the operation (Core `sec:treated-regions`). -/
theorem wlCascadeBeta_le : wlCascadeBeta ≤ 1 / 4 := by
  norm_num [wlCascadeBeta]

/-! ### The numbers of the operation of a run -/

/-- **Data of the operation with a given width and a given `a_⋆`**, and `β = 3/80`.  The depth, the
thresholds `δ'_i` and `M₀` have the value `1`, which is not the Core's: on a tube the first two are
replaced by the parameters of the tube (`ParameterConstants.TubeSetting.runData`), and `M₀` by
`MinimiserConstants.BoxConstants.cutoffScale` in the run data with the Core's numbers
(`RunData.withCoreNumbers`).

The width and `a_⋆` enter the densities, and no value is chosen here: the Core takes for the width
of the order `n` that of the fresh density of this order (`def:treated-components`(v), the remark
before `prop:step-locality`, `CubeSystem.freshWidth`), and `a_⋆ ≤ a_∘ ≤ a^v_1 / (8 B₃)`
(`eq:a-star`), and [WL] `app:constants`, stage 5, further `a_⋆ ≤ c_⋆ e^{-224 κ₁}`.  For `a_⋆ ≥ 1`
the test of the regularity of the data with the constant `2 a_⋆` would be empty. -/
def ROperationParams.witness (width : ℕ) (hw : 3 ≤ width) {aStar : ℝ} (ha : 0 < aStar) :
    ROperationParams where
  depth := 1
  one_le_depth := le_rfl
  width := width
  three_le_width := hw
  δ' _ := 1
  δ'_pos _ := one_pos
  β := wlCascadeBeta
  β_pos := wlCascadeBeta_pos
  β_le := wlCascadeBeta_le
  M₀ := 1
  M₀_pos := one_pos
  aStar := aStar
  aStar_pos := ha

/-- **The numbers of a run which the conditions on the smallness of `γ` in the existence of the run
data do not read** (`PreCouplingConstants.eventually_exists_isWLRun`): the rate `κ`
([WL] `app:constants`, stage 3), the radii `ρ`, `ρ̄` and the number `θ` of the collection (Core
`def:collection`, `def:evaluation-pairs`), the factor `f_R` and the common radii `θ_i`, `𝔡_i` of
the boundary and relic terms (Core `def:density`(v); `thm:step-density` takes
`θ_i = c_θ g_{i-1}/ε_{i-1}`, `𝔡_i = c_h g_{i-1}²/ε_{i-1}`, `DensityConstants.HasCouplingRadii`), and
the factor `K_m` of the second threshold of a step (Core `def:step-regions`(vi)).

They enter the densities, so the existence statements on the runs take them as arguments, for every
tube setting and after `γ`: the radii `ρ_i` are functions of the tube, whereas `κ`, `f_R`
and `K_m` are chosen before `γ`, which is a special case.  The width of the operation of every
order is not among them: the Core derives it from the scale, as the width of the fresh density of
this order (`CubeSystem.freshWidth`, the remark before `prop:step-locality`), and the run data of
the construction have it (`ParameterConstants.RunFamily.IsSettingRun`).

A result whose threshold for `γ` depends on one of these numbers has to bound the number before `γ`
in its own statement.  Known so far:

* `K_m`: Core `lem:inner-mean` asks `(π/2) K_m C₁₂ e^{-½ δ₃ L M R_{n+1}} ε_n ≤ ϑ_n`, a condition on
  `R_{n+1}` and so on `γ` (not formalised; the Core's `K_m` depends on `L` and `G` only);
* `κ`: `ZeroCouplingSetting.exists_regularTerms_level_chain` (Core `thm:small-field-step`;
  `sorry`), and `exists_regularTerms_fluctFunctional_chain` from it, choose `κ`, with the numbers
  `RegularFamilyNumbers`, before `γ`. -/
structure RunNumbers where
  /-- The rate `κ`. -/
  κ : ℝ
  /-- The radii of the collection. -/
  collection : CollectionRadii
  /-- The factor `f_R` of the spaces of the terms which a step creates (Core `def:density`). -/
  fR : ℝ
  /-- The radii of rotation `θ_i` of the boundary and relic terms (Core `def:density`(v)). -/
  rotationRadius : ℕ → ℝ
  /-- The radii `𝔡_i` of the boundary fields of the boundary and relic terms (Core
  `def:density`(v)). -/
  boundaryFieldRadius : ℕ → ℝ
  /-- The factor `K_m`. -/
  Km : ℝ≥0∞
  one_le_Km : 1 ≤ Km

namespace RunData

variable {C : CubeSystem} (𝔇 : RunData C G)

/-- **The run data have the numbers `R`.** -/
structure HasRunNumbers (R : RunNumbers) : Prop where
  /-- The rate of the constants is `κ`. -/
  κ_eq : 𝔇.c.κ = R.κ
  /-- The radii of the collection are those of `R`. -/
  collection_eq : 𝔇.c.collection = R.collection
  /-- The factor `f_R` is that of `R`. -/
  fR_eq : 𝔇.c.fR = R.fR
  /-- The radii of rotation are those of `R`. -/
  rotationRadius_eq : 𝔇.c.rotationRadius = R.rotationRadius
  /-- The radii of the boundary fields are those of `R`. -/
  boundaryFieldRadius_eq : 𝔇.c.boundaryFieldRadius = R.boundaryFieldRadius
  /-- The factor of the second threshold is `K_m`. -/
  Km_eq : 𝔇.Km = R.Km

/-- The numbers of the box at the numbers of `thm:minimiser` and the block size `M_c` of the
constants of the densities of the run data. -/
abbrev BoxConstants : Type :=
  𝔇.c.minimiser.BoxConstants 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc

/-- **The run data have the Core's numbers of the operation** (Core `prop:free-data`,
`prop:box-general`, the remark after `lem:box-cutoffs`, `def:cascade`; [WL] `app:constants`,
stage 0): for numbers `c₉`, `B₈`, `c₁₀`, `C₁₄` of the box at their numbers of `thm:minimiser`,
the smallness of the box measures is `s = c₉ M^{-10}`, and the operation of every order has
`M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}` and the constant `β = 3/80` of the cascade.  The number
`c₉` is any admissible one, so `s` is pinned only to `0 < s ≤ c_max M^{-10}` (module docstring). -/
structure HasCoreNumbers : Prop where
  /-- `s = c₉ M^{-10}` and `M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}` for numbers of the box. -/
  exists_boxConstants : ∃ b : 𝔇.BoxConstants,
    𝔇.s = b.smallness C.M ∧ ∀ j, (𝔇.op j).M₀ = b.cutoffScale N C.M
  /-- `β = 3/80`. -/
  op_β_eq : ∀ j, (𝔇.op j).β = wlCascadeBeta

/-- **The run data with the Core's numbers of the operation**: `s = c₉ M^{-10}`, `M₀` and
`β = 3/80` for the numbers `b` of the box, everything else unchanged.  The data of the operation
and `s` are those of the constants of the densities (`DensityConstants.op`,
`DensityConstants.boxSmallness`), so the constants change in these two fields only. -/
def withCoreNumbers (b : 𝔇.BoxConstants) : RunData C G :=
  { 𝔇 with
    c :=
      { 𝔇.c with
        op := fun j ↦
          { 𝔇.op j with
            β := wlCascadeBeta
            β_pos := wlCascadeBeta_pos
            β_le := wlCascadeBeta_le
            M₀ := b.cutoffScale N C.M
            M₀_pos := b.cutoffScale_pos (Nat.pos_of_neZero N)
              (by have := C.L_pos; exact_mod_cast pow_pos this C.eM) }
        boxSmallness := b.smallness C.M } }

variable (b : 𝔇.BoxConstants)

/-- The constants of the run data with the Core's numbers differ from the given ones in the data
of the operation and the number of the box backgrounds only. -/
theorem withCoreNumbers_c : (𝔇.withCoreNumbers b).c =
    { 𝔇.c with op := (𝔇.withCoreNumbers b).op, boxSmallness := b.smallness C.M } := rfl

@[simp] theorem withCoreNumbers_δ : (𝔇.withCoreNumbers b).δ = 𝔇.δ := rfl

@[simp] theorem withCoreNumbers_O : (𝔇.withCoreNumbers b).O = 𝔇.O := rfl

@[simp] theorem withCoreNumbers_Km : (𝔇.withCoreNumbers b).Km = 𝔇.Km := rfl

@[simp] theorem withCoreNumbers_s : (𝔇.withCoreNumbers b).s = b.smallness C.M := rfl

@[simp]
theorem withCoreNumbers_op_toOperationParams (j : ℕ) :
    ((𝔇.withCoreNumbers b).op j).toOperationParams = (𝔇.op j).toOperationParams :=
  rfl

@[simp] theorem withCoreNumbers_op_δ' (j : ℕ) : ((𝔇.withCoreNumbers b).op j).δ' = (𝔇.op j).δ' :=
  rfl

@[simp]
theorem withCoreNumbers_op_aStar (j : ℕ) :
    ((𝔇.withCoreNumbers b).op j).aStar = (𝔇.op j).aStar :=
  rfl

@[simp]
theorem withCoreNumbers_op_M₀ (j : ℕ) :
    ((𝔇.withCoreNumbers b).op j).M₀ = b.cutoffScale N C.M :=
  rfl

@[simp] theorem withCoreNumbers_op_β (j : ℕ) : ((𝔇.withCoreNumbers b).op j).β = wlCascadeBeta :=
  rfl

/-- The run data with the Core's numbers of the operation have them. -/
theorem hasCoreNumbers_withCoreNumbers : (𝔇.withCoreNumbers b).HasCoreNumbers :=
  ⟨⟨b, rfl, fun _ ↦ rfl⟩, fun _ ↦ rfl⟩

/-- **The numbers of the steps do not read the numbers of the operation**: the run data with the
Core's numbers of the operation satisfy the Core's hypotheses of a step exactly when the given ones
do (`IsStepNumbers` reads the constants, `O`, `K_m` and `δ̄` only). -/
theorem isStepNumbers_withCoreNumbers_iff {g : ℕ → ℝ} {n : ℕ} :
    (𝔇.withCoreNumbers b).IsStepNumbers g n ↔ 𝔇.IsStepNumbers g n :=
  ⟨fun h ↦ ⟨h.minimiserSetting, h.stepIdentityHyp, h.le_c₈, h.tail_le, h.usesMeanTransports,
      h.boundaryChange, h.ϑ_le, h.referenceFamily⟩,
    fun h ↦ ⟨h.minimiserSetting, h.stepIdentityHyp, h.le_c₈, h.tail_le, h.usesMeanTransports,
      h.boundaryChange, h.ϑ_le, h.referenceFamily⟩⟩

variable {𝔇}

/-- **At the pinned smallness, the measures of the box are Borel in the outer field** (Core
`def:box-weight`, implicit; ledger #669; `Label.IsSmallOld.isBoxWeightMeasurable`): for run data
with the Core's numbers of the operation, in the setting of `thm:minimiser` (a clause of
`IsStepNumbers`), the hypotheses `IsBoxWeightMeasurable` of every small and old component hold
at every isometry, for the data of every operation and the stages of every couplings.  This is
the clause `isBoxWeightMeasurable` of the hypotheses of `lem:r-integrals`
(`CoreTerm.IsRIntegralsSetting`). -/
theorem HasCoreNumbers.isBoxWeightMeasurable (h : 𝔇.HasCoreNumbers)
    (hS : 𝔇.c.historyTests.MinimiserSetting 𝔇.c.minimiser 𝔇.c.hr 𝔇.c.hG 𝔇.c.eMc) {n : ℕ}
    {ℓ : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
    (hX : ℓ.IsSmallOld P.toOperationParams X) (g : ℕ → ℝ)
    (R : SignedPerm (Fin 4)) : ℓ.IsBoxWeightMeasurable P X (𝔇.c.stageNumbers g) R 𝔇.s := by
  obtain ⟨⟨b, hs, -⟩, -⟩ := h
  have hM : (0 : ℝ) < C.M := by have := C.L_pos; exact_mod_cast pow_pos this C.eM
  rw [hs]
  exact hX.isBoxWeightMeasurable hS b.isCriticalClosedConstants (b.smallness_pos hM).le
    le_rfl R

end RunData

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}

/-- **The run data of a tube with the Core's numbers of the operation are run data of the tube**:
`IsRunData` does not read `s`, `M₀` or `β`. -/
theorem IsRunData.withCoreNumbers (h : S.IsRunData 𝔇) (b : 𝔇.BoxConstants) :
    S.IsRunData (𝔇.withCoreNumbers b) :=
  ⟨h.ε_eq, h.ϑ_eq, h.κs_eq, h.α₀_eq, h.α₁_eq, h.depth_eq, h.δ'_eq, h.δ_eq, h.isOldTestsConstants,
    h.one_le_Km⟩

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
