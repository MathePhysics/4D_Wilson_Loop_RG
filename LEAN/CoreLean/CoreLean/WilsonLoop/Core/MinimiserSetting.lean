module

public import CoreLean.WilsonLoop.Core.MinimiserCollar
public import CoreLean.WilsonLoop.Core.NewDataConstant

/-!
# The setting of `thm:minimiser` for the tests of a history

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) chooses, in `thm:minimiser`, numbers `M₁`,
`R₂`, `a^v_0`, `a^v_1`, `B₃` depending on `L` and `G` only, at which the minimal configurations of
the supports of the sequences of domains form one orbit; from `def:cube-minimiser` on, the tests
of the steps are formed with these numbers and a block size `M_c` with `L R₂ M₁ ≤ M_c ≤ M₂`
(`eq:layer-condition`, `def:parameters`), and `lem:old-tests`, `prop:boundary-change` and
`thm:step-identity` are stated in this setting.  This file states the setting for a history of
tests (`HistoryTests.MinimiserSetting`) and draws from it what the step needs beyond
`lem:old-tests`: the minimisers in the axial gauge are Borel functions of the data, on the cubes
of the tests and on every support of a sequence of the label of a step, so that the deviation
tests and the fields `V^{(n)}` are Borel functions of the fields.

## Main definitions

* `CoreLean.WilsonLoop.HistoryTests.MinimiserSetting`: the setting of `thm:minimiser` for the tests
  `H`: numbers `K` at which `thm:minimiser` holds (`MinimiserConstants.IsMinimalOrbit`), and
  plaquette tests which are those of `K` and `M_c`.

## Main statements

* `MinimiserConstants.IsMinimalOrbit.minimiserHyp`: the hypotheses for uniqueness, measurability and
  continuity up to gauge (`DomainSeq.MinimiserHyp`) hold on every support of every sequence
  which fits the numbers; `IsMinimalOrbit.measurable_axialMinimiser`,
  `IsMinimalOrbit.measurable_axialMinimiser_cubeSeq`: the minimiser is then a Borel function of
  the data, also for the problem of a cube (`IsMinimalOrbit.minimiserHyp_cubeSeq`).
* `MinimiserConstants.IsMinimalOrbit.minimiserSetting`: the setting for every large block size.
* `HistoryTests.MinimiserSetting.holds`: in the setting, the numbers of `lem:old-tests`
  (`MinimiserConstants.IsOldTestsConstants`) give its conclusion for the tests, if their transport
  rule is `ax` or `m` (`HistoryTests.UsesAxialOrMeanTransports`).
* `HistoryTests.MinimiserSetting.minimiserHyp_cubeSeq`, `.test_eq_of_isMinimal`: the hypotheses of
  `thm:minimiser` for the problem of each cube of the tests, and the plaquette test of a cube as the
  plaquette value of every minimal field where the data are regular.
* `HistoryTests.MinimiserSetting.isAxialMinimiserDefined_of_test_ne_top`,
  `.test_eq_cubeTestValue_axialMinimiser`: where the plaquette test of a cube is finite, its minimal
  configuration in the axial gauge is defined, and the test is its plaquette value.
* `HistoryTests.MinimiserSetting.measurable_deviation`, `.measurable_deviationTestProduct`,
  `.measurable_stepZeta`: the deviation tests, their products and the weight `ζ(Ω^c_{n+1})` are
  Borel functions of the fields.
* `HistoryTests.MinimiserSetting.measurable_axialMinimiser`, `.measurable_evaluationField`: on a
  support of a sequence of a label, the minimiser and the field `V^{(n)}` are Borel functions of
  the data.
* `HistoryTests.MinimiserSetting.minimiserHyp`: the hypotheses of `thm:minimiser` on the supports of
  every sequence with a block size at least `M_c`; `.localisedSupport`,
  `.minimiserHyp_localisedSeq`: the case of the localised sequences; `.axialMinimiser_mem`: the
  minimiser for regular data is regular and has the data.
* `HistoryTests.MinimiserSetting.isAxialGauge_stepBackgroundField`: for regular data the background
  is in the axial gauge; `.stepEvaluationField_apply_of_mem_layerBonds`: `V^{(n)} = V_n` on the
  layer `Γ_n` of the new sequence of a step.
* `HistoryTests.MinimiserSetting.newDataConstant_le_a₁v`: the choice of `c₈` in the setting.

## Implementation notes

The setting is the one in which `MinimiserConstants.IsOldTestsConstants` states `lem:old-tests`
(`HistoryTests.UsesMinimiserConstants`, `Core/MinimiserTests.lean`), with the conditions
`R₂ M₁ ≤ M_c ≤ M₂` of `box_general` and `box_background`.  The connectedness of the group, the
Core's standing assumption (`sec:group`), is not part of the setting: the statements which use
it take the typeclass `[ConnectedSpace G.carrier]` (the convention of
`WilsonLoop/GaugeGroup/Connected.lean`).  The statements of this file do not use it: given
`MinimalOrbit` (`thm:minimiser`, which `exists_isMinimalOrbit` proves for a connected group), the
uniqueness in the axial gauge and the measurability of the minimiser follow with no use of it.
The Core's `M_c ≥ L R₂ M₁` is stronger than `M_c ≥ R₂ M₁`, which is what the measurability needs.

## References

* Core, `thm:minimiser`, `def:cube-minimiser`, `eq:layer-condition`, `def:parameters`,
  `lem:old-tests`, `thm:step-identity`.
-/

@[expose] public section

open Finset

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid

variable {N : ℕ}

/-! ### The minimiser at the numbers of `thm:minimiser` -/

namespace MinimiserConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ} {L : ℕ}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}

/-- **Uniqueness and continuity up to gauge at the numbers of `thm:minimiser`.**
For every sequence which fits these numbers and every support, `IsMinimalOrbit` supplies
`MinimalOrbit`. The support gives the collar of `prop:constraint-chart`(v). Together with
`4L ≤ RM` this gives both containments for uniqueness (`DomainSeq.MinimiserHyp.of_collar`).
The numerical bounds follow from `MinimiserConstants.Fits` and `MinimiserConstants`. -/
theorem IsMinimalOrbit.minimiserHyp (h : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hK : K.Fits D)
    {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) :
    D.MinimiserHyp hr W.sites hG K.a₀v K.a₁v K.B₃ :=
  DomainSeq.MinimiserHyp.of_collar hK.four_mul_L_le
    (W.hasCollar hK.two_le_R₂_mul) (h.minimalOrbit hK W)
    K.a₁v_pos.le K.a₀v_pos.le hK.a₀v_le_regAvgSmallConst
    (hK.L_eq ▸ K.B₃_mul_a₁v_le_criticalMarginConst)

/-- **The minimiser is a Borel function of the data at the numbers of `thm:minimiser`**, on every
support of every sequence which fits them. -/
theorem IsMinimalOrbit.measurable_axialMinimiser (h : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hK : K.Fits D)
    {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) (𝔱 : TransportRule G S) :
    Measurable (axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v) :=
  (h.minimiserHyp hK W).measurable_axialMinimiser 𝔱

/-- **The hypotheses of the uniqueness of the minimiser hold for the problem of a cube** (Core,
`def:cube-minimiser`(ii), `thm:minimiser`), at the numbers of `thm:minimiser`, for
`R₂ M₁ ≤ M_c ≤ M₂`: `IsMinimalOrbit.minimiserHyp` for the minimal sequence of `□^{∼4}`, of which
`□^{∼4}` is a support (`cubeSeqSupport`). -/
theorem IsMinimalOrbit.minimiserHyp_cubeSeq (h : K.IsMinimalOrbit hr hG) {C : CubeSystem}
    (hL : C.L = L) {eMc : ℕ} {heMc : eMc ≤ C.mT} (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc)
    (hM₂ : eMc ≤ C.eM₂) {j : ℕ} {hj : j ≤ C.k} (c : (C.s j hj).Idx) :
    (cubeSeq C eMc K.M₁ heMc j hj c).MinimiserHyp hr (cubeSupport C j hj c 4) hG K.a₀v K.a₁v
      K.B₃ := by
  have hK := fits_cubeSeq (heMc := heMc) (hj := hj) (c := c) hL hMc
  subst hL
  exact h.minimiserHyp hK (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hK)
    (cubeSeqSupport C K.R₂_pos hMc hM₂)

/-- **The minimiser of the problem of a cube is a Borel function of its data** (Core,
`def:cube-minimiser`(ii)), at the numbers of `thm:minimiser`, for `R₂ M₁ ≤ M_c ≤ M₂`. -/
theorem IsMinimalOrbit.measurable_axialMinimiser_cubeSeq (h : K.IsMinimalOrbit hr hG)
    {C : CubeSystem} (hL : C.L = L) {eMc : ℕ} {heMc : eMc ≤ C.mT}
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {j : ℕ}
    {hj : j ≤ C.k} (c : (C.s j hj).Idx) (𝔱 : TransportRule G C.toScales) :
    Measurable (axialMinimiser hr (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) hG 𝔱
      K.a₀v K.a₁v) :=
  (h.minimiserHyp_cubeSeq hL hMc hM₂ c).measurable_axialMinimiser 𝔱

/-- **`R₂ M₁ ≤ M_c` beyond a bound**: `R₂ M₁ = R₂ L^{eM₁} ≤ L^{eMc}` for `eMc ≥ eM₁ + R₂`, as
`R₂ ≤ L^{R₂}`.  The Core takes `M_c ≥ L R₂ M₁` (`eq:layer-condition`). -/
theorem R₂_mul_M₁_le_pow (K : MinimiserConstants G r L) {eMc : ℕ} (h : K.eM₁ + K.R₂ ≤ eMc) :
    K.R₂ * K.M₁ ≤ L ^ eMc :=
  calc K.R₂ * K.M₁ ≤ L ^ K.R₂ * L ^ K.eM₁ :=
        Nat.mul_le_mul_right _ (Nat.lt_pow_self K.one_lt_L).le
    _ = L ^ (K.eM₁ + K.R₂) := by rw [← pow_add, Nat.add_comm]
    _ ≤ L ^ eMc := Nat.pow_le_pow_right K.L_pos h

end MinimiserConstants

/-! ### The setting of a history -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  (H : HistoryTests C G) {r : ℝ} {L : ℕ}

/-- **The setting of `thm:minimiser` for the tests of a history** (Core, from
`def:cube-minimiser` on; the setting of `lem:old-tests` and `thm:step-identity`): `K` are numbers
at which `thm:minimiser` holds (`MinimiserConstants.IsMinimalOrbit`), and the tests are formed with
`K` and the block size `M_c = L^{eMc}` (`HistoryTests.UsesMinimiserConstants`), with
`R₂ M₁ ≤ M_c ≤ M₂` (`eq:layer-condition`, `def:parameters`).  The connectedness of the group is not
a field: the statements which use it take `[ConnectedSpace G.carrier]`.  The numbers of
`lem:old-tests` are then those of `MinimiserConstants.IsOldTestsConstants`
(`MinimiserSetting.holds`), and the minimisers are Borel functions of the data
(`MinimiserSetting.measurable_deviation`, `MinimiserSetting.measurable_evaluationField`). -/
structure MinimiserSetting (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) : Prop extends H.UsesMinimiserConstants K hr hG eMc where
  /-- `thm:minimiser` holds at the numbers `K`. -/
  isMinimalOrbit : K.IsMinimalOrbit hr hG
  /-- `R₂ M₁ ≤ M_c`. -/
  R₂_mul_M₁_le : K.R₂ * K.M₁ ≤ C.L ^ eMc
  /-- `M_c ≤ M₂`. -/
  eMc_le_eM₂ : eMc ≤ C.eM₂

/-- **The setting of `thm:minimiser` for a large block size**: for `M_c = L^{eMc}` with
`eM₁ + R₂ ≤ eMc`, by which `R₂ M₁ ≤ M_c` (`MinimiserConstants.R₂_mul_M₁_le_pow`), and `M_c ≤ M₂`,
one of the hypotheses of `lem:old-tests` on the numbers (`OldTestsNumbers.eMc_le_eM₂`). -/
theorem _root_.CoreLean.WilsonLoop.MinimiserConstants.IsMinimalOrbit.minimiserSetting
    {H : HistoryTests C G} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput}
    (hK : K.IsMinimalOrbit hr hG) {eMc : ℕ} (he : K.eM₁ + K.R₂ ≤ eMc)
    (hU : H.UsesMinimiserConstants K hr hG eMc) (hM₂ : eMc ≤ C.eM₂) :
    H.MinimiserSetting K hr hG eMc where
  toUsesMinimiserConstants := hU
  isMinimalOrbit := hK
  R₂_mul_M₁_le := hU.L_eq ▸ K.R₂_mul_M₁_le_pow he
  eMc_le_eM₂ := hM₂

namespace MinimiserSetting

variable {H} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  (hS : H.MinimiserSetting K hr hG eMc)
include hS

/-- **`lem:old-tests` in the setting**: numbers of the lemma for `K` and `M_c`
(`MinimiserConstants.IsOldTestsConstants`) give its conclusion for the tests, with the numbers
`M₁`, `R₂`, `B₃` of `K`, if their transport rule is one of the Core's, `ax` or `m`. -/
theorem holds {O : OldTestsConstants} (hO : K.IsOldTestsConstants hr hG eMc O)
    (h𝔱 : H.UsesAxialOrMeanTransports) : O.Holds H K.eM₁ K.R₂ K.B₃ :=
  hO.holds C H hS.toUsesMinimiserConstants h𝔱

/-- `M₁ ≤ L^{m_𝕋 + k}`: by `R₂ M₁ ≤ M_c ≤ L^{m_𝕋}`. -/
theorem eM₁_le : K.eM₁ ≤ C.mT + C.k :=
  (K.eM₁_le_of_mul_le (hS.L_eq ▸ hS.R₂_mul_M₁_le)).trans (hS.eMc_le_mT.trans (Nat.le_add_right ..))

/-- `M₁ ≤ M_c` for the numbers of the tests: by `R₂ M₁ ≤ M_c`. -/
theorem M₁_le : H.cubeTest.M₁ ≤ C.L ^ H.cubeTest.eMc :=
  hS.toUsesMinimiserConstants.M₁_le (K.eM₁_le_of_mul_le (hS.L_eq ▸ hS.R₂_mul_M₁_le))

/-- `M ≥ L² M_c` (Core, `eq:block-size`): by `M_c ≤ M₂` and `M ≥ L² M₂`. -/
theorem eMc_add_two_le : eMc + 2 ≤ C.eM :=
  (Nat.add_le_add_right hS.eMc_le_eM₂ 2).trans C.eM₂_add_two_le

/-- `M_c ≤ M`: the block size of the labels is at least that of the cubes. -/
theorem eMc_le_eM : eMc ≤ C.eM :=
  (Nat.le_add_right _ 2).trans hS.eMc_add_two_le

/-- **The sequences of domains with a block size at least `M_c` fit the numbers `K`**
(`MinimiserConstants.fits_of_le`): the sequences of the labels (`M ≥ M_c`,
`MinimiserSetting.eMc_le_eM`) and the localised sequences (`M_c`) are cases. -/
theorem fits {e : ℕ} {he : e ≤ C.mT} {R : ℕ} (hle : eMc ≤ e) (hR : 0 < R)
    (D : DomainSeq C.toScales e he R) : K.Fits D :=
  MinimiserConstants.fits_of_le hS.L_eq hS.eMc_le_mT hS.R₂_mul_M₁_le hR hle D

/-- **The hypotheses of `thm:minimiser` hold for the problem of each cube of the tests** (Core,
`def:cube-minimiser`(ii), `thm:minimiser`), with the numbers of the tests and the constant `B₃` of
`K`: `IsMinimalOrbit.minimiserHyp_cubeSeq` at the numbers `K` of the setting. -/
theorem minimiserHyp_cubeSeq {j : ℕ} {hj : j ≤ C.k} (c : (C.s j hj).Idx) :
    (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c).MinimiserHyp H.cubeTest.hr
      (cubeSupport C j hj c 4) H.cubeTest.hG H.cubeTest.a₀v H.cubeTest.a₁v K.B₃ := by
  rw [hS.cubeTest_eq]
  exact hS.isMinimalOrbit.minimiserHyp_cubeSeq hS.L_eq hS.R₂_mul_M₁_le hS.eMc_le_eM₂ c

/-- **The plaquette test of a cube is the plaquette value of every minimal field** (Core,
`def:cube-minimiser`(ii), `eq:plaquette-test`), where the data of the cube are regular:
`IsMinimalOrbit.cubeTest_eq_of_isMinimal` at the numbers `K` of the setting. -/
theorem test_eq_of_isMinimal {j : ℕ} {hj : j ≤ C.k} {c : (C.s j hj).Idx}
    {V : GField G (C.cellNum j)}
    (hreg : IsRegularCubeData C H.cubeTest.hr H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c
      H.cubeTest.a₁v V)
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal H.cubeTest.hr (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c)
      (cubeSupport C j hj c 4) H.cubeTest.hG H.cubeTest.a₀v (cubeData C H.cubeTest.hr j hj V) U) :
    H.cubeTest.test j hj c V = cubeTestValue C j hj c U := by
  revert hreg hU
  rw [hS.cubeTest_eq]
  exact fun hreg hU ↦
    hS.isMinimalOrbit.cubeTest_eq_of_isMinimal hS.L_eq hS.R₂_mul_M₁_le hS.eMc_le_eM₂ hreg hU

/-- **Where the data of a cube are regular, its minimal configuration in the axial gauge is
defined** (Core, `def:cube-minimiser`(ii)), for every transport rule: `thm:minimiser` with
`lem:axial-representative` applies (`minimiserHyp_cubeSeq`). -/
theorem isAxialMinimiserDefined_of_isRegularData (𝔱 : TransportRule G C.toScales) {j : ℕ}
    {hj : j ≤ C.k} {c : (C.s j hj).Idx} {V : Data G C.toScales}
    (hreg : IsRegularData H.cubeTest.hr
      (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c) (cubeSupport C j hj c 4) V
      H.cubeTest.a₁v) :
    IsAxialMinimiserDefined H.cubeTest.hr
      (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c) (cubeSupport C j hj c 4)
      H.cubeTest.hG 𝔱 H.cubeTest.a₀v H.cubeTest.a₁v V :=
  (isAxialMinimiserDefined_iff_isRegularData (hS.minimiserHyp_cubeSeq c).toMinimiserUniquenessHyp).2
    hreg

/-- **Where the plaquette test of a cube is finite, its minimal configuration in the axial gauge is
defined** (Core, `def:cube-minimiser`(ii)), for every transport rule: the data are regular
(`isRegularCubeData_of_cubeTest_ne_top`, `isAxialMinimiserDefined_of_isRegularData`). -/
theorem isAxialMinimiserDefined_of_test_ne_top (𝔱 : TransportRule G C.toScales) {j : ℕ}
    {hj : j ≤ C.k} {c : (C.s j hj).Idx} {V : GField G (C.cellNum j)}
    (h : H.cubeTest.test j hj c V ≠ ⊤) :
    IsAxialMinimiserDefined H.cubeTest.hr
      (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c) (cubeSupport C j hj c 4)
      H.cubeTest.hG 𝔱 H.cubeTest.a₀v H.cubeTest.a₁v (cubeData C H.cubeTest.hr j hj V) :=
  hS.isAxialMinimiserDefined_of_isRegularData 𝔱 (isRegularCubeData_of_cubeTest_ne_top h).1

/-- **The plaquette test of a cube, where it is finite, is the plaquette value of its minimal
configuration in the axial gauge** (Core, `eq:plaquette-test`):
`test_eq_of_isMinimal` at `axialMinimiser`. -/
theorem test_eq_cubeTestValue_axialMinimiser (𝔱 : TransportRule G C.toScales) {j : ℕ}
    {hj : j ≤ C.k} {c : (C.s j hj).Idx} {V : GField G (C.cellNum j)}
    (h : H.cubeTest.test j hj c V ≠ ⊤) :
    H.cubeTest.test j hj c V = cubeTestValue C j hj c (axialMinimiser H.cubeTest.hr
      (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc j hj c) (cubeSupport C j hj c 4)
      H.cubeTest.hG 𝔱 H.cubeTest.a₀v H.cubeTest.a₁v (cubeData C H.cubeTest.hr j hj V)) :=
  have hdef := hS.isAxialMinimiserDefined_of_test_ne_top 𝔱 h
  hS.test_eq_of_isMinimal hdef.1 (axialMinimiser_spec hdef.1 hdef.2).1

/-- **The minimisers of the cubes of the tests are Borel functions of their data**, the hypothesis
of `CubeTestParams.measurable_deviationTest` and `HistoryTests.measurable_stepZeta`. -/
theorem measurable_cubeMinimiser {n : ℕ} (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) :
    Measurable (axialMinimiser H.cubeTest.hr
      (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk c)
      (cubeSupport C (n + 1) hk c 4) H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v) :=
  (hS.minimiserHyp_cubeSeq c).measurable_axialMinimiser H.𝔱

/-- **The deviation test `f'_{□'}(V_n)` is a Borel function of the field** (Core,
`def:step-regions`(iii)). -/
theorem measurable_deviation {n : ℕ} (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) :
    Measurable (H.deviation n hk c) :=
  CubeTestParams.measurable_deviationTest (hS.measurable_cubeMinimiser hk c)

/-- **The deviation tests of a step are a Borel function of the field.** -/
theorem measurable_deviationTestProduct {n : ℕ} (hk : n < C.k) (X : Finset (Site C.size)) :
    Measurable (H.deviationTestProduct n hk X) :=
  measurable_softProduct (fun c ↦ hS.measurable_deviation hk c) _

/-- **`ζ(Ω^c_{n+1})` is a Borel function of `(V_n, V_{n+1})`.** -/
theorem measurable_stepZeta {n : ℕ} (ℓ : Label C n) (hk : n < C.k) (g : ℝ)
    (Ω : Finset (C.r (n + 1) hk).Idx) :
    Measurable fun p : GField G (C.cellNum n) × GField G (C.cellNum (n + 1)) ↦
      H.stepZeta ℓ hk g Ω p.1 p.2 :=
  H.measurable_stepZeta ℓ hk g Ω fun c ↦ hS.measurable_cubeMinimiser hk c

/-- **The hypotheses of `thm:minimiser` hold on the supports of the sequences with a block size
at least `M_c`**, at the numbers of the tests (`IsMinimalOrbit.minimiserHyp`): such sequences fit
`K` (`MinimiserSetting.fits`).  The sequences of the labels (`M ≥ M_c`,
`MinimiserSetting.eMc_le_eM`) and the localised sequences (`minimiserHyp_localisedSeq`) are
cases. -/
theorem minimiserHyp {e : ℕ} {he : e ≤ C.mT} {R : ℕ} [NeZero R] (hle : eMc ≤ e)
    (D : DomainSeq C.toScales e he R) {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) :
    D.MinimiserHyp H.cubeTest.hr W.sites H.cubeTest.hG H.cubeTest.a₀v H.cubeTest.a₁v K.B₃ := by
  rw [hS.cubeTest_eq]
  exact hS.isMinimalOrbit.minimiserHyp (hS.fits hle (Nat.pos_of_ne_zero (NeZero.ne R)) D) W

/-! #### The localised sequences -/

section Localised

variable {e : ℕ} {he : e ≤ C.mT} {R : ℕ} {D : DomainSeq C.toScales e he R} {eMc' M₁ : ℕ}
  {heMc' : eMc' ≤ C.mT} {heMc'_le : eMc' ≤ e} {hR : 27 ≤ R} {p : ℕ} {hp : p ≤ C.k}
  {X : Finset (Site C.size)}

/-- **A union `X` of cubes of the side `L M_c'`, `M_c' ≥ M_c`, is a support of the sequences
localised to it with the block size `M_c'`** (Core, the remark after `def:minimal-sequence` and
`def:localised-sequence`; `DomainSeq.localisedSeqSupport`), for the numbers `M₁`, `R₂` of `K`; the
distance `M₁ > 0` of the localised sequence is arbitrary.  Cases are the support `𝖸` of a boundary
field (`MinimiserSetting.boundarySupport`) and a component as a support of the localised sequences
of its stages (`MinimiserSetting.stageSupport`). -/
def localisedSupport (hle : eMc ≤ eMc') (hM₁ : 0 < M₁) {hg : eMc' + 1 ≤ C.mT + C.k}
    (hX : (C.grid (eMc' + 1) hg).IsUnion X) :
    (D.localisedSeq eMc' M₁ X heMc' heMc'_le hR p hp).Support K.eM₁ hS.eM₁_le K.R₂ :=
  DomainSeq.localisedSeqSupport
    (hX.of_dvd (Scales.grid_side_dvd _ _
      (((K.eM₁_le_of_mul_le (hS.L_eq ▸ hS.R₂_mul_M₁_le)).trans hle).trans (Nat.le_succ _))))
    (fun _ ↦ hX) hM₁
    (le_trans (by rw [hS.L_eq]; exact hS.L_eq ▸ hS.R₂_mul_M₁_le)
      (Nat.pow_le_pow_right C.L_pos hle))

/-- The sites of the support `localisedSupport` are `X`. -/
@[simp]
theorem localisedSupport_sites (hle : eMc ≤ eMc') (hM₁ : 0 < M₁) {hg : eMc' + 1 ≤ C.mT + C.k}
    (hX : (C.grid (eMc' + 1) hg).IsUnion X) :
    (hS.localisedSupport (D := D) (heMc' := heMc') (heMc'_le := heMc'_le) (hR := hR) (hp := hp)
      hle hM₁ hX).sites = X :=
  rfl

/-- **The hypotheses of `thm:minimiser` hold for the localised sequences on their supports** (Core,
`def:localised-sequence`, `thm:support`), at the numbers of the tests: for a union `X` of cubes of
the side `L M_c'`, `M_c' ≥ M_c`, and the sequences localised to it with the block size `M_c'`
(`localisedSupport`). -/
theorem minimiserHyp_localisedSeq (hle : eMc ≤ eMc') (hM₁ : 0 < M₁) {hg : eMc' + 1 ≤ C.mT + C.k}
    (hX : (C.grid (eMc' + 1) hg).IsUnion X) :
    (D.localisedSeq eMc' M₁ X heMc' heMc'_le hR p hp).MinimiserHyp H.cubeTest.hr X H.cubeTest.hG
      H.cubeTest.a₀v H.cubeTest.a₁v K.B₃ :=
  hS.minimiserHyp hle _ (hS.localisedSupport hle hM₁ hX)

end Localised

/-- **The minimiser on a support of a sequence of a label is a Borel function of the data**, at
the numbers of the tests (`MinimiserSetting.minimiserHyp`). -/
theorem measurable_axialMinimiser {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) :
    Measurable (axialMinimiser H.cubeTest.hr D W.sites H.cubeTest.hG H.𝔱 H.cubeTest.a₀v
      H.cubeTest.a₁v) :=
  (hS.minimiserHyp hS.eMc_le_eM D W).measurable_axialMinimiser H.𝔱

/-- **The field `V^{(n)} = M^n(U_{n+1})` of a sequence of a label is a Borel function of the data**
(`measurable_evaluationField`), at the numbers of the tests, on a support for the numbers of `K`. -/
theorem measurable_evaluationField {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) (n : ℕ) (hn : n + 1 ≤ C.k) :
    Measurable (evaluationField H.cubeTest.hr D W.sites H.cubeTest.hG H.𝔱 H.cubeTest.a₀v
      H.cubeTest.a₁v n hn) :=
  WilsonLoop.measurable_evaluationField n hn (hS.measurable_axialMinimiser D W)

/-- **The minimiser for regular data is regular and has the data** (Core, `thm:minimiser`(i)), at
the numbers of the tests: on a support of a sequence of a label, for data regular with a constant
`ε₁ ≤ a^v_1`, the minimiser lies in `𝔘_W(B_3 ε₁)` (`ε₁` replaced by `0` if negative) and in
`𝔙_W` of the data. -/
theorem axialMinimiser_mem {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) (𝔱 : TransportRule G C.toScales)
    {V : Data G C.toScales} {ε₁ : ℝ} (hε₁ : ε₁ ≤ H.cubeTest.a₁v)
    (hV : IsRegularData H.cubeTest.hr D W.sites V ε₁) :
    axialMinimiser H.cubeTest.hr D W.sites H.cubeTest.hG 𝔱 H.cubeTest.a₀v H.cubeTest.a₁v V ∈
      regularFields D W.sites H.cubeTest.hG (K.B₃ * max ε₁ 0) ∩
        fieldsWithData H.cubeTest.hr D W.sites V :=
  (hS.minimiserHyp hS.eMc_le_eM D W).axialMinimiser_mem 𝔱 hε₁ hV

/-- **The background is in the axial gauge** (Core, `def:step-setting`(iii), `def:axial-gauge`,
`thm:minimiser`(ii)): on a support of a sequence of a label, for data regular with a constant
`ε₁ ≤ a^v_1`, the minimiser continued off the support by the datum `V₀` (`stepBackgroundField`)
is in the axial gauge of every transport rule
(`DomainSeq.MinimiserUniquenessHyp.isAxialGaugeOn_axialMinimiser`).  The counterpart for a step
setting is `DomainSeq.IsStepSetting.isAxialGauge_stepBackgroundField`. -/
theorem isAxialGauge_stepBackgroundField {R : ℕ} [NeZero R]
    (D : DomainSeq C.toScales C.eM C.eM_le_mT R) {heM₁ : K.eM₁ ≤ C.mT + C.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) (𝔱 : TransportRule G C.toScales) {V : Data G C.toScales}
    {ε₁ : ℝ} (hε₁ : ε₁ ≤ H.cubeTest.a₁v) (hV : IsRegularData H.cubeTest.hr D W.sites V ε₁) :
    D.IsAxialGauge 𝔱 H.cubeTest.hr (stepBackgroundField H.cubeTest.hr D W.sites H.cubeTest.hG 𝔱
      H.cubeTest.a₀v H.cubeTest.a₁v V) :=
  (hS.minimiserHyp hS.eMc_le_eM D W).isAxialGaugeOn_axialMinimiser 𝔱 (hV.mono hε₁)

/-- **`V^{(n)} = V_n` on the layer `Γ_n` of the new sequence** (Core, `thm:minimiser`(ii): the
minimal configuration `U_{n+1}` has the data as averages): at a step, for data of the new sequence
regular with a constant `ε₁ ≤ a^v_1` on a support `W`, the field `V^{(n)} = M^n(U_{n+1})` is the
field `V_n` of the step at the bonds of the layer `Γ_n` of the new sequence with both ends in
`W`. -/
theorem stepEvaluationField_apply_of_mem_layerBonds {n : ℕ} {ℓ : Label C n} {hk : n < C.k}
    {σ : ℓ.StepChoice hk} {hLR : 27 < 8 * C.L * C.R (n + 1)} {heM₁ : K.eM₁ ≤ C.mT + C.k}
    (W : (ℓ.step σ hLR).toDomainSeq.Support K.eM₁ heM₁ K.R₂) {V : Data G C.toScales}
    {Vn : GField G (C.cellNum n)} {ε₁ : ℝ} (hε₁ : ε₁ ≤ H.cubeTest.a₁v)
    (hV : IsRegularData H.cubeTest.hr (ℓ.step σ hLR).toDomainSeq W.sites
      (Data.afterStep H.cubeTest.hr n hk V Vn) ε₁)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ (ℓ.step σ hLR).toDomainSeq.layerBonds n hk.le)
    (h₁ : (C.cells n hk.le).centre b.2 ∈ W.sites)
    (h₂ : (C.cells n hk.le).centre (b.2 + unit _ b.1) ∈ W.sites) :
    H.stepEvaluationField ℓ σ hLR W.sites V Vn b.1 b.2 = Vn b.1 b.2 :=
  ((hS.axialMinimiser_mem _ W H.𝔱 hε₁ hV).2 n hk.le b hb h₁ h₂).trans (by rw [Data.afterStep_self])

/-- The regularity of data with the radius of the tests is that with the radius `r` of `K`. -/
theorem isRegularData_iff {R : ℕ} (D : DomainSeq C.toScales C.eM C.eM_le_mT R)
    (W : Finset (Site C.size)) (V : Data G C.toScales) (ε : ℝ) :
    IsRegularData H.cubeTest.hr D W V ε ↔ IsRegularData hr D W V ε := by
  rw [hS.cubeTest_eq]; rfl

/-- **The minimiser at the numbers of the tests is the minimiser at the numbers of `K`.** -/
theorem axialMinimiser_eq {R : ℕ} (D : DomainSeq C.toScales C.eM C.eM_le_mT R)
    (W : Finset (Site C.size)) (𝔱 : TransportRule G C.toScales) :
    axialMinimiser H.cubeTest.hr D W H.cubeTest.hG 𝔱 H.cubeTest.a₀v H.cubeTest.a₁v =
      axialMinimiser hr D W hG 𝔱 K.a₀v K.a₁v := by
  rw [hS.cubeTest_eq]; rfl

/-- **`ε' ≤ a^v_1` in the setting** (`MinimiserConstants.IsC₈Choice.newDataConstant_le_a₁v`): for
numbers `O` of `lem:old-tests`, under the hypotheses `LocalisedBackgroundHyp` of a step, the
constant `ε' = 2 L² (1 + κ_s) ε̂` of the regularity of the new data is at most the number `a^v_1`
of the tests. -/
theorem newDataConstant_le_a₁v {O : OldTestsConstants} (hO : K.IsOldTestsConstants hr hG eMc O)
    {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk}
    {hLR : 27 < 8 * C.L * C.R (n + 1)} {Vn : GField G (C.cellNum n)} {V : Data G C.toScales}
    {eM₁ : ℕ} {heM₁ : eM₁ ≤ C.mT + C.k} {R₂ : ℕ}
    {W : (ℓ.step σ hLR).toDomainSeq.Support eM₁ heM₁ R₂} {ε : ℝ}
    (hB : H.LocalisedBackgroundHyp O ℓ σ hLR Vn V W ε) :
    H.newDataConstant ε ≤ H.cubeTest.a₁v :=
  (hO.isC₈Choice.newDataConstant_le_a₁v hS.L_eq hB.numbers hB.toOldTestsParams).trans_eq
    hS.a₁v_eq.symm

end MinimiserSetting

end HistoryTests

end WilsonLoop

end CoreLean
