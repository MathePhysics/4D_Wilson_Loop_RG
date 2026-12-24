module

public import CoreLean.WilsonLoop.Core.OldTests

@[expose] public section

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

* `MinimiserConstants.IsMinimalOrbit.minimiserHyp`: the hypotheses `DomainSeq.MinimiserHyp` of the
  uniqueness and the measurability of the minimiser hold on every support of every sequence which
  fits the numbers; `IsMinimalOrbit.measurable_axialMinimiser`,
  `IsMinimalOrbit.measurable_axialMinimiser_cubeSeq`: the minimiser is then a Borel function of
  the data, also for the problem of a cube.
* `HistoryTests.MinimiserSetting.holds`: in the setting, the numbers of `lem:old-tests`
  (`MinimiserConstants.IsOldTestsConstants`) give its conclusion for the tests.
* `HistoryTests.MinimiserSetting.measurable_deviation`, `.measurable_deviationTestProduct`,
  `.measurable_stepZeta`: the deviation tests, their products and the weight `ζ(Ω^c_{n+1})` are
  Borel functions of the fields.
* `HistoryTests.MinimiserSetting.measurable_axialMinimiser`, `.measurable_evaluationField`: on a
  support of a sequence of a label, the minimiser and the field `V^{(n)}` are Borel functions of
  the data.

## Implementation notes

The setting is the one in which `MinimiserConstants.IsOldTestsConstants` states `lem:old-tests`
(`H.cubeTest = K.cubeTestParams hr hG C eMc heMc`), with `C.L = L`, the conditions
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

/-- **The hypotheses of the uniqueness of the minimiser hold at the numbers of `thm:minimiser`**,
on every support of every sequence which fits them (`MinimiserConstants.Fits`): `thm:minimiser`
with (i′) by `IsMinimalOrbit`, the conditions of a support by `thm:support`
(`Support.containsLayerBlocks`, `Support.containsΩOneBonds`), and the conditions on the numbers. -/
theorem IsMinimalOrbit.minimiserHyp (h : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hK : K.Fits D)
    {heM₁ : K.eM₁ ≤ S.mT + S.k} (W : D.Support K.eM₁ heM₁ K.R₂) :
    D.MinimiserHyp hr W.sites hG K.a₀v K.a₁v K.B₃ where
  two_mul_L_le := hK.two_mul_L_le
  containsLayerBlocks := W.containsLayerBlocks hK.two_mul_L_le
    hK.two_le_R₂_mul
  containsΩOneBonds := W.containsΩOneBonds K.R₂_pos
  minimalOrbit := h.minimalOrbit hK W
  a₁v_nonneg := K.a₁v_pos.le
  a₀v_nonneg := K.a₀v_pos.le
  a₀v_le := hK.a₀v_le_regAvgSmallConst

/-- **The minimiser is a Borel function of the data at the numbers of `thm:minimiser`**, on every
support of every sequence which fits them. -/
theorem IsMinimalOrbit.measurable_axialMinimiser (h : K.IsMinimalOrbit hr hG) {S : Scales} {e : ℕ}
    {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} (hK : K.Fits D)
    {heM₁ : K.eM₁ ≤ S.mT + S.k}
    (W : D.Support K.eM₁ heM₁ K.R₂) (𝔱 : TransportRule G S) :
    Measurable (axialMinimiser hr D W.sites hG 𝔱 K.a₀v K.a₁v) :=
  (h.minimiserHyp hK W).measurable_axialMinimiser 𝔱

/-- **The minimiser of the problem of a cube is a Borel function of its data** (Core,
`def:cube-minimiser`(ii)), at the numbers of `thm:minimiser`, for `R₂ M₁ ≤ M_c ≤ M₂`. -/
theorem IsMinimalOrbit.measurable_axialMinimiser_cubeSeq (h : K.IsMinimalOrbit hr hG)
    {C : CubeSystem} (hL : C.L = L) {eMc : ℕ} {heMc : eMc ≤ C.mT}
    (hMc : K.R₂ * K.M₁ ≤ C.L ^ eMc) (hM₂ : eMc ≤ C.eM₂) {j : ℕ}
    {hj : j ≤ C.k} (c : (C.s j hj).Idx) (𝔱 : TransportRule G C.toScales) :
    Measurable (axialMinimiser hr (cubeSeq C eMc K.M₁ heMc j hj c) (cubeSupport C j hj c 4) hG 𝔱
      K.a₀v K.a₁v) := by
  have hK := fits_cubeSeq (heMc := heMc) (hj := hj) (c := c) hL hMc
  subst hL
  exact h.measurable_axialMinimiser hK (heM₁ := DomainSeq.FitsBlock.eM₁_le_add hK)
    (cubeSeqSupport C K.R₂_pos hMc hM₂) 𝔱

end MinimiserConstants

/-! ### The setting of a history -/

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {C : CubeSystem}
  (H : HistoryTests C G) {r : ℝ} {L : ℕ}

/-- **The setting of `thm:minimiser` for the tests of a history** (Core, from
`def:cube-minimiser` on; the setting of `lem:old-tests` and `thm:step-identity`): `K` are numbers
at which `thm:minimiser` holds (`MinimiserConstants.IsMinimalOrbit`), the scale factor of the cube
system is `L`, and the plaquette tests are those of `K` and the block size `M_c = L^{eMc}`
(`MinimiserConstants.cubeTestParams`), with `R₂ M₁ ≤ M_c ≤ M₂` (`eq:layer-condition`,
`def:parameters`).  The connectedness of the group is not a field: the statements which use it
take `[ConnectedSpace G.carrier]`.  The numbers of `lem:old-tests` are then those of
`MinimiserConstants.IsOldTestsConstants` (`MinimiserSetting.holds`), and the minimisers are Borel
functions of the data (`MinimiserSetting.measurable_deviation`,
`MinimiserSetting.measurable_evaluationField`). -/
structure MinimiserSetting (K : MinimiserConstants G r L) (hr : G.IsLogRadius r)
    (hG : G.LieInput) (eMc : ℕ) : Prop where
  /-- `thm:minimiser` holds at the numbers `K`. -/
  isMinimalOrbit : K.IsMinimalOrbit hr hG
  /-- The scale factor of the cube system is `L`. -/
  L_eq : C.L = L
  /-- `M_c ≤ L^{m_𝕋}`. -/
  eMc_le_mT : eMc ≤ C.mT
  /-- The plaquette tests are those of `K` and `M_c`. -/
  cubeTest_eq : H.cubeTest = K.cubeTestParams hr hG C eMc eMc_le_mT
  /-- `R₂ M₁ ≤ M_c`. -/
  R₂_mul_M₁_le : K.R₂ * K.M₁ ≤ C.L ^ eMc
  /-- `M_c ≤ M₂`. -/
  eMc_le_eM₂ : eMc ≤ C.eM₂

namespace MinimiserSetting

variable {H} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  (hS : H.MinimiserSetting K hr hG eMc)
include hS

/-- **`lem:old-tests` in the setting**: numbers of the lemma for `K` and `M_c`
(`MinimiserConstants.IsOldTestsConstants`) give its conclusion for the tests, with the numbers
`M₁`, `R₂`, `B₃` of `K`. -/
theorem holds {O : OldTestsConstants} (hO : K.IsOldTestsConstants hr hG eMc O) :
    O.Holds H K.eM₁ K.R₂ K.B₃ :=
  hO C H hS.L_eq hS.eMc_le_mT hS.cubeTest_eq

/-- `M₁ ≤ L^{m_𝕋 + k}`: by `R₂ M₁ ≤ M_c ≤ L^{m_𝕋}`. -/
theorem eM₁_le : K.eM₁ ≤ C.mT + C.k :=
  (K.eM₁_le_of_mul_le (hS.L_eq ▸ hS.R₂_mul_M₁_le)).trans (hS.eMc_le_mT.trans (Nat.le_add_right ..))

/-- `M ≥ L² M_c` (Core, `eq:block-size`): by `M_c ≤ M₂` and `M ≥ L² M₂`. -/
theorem eMc_add_two_le : eMc + 2 ≤ C.eM :=
  (Nat.add_le_add_right hS.eMc_le_eM₂ 2).trans C.eM₂_add_two_le

/-- The sequences of domains with the block size of the labels fit the numbers `K`. -/
theorem fits {R : ℕ} (hR : 0 < R) (D : DomainSeq C.toScales C.eM C.eM_le_mT R) : K.Fits D :=
  MinimiserConstants.fits_of_le hS.L_eq hS.eMc_le_mT hS.R₂_mul_M₁_le hR
    ((Nat.le_add_right _ 2).trans hS.eMc_add_two_le) D

/-- **The minimisers of the cubes of the tests are Borel functions of their data**, the hypothesis
of `CubeTestParams.measurable_deviationTest` and `HistoryTests.measurable_stepZeta`. -/
theorem measurable_cubeMinimiser {n : ℕ} (hk : n < C.k) (c : (C.s (n + 1) hk).Idx) :
    Measurable (axialMinimiser H.cubeTest.hr
      (cubeSeq C H.cubeTest.eMc H.cubeTest.M₁ H.cubeTest.heMc (n + 1) hk c)
      (cubeSupport C (n + 1) hk c 4) H.cubeTest.hG H.𝔱 H.cubeTest.a₀v H.cubeTest.a₁v) := by
  rw [hS.cubeTest_eq]
  exact hS.isMinimalOrbit.measurable_axialMinimiser_cubeSeq hS.L_eq
    hS.R₂_mul_M₁_le hS.eMc_le_eM₂ c H.𝔱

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

/-- **The hypotheses of `thm:minimiser` hold on the supports of the sequences of the labels**, at
the numbers of the tests (`IsMinimalOrbit.minimiserHyp`): the sequences of the labels fit `K`
(`MinimiserSetting.fits`). -/
theorem minimiserHyp {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) :
    D.MinimiserHyp H.cubeTest.hr W.sites H.cubeTest.hG H.cubeTest.a₀v H.cubeTest.a₁v K.B₃ := by
  rw [hS.cubeTest_eq]
  exact hS.isMinimalOrbit.minimiserHyp (hS.fits (Nat.pos_of_ne_zero (NeZero.ne R)) D) W

/-- **The minimiser on a support of a sequence of a label is a Borel function of the data**, at
the numbers of the tests (`MinimiserSetting.minimiserHyp`). -/
theorem measurable_axialMinimiser {R : ℕ} [NeZero R] (D : DomainSeq C.toScales C.eM C.eM_le_mT R)
    {heM₁ : K.eM₁ ≤ C.mT + C.k} (W : D.Support K.eM₁ heM₁ K.R₂) :
    Measurable (axialMinimiser H.cubeTest.hr D W.sites H.cubeTest.hG H.𝔱 H.cubeTest.a₀v
      H.cubeTest.a₁v) :=
  (hS.minimiserHyp D W).measurable_axialMinimiser H.𝔱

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
        fieldsWithData H.cubeTest.hr D W.sites V := by
  have hM := hS.minimiserHyp D W
  have hε₁' : max ε₁ 0 ≤ H.cubeTest.a₁v := max_le hε₁ hM.a₁v_nonneg
  exact ⟨axialMinimiser_mem_regularFields hM.two_mul_L_le
      hM.containsLayerBlocks hM.containsΩOneBonds hM.minimalOrbit (le_max_right _ _) hε₁'
      (hV.mono (le_max_left _ _)),
    (isMinimal_axialMinimiser hM.two_mul_L_le
      hM.containsLayerBlocks hM.containsΩOneBonds hM.minimalOrbit hM.a₁v_nonneg
      ((hV.mono (le_max_left _ _)).mono hε₁')).1.2⟩

/-- The radius `r_G` of the tests is the radius `r` of `K`. -/
theorem r_eq : H.cubeTest.r = r := by rw [hS.cubeTest_eq]; rfl

/-- The number `a^v_0` of the tests is that of `K`. -/
theorem a₀v_eq : H.cubeTest.a₀v = K.a₀v := by rw [hS.cubeTest_eq]; rfl

/-- The number `a^v_1` of the tests is that of `K`. -/
theorem a₁v_eq : H.cubeTest.a₁v = K.a₁v := by rw [hS.cubeTest_eq]; rfl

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

/-- The mean transports at the radius and the Lie input of the tests are those of `K`. -/
theorem mean_eq :
    TransportRule.mean C.toScales H.cubeTest.hr H.cubeTest.hG =
      TransportRule.mean C.toScales hr hG := by
  rw [hS.cubeTest_eq]; rfl

end MinimiserSetting

end HistoryTests

end WilsonLoop

end CoreLean
