module

public import CoreLean.WilsonLoop.Core.CubeSystemSeqDom
public import CoreLean.WilsonLoop.Core.RetainedDerivedCharts

/-!
# The condition on the derived configurations — (iv) of `def:pair-space`

The condition (iv) of `def:pair-space` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`)
asks that the derived configurations `U_{m,Z}(𝐔; U)` and `U_{m,Z}(U; U)` of
`def:derived-minimiser`, on the unions `Z ⊆ X` of cubes of `π_{m-1}`, `1 ≤ m ≤ j`, are defined and
satisfy `eq:pair-space-derived` on `Z^{∼-2}`.  Upstream formalises the fixed data of the spaces of
pairs (`CoreLean.RetainedSmallField.PairSetting`), the derived configurations
(`CoreLean.RetainedSmallField.derivedMinimiser`, through a chart `DerivedChart` of
`lem:support-moved-minimiser`) and the bounds (`CoreLean.RetainedSmallField.DerivedBounds`) on its
sequences of domains of the continuum torus.  This file reads them on the torus of a cube system,
for the spaces of pairs of `Core/PairSpace.lean`.

## Main definitions

* `CoreLean.WilsonLoop.CorePairSetting`: the fixed data of the spaces of pairs on the torus of a
  cube system: upstream's `PairSetting` on `C.seqDom` (the exponent `β_d`, the number `B_r`, the
  constants `DerivedConstants` of `lem:support-moved-minimiser`, `M_c` with the conditions of
  `def:minimal-sequence`, and the conditions of `def:block-size` on the block size `M` of `C`),
  with the further conditions which upstream's uniform theorem asks.
* `CoreLean.WilsonLoop.CorePairSetting.Derived`: the condition (iv) for a real part `U` and a
  configuration `𝐔 = V` on the bonds of `X`: the derived configurations have charts
  (`DerivedCharts`) and satisfy upstream's `DerivedBounds`.

## Main statements

* `CoreLean.WilsonLoop.CorePairSetting.Derived.mono`: the condition weakens as `α₀` grows.
* `CoreLean.WilsonLoop.CorePairSetting.Derived.anti_congr`: it passes to the subsets `Y ⊆ X` and
  reads `U` and `V` on the bonds of `Y` only (Core, the condition (iv) in `lem:restriction` for
  `j' = j`).
* `CoreLean.WilsonLoop.CorePairSetting.derived_one`: it holds at `U = 𝐔 = 1` for `α₀ ≥ 0` (Core,
  `lem:critical-membership` at the critical configuration `1`), from
  `CoreLean.RetainedSmallField.derivedCharts_one` and
  `CoreLean.RetainedSmallField.derivedBounds_one`.
* `CoreLean.WilsonLoop.CorePairSetting.derived_of_derivedBounds`: the charts pass from `𝐔 = V'`
  to every `𝐔 = V` with upstream's bounds (Core, the proof of `prop:space-stability`(ii), "The
  data"), from `CoreLean.RetainedSmallField.DerivedCharts.of_derivedBounds`.

## Implementation notes

* **"Defined".**  Upstream's `derivedMinimiser` is the configuration of a chart picked by choice,
  and `1` without a chart, and upstream's `DerivedBounds` asks only the hypotheses of
  `def:derived-minimiser` (`DerivedHypotheses`).  The condition here asks in addition that the
  charts exist (`DerivedCharts`), so that the bounds are bounds on the configurations `U(B)` of the
  definition.  That the chart picked does not matter is not proved: two charts at one base `U₀`
  give the same configuration, and independence of the base (for the fixed data `V₀`) is the
  uniqueness of the minimal configuration in the axial gauge (`def:derived-minimiser`, from
  `thm:minimiser`(ii) and `thm:support`).  Independence of the real part `U` among the
  configurations with the same data, `lem:derived-real-part`, is not proved either.
* **The further conditions.**  `a^v_0, B₃ ≥ 0` are weaker than the values `a^v_0 > 0`, `B₃ ≥ 1` of
  `thm:minimiser`.  `ϱ_b = ϱ` is a choice of the free parameter `ϱ_b` of
  `eq:layer-condition-operators`.  `10 M_c < L^{m_𝕋}` follows from the standing `L ≥ 28` of the
  Core (`PairSetting.ten_mul_lt_of_five_le`) and holds for every `L ≥ 5`.
* **Configurations.**  Our configurations are transported along `Config.cast` to upstream's fine
  lattice, and `X` goes to the closed union of the cells of its sites (`Scales.toTorus`); the
  setting is the sequence `CubeSystem.seqDom` (`Core/CubeSystemSeqDom.lean`), of which upstream's
  objects read only the numbers.  The bounds are those of upstream (its `tildeNeg`, `PlaqIn`,
  `bondsOf` and `current`), not yet restated through our plaquettes, bonds and cube grids.
* **Coherence.**  The numbers `M_c`, `M₁` and `a^v_0` also appear in `CubeTestParams` and
  `BoundaryParams` (`Core/CubeTest.lean`, `Core/LabelBoundaryField.lean`); they are not yet tied to
  those of `CorePairSetting`.

## References

* Core, `def:pair-space`(iv), `eq:pair-space-derived`, `def:derived-minimiser`,
  `lem:support-moved-minimiser`, `def:minimal-sequence`, `eq:layer-condition`, `def:block-size`,
  `lem:critical-membership`, `lem:restriction`.
-/

@[expose] public section

open Set

noncomputable section

namespace CoreLean

variable {N : ℕ} [NeZero N]

namespace WilsonLoop

open Lattices RetainedSmallField

variable (N) in
/-- **The fixed data of the spaces of pairs** on the torus of a cube system (Core, `def:pair-space`,
`def:derived-minimiser`, `def:minimal-sequence`, `def:block-size`): the closure of the Lie algebra
(`lem:lie-algebra`); upstream's `PairSetting` on `C.seqDom`, that is the exponent `β_d ∈ (0, 1)`,
the number `B_r ≥ 1`, the constants `DerivedConstants` of `lem:support-moved-minimiser` and
`thm:background-field`, the block size `M_c = L^{m_c}` of the minimal sequences with the conditions
`eq:layer-condition`, `eq:layer-condition-operators`, `eq:layer-condition-walks`, and the conditions
`eq:block-size` on the block size `M = L^{eM}` of `C`; and the conditions which upstream's uniform
theorem asks beyond these: `a^v_0, B₃ ≥ 0` (`thm:minimiser` has `a^v_0 > 0`, `B₃ ≥ 1`, as provided
by `derivedConstants_exist`), the choice of the free parameter `ϱ_b` of
`eq:layer-condition-operators` as the number `ϱ` of the uniform theorem, and `10 M_c < L^{m_𝕋}`,
which the standing `L ≥ 28` of the Core implies. -/
structure CorePairSetting (C : CubeSystem) (G : GaugeGroup N) where
  /-- `𝔤` is closed under the sum and the bracket (`lem:lie-algebra`). -/
  hG : G.LieInput
  /-- Upstream's fixed data of the spaces of pairs on the torus of `C`. -/
  pair : PairSetting hG C.seqDom
  /-- `a^v_0 ≥ 0` (`thm:minimiser` has `a^v_0 > 0`). -/
  aV0_nonneg : 0 ≤ pair.P.aV0
  /-- `B₃ ≥ 0` (`thm:minimiser` has `B₃ ≥ 1`). -/
  B₃_nonneg : 0 ≤ pair.P.B₃
  /-- The free parameter `ϱ_b` of `eq:layer-condition-operators` is the number `ϱ` of the uniform
  theorem.  This is a choice: the Core asks `ϱ_s ≥ ϱ_b` of the separation `ϱ_s = 27 M_c` of the
  minimal sequences (`lem:base-setting`(ii)), and `eq:layer-condition-operators` gives
  `ϱ_b ≤ 27 M_c`. -/
  layer_ϱb : pair.layer.ϱb = pair.P.ϱ
  /-- The minimal sequences fit into the torus: `10 M_c < L^{m_𝕋}`.  It follows from the standing
  `L ≥ 28` of the Core (`def:block-size`), through `M_c L² ≤ M ≤ L^{m_𝕋}`
  (`PairSetting.ten_mul_lt_of_five_le`). -/
  ten_mul_lt : 10 * C.L ^ pair.mc < C.L ^ C.mT

namespace CorePairSetting

variable {C : CubeSystem} {G : GaugeGroup N} (Q : CorePairSetting N C G)

/-- The constants of `lem:support-moved-minimiser` and `thm:background-field`. -/
abbrev consts : DerivedConstants Q.hG C.seqDom.L := Q.pair.P

/-- The exponent of the block size `M_c = L^{eMc}` of the minimal sequences. -/
abbrev eMc : ℕ := Q.pair.mc

/-- **The condition (iv) of `def:pair-space`** at the scale `j` on `X`, with the constant `α₀`, for
the real part `U` and the configuration `𝐔 = V`, both read on the bonds of `X`: for `1 ≤ m ≤ j`
(`m ≤ k`) and every union `Z ⊆ X` of cubes of `π_{m-1}`, the derived configurations `U_{m,Z}(𝐔; U)`
and `U_{m,Z}(U; U)` of `def:derived-minimiser` are defined, that is have charts of
`lem:support-moved-minimiser` (`DerivedCharts`), and satisfy `eq:pair-space-derived` on `Z^{∼-2}`
(`DerivedBounds`, which also asks the hypotheses of `def:derived-minimiser`).  Both are upstream's
predicates on the torus of `C`, for the closed union of the cells of `X`, with `U` and `V`
transported to upstream's fine lattice. -/
def Derived (j : ℕ) (X : Finset (Site C.size)) (α₀ : ℝ) (U V : Config N C.size) : Prop :=
  DerivedCharts C.seqDom Q.consts Q.eMc Q.pair.mc_le Q.pair.m₁_le j (C.toTorus X)
      (U.cast C.size_eq_N0) (V.cast C.size_eq_N0) ∧
    DerivedBounds C.seqDom Q.consts Q.eMc Q.pair.mc_le Q.pair.m₁_le j (C.toTorus X) α₀
      (U.cast C.size_eq_N0) (V.cast C.size_eq_N0)

variable {Q} {j : ℕ} {X Y : Finset (Site C.size)} {α₀ α₀' : ℝ} {U U' V V' : Config N C.size}

/-- The condition (iv) weakens as `α₀` grows (the bounds of `eq:pair-space-derived` are linear in
`α₀`). -/
theorem Derived.mono (h : Q.Derived j X α₀ U V) (hα : α₀ ≤ α₀') : Q.Derived j X α₀' U V :=
  ⟨h.1, h.2.mono hα⟩

/-- **The condition (iv) passes to the subsets and reads the configurations on their bonds only**
(Core, the condition (iv) in `lem:restriction` for `j' = j`: the unions of cubes in `Y ⊆ X` are
unions of cubes in `X`, and their derived configurations read the configurations on their own
bonds). -/
theorem Derived.anti_congr (hYX : Y ⊆ X) (hU : EqOnBondsIn Y U U') (hV : EqOnBondsIn Y V V')
    (h : Q.Derived j X α₀ U V) : Q.Derived j Y α₀ U' V' :=
  ⟨h.1.anti_congr (Scales.toTorus_mono hYX) (CubeSystem.eqOn_bondsOf_cast hU)
      (CubeSystem.eqOn_bondsOf_cast hV),
    h.2.anti_congr (Scales.toTorus_mono hYX) (CubeSystem.eqOn_bondsOf_cast hU)
      (CubeSystem.eqOn_bondsOf_cast hV)⟩

/-- The condition (iv) holds on a smaller set for the same configurations. -/
theorem Derived.anti (hYX : Y ⊆ X) (h : Q.Derived j X α₀ U V) : Q.Derived j Y α₀ U V :=
  h.anti_congr hYX (.refl _ _) (.refl _ _)

variable (Q) in
/-- **The trivial configuration satisfies the condition (iv)** for `α₀ ≥ 0` (Core,
`lem:critical-membership` at the critical configuration `1`): its derived configurations have
charts (`derivedCharts_one`, under the conditions of `def:minimal-sequence` and `def:block-size`
of `Q`), and satisfy the bounds (`derivedBounds_one`).  This holds for every
`α₀ ≥ 0`, without the conditions `α₀ ≤ c₂` and `2α₀ ≤ ε₁` of `lem:critical-membership`, which
are needed there for configurations `U ≠ 1`. -/
theorem derived_one (j : ℕ) (X : Finset (Site C.size)) (hα : 0 ≤ α₀) :
    Q.Derived j X α₀ 1 1 := by
  rw [Derived, Config.cast_one]
  have hϱ := Q.pair.ϱb_le
  rw [Q.layer_ϱb] at hϱ
  exact ⟨derivedCharts_one _ _ Q.aV0_nonneg _ _ Q.pair.L_mul_R₂_mul_le hϱ
      Q.ten_mul_lt (by have := Q.pair.mc_add_two_le; omega) _ _,
    derivedBounds_one _ _ Q.aV0_nonneg _ _ _ _ hα⟩

/-- **The charts of the condition (iv) pass to a configuration with the bounds** (Core, the proof
of `prop:space-stability`(ii), "The data"): if the condition (iv) holds for `𝐔 = V'` and upstream's
bounds `DerivedBounds` (with the hypotheses of `def:derived-minimiser`) hold for `𝐔 = V` with `α₀'`,
then the condition (iv) holds for `V` with `α₀'`.  The charts of `V'` are rebuilt at their bases
for the deviations of `V` (`DerivedCharts.of_derivedBounds`, under the conditions on `M_c` and `M`
of `Q`). -/
theorem derived_of_derivedBounds (h : Q.Derived j X α₀ U V')
    (hB : DerivedBounds C.seqDom Q.consts Q.eMc Q.pair.mc_le Q.pair.m₁_le j (C.toTorus X) α₀'
      (U.cast C.size_eq_N0) (V.cast C.size_eq_N0)) :
    Q.Derived j X α₀' U V := by
  have hϱ := Q.pair.ϱb_le
  rw [Q.layer_ϱb] at hϱ
  exact ⟨h.1.of_derivedBounds Q.pair.L_mul_R₂_mul_le hϱ Q.ten_mul_lt
    ((Nat.le_succ _).trans Q.pair.mc_add_two_le) hB, hB⟩

end CorePairSetting

end WilsonLoop

end CoreLean
