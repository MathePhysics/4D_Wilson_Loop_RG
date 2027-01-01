module

public import CoreLean.RetainedSupportedMinimalOrbitUniform
public import CoreLean.WilsonLoop.Core.AveragePlaquettes
public import CoreLean.WilsonLoop.Proof.RunCauchyRadius
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Order.Mul
import CoreLean.WilsonLoop.Proof.ComparisonGaugeConstants

/-!
# The numbers of the comparison gauge along the runs — [WL] `prop:new-deviation`

The estimate of [WL] `prop:new-deviation` at the background of a flat history takes two groups of
numbers.  The first is chosen for the gauge group, its log radius `r`, `L` and a bound `ε` of the
cutoff `a₁`: the grid `L ^ m`, the separation `R₂`, the cutoffs `a₀`, `a₁` and the constant `B₃` of
the minimal configurations on a support (`lem:background-gauge`), with a lower bound `e₀` for the
exponent of the block size.  The second depends on the run: the constant `δ̄_n` of its data and the
Cauchy radius of the step (`eq:cauchy-constants`).  This file chooses the first group before the
setting `P` (with its numbers of `thm:minimiser` and its block exponent `P.e`) and the constants `C`
of the construction.  For `C.m ≥ e₀` it proves the inequalities between the two groups for all small
`γ`, at every field of the support of a term of positive order of every run.

## Main statements

* `PreCouplingConstants.eventually_runData_δ_le`: `δ̄_n ≤ a^v_1` and `B₃ δ̄_n ≤ a` along the runs,
  for a cutoff `a > 0` fixed before `γ`.
* `PreCouplingConstants.eventually_comparisonGaugeData`: the inequalities for a given grid,
  separation, cutoff and cap of the Cauchy radius.
* `PreCouplingConstants.exists_eventually_comparisonGaugeData`: the choice of the first group of
  numbers, followed by these inequalities for all settings `P` and all constants `C` with block
  exponent `C.m ≥ e₀`.

## Implementation notes

* **The order of the choices.**  `m` is the exponent of the grid of the support theorem, and `C.m`
  that of the block size `M = L ^ C.m`, which is `P.e` in the construction.  The bound `e₀ ≤ C.m` is
  a hypothesis.  Since `e₀` is chosen before `P`, it may be taken as a function of the log radius
  alone, and is then a floor of the kind which `ZeroCouplingSetting.eventually_le_blockExp` and
  `ZeroCouplingSetting.eventually_exists_fitsStepConstants` allow for `P.e` (`app:constants`,
  stage 3).
* **Two constants `B₃`.**  `B₃` is the constant of the support theorem selected here, and
  `Z.runData.c.minimiser.B₃` that of the minimisers of the densities of the run.  They need not be
  equal: the first enters the cap of the Cauchy radius, the second multiplies `δ̄_n`.
* **The constant `c_G`.**  As in `eventually_cauchyRadius_and_mem_stepNbhd`, `c_G ≥ 5` is assumed,
  where [WL] has `c_G ≥ 1`.

## References

* [WL] `eq:space-of-step`, `lem:background-gauge`, `eq:background-gauge-conditions`,
  `eq:cauchy-constants`, `prop:new-deviation`, `app:constants`.
* Core `prop:regular-averages`, `thm:minimiser`, `thm:support`, `prop:history-regular`,
  `lem:cascade-factor`.
-/

public section

open Filter CoreLean.RetainedVariational

open scoped Topology Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop.PreCouplingConstants

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- **The data of the runs are regular below fixed cutoffs** (Core `prop:history-regular`(i),
`lem:cascade-factor`; [WL] `app:constants`): for `a > 0` fixed before `γ` and all small `γ`, on
every chain run of the construction the constant `δ̄_n` of its data satisfies `δ̄_n ≤ a^v_1` and
`B₃ δ̄_n ≤ a` at every `n`, with the numbers `a^v_1` and `B₃` of the minimisers of the run. -/
theorem eventually_runData_δ_le (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (n : ℕ),
      Z.runData.δ n ≤ Z.runData.c.a₁v ∧ Z.runData.c.minimiser.B₃ * Z.runData.δ n ≤ a := by
  filter_upwards [C.eventually_cascadeThreshold_ref ((eventually_le_nhds P.K.a₁v_pos).and
    (eventually_const_mul_le_nhds_zero P.K.B₃ ha))] with γ h hγ Z n
  have hδ := h hγ Z.setting n
  rwa [← Z.isRunData.δ_eq, ← Z.a₁v_eq, ← Z.hasPreCouplingNumbers.B₃_eq] at hδ

variable [NeZero L]

/-- **The numbers of the comparison gauge along the runs, for a given grid** ([WL]
`lem:background-gauge`, `eq:cauchy-constants`, `prop:new-deviation`).  Let the block size
`M = L ^ C.m` satisfy `q ≤ M` and the collar condition `2 (L ^ n + 8 M) ≤ M L ^ n` at every order
`n ≥ 1`, and let `c_𝖿, c_F, a₀, δ > 0`, `c_G ≥ 5` and `β` be fixed before `γ`.  Then for all small
`γ`, at every field of the support of a term of order `n ≥ 1` of a chain run, with the radius
`𝖺 = 𝖺_n` of the step (`eq:step-radius`) and `R = min(3/4, c_F/(2 c_G)) 𝖺`:

* `q ≤ M` and the collar condition hold for the cubes of the run;
* `δ̄_n ≤ a^v_1` and `B₃ δ̄_n ≤ a₀`, with the numbers of the minimisers of the run;
* `0 < R ≤ 𝖺`, `R ≤ 1/512`, `10 R ≤ c_F 𝖺` and `R ≤ δ`;
* on a term without large-field regions the background with its current lies in `𝒮_n(U_n)` on every
  set of sites (`eq:space-of-step`). -/
theorem eventually_comparisonGaugeData (C : PreCouplingConstants L)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (cf cF cG β : ℝ) {q : ℕ} {a₀ δ : ℝ}
    (hq : q ≤ L ^ C.m) (hcollar : ∀ n, 1 ≤ n → 2 * (L ^ n + 8 * L ^ C.m) ≤ L ^ C.m * L ^ n)
    (ha₀ : 0 < a₀) (hδ : 0 < δ) (hC : C.toConstructionExponents.IsStageZero) (hcf : 0 < cf)
    (hcF : 0 < cF) (hcG : 5 ≤ cG) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TermField)
      (a R : ℝ),
      a = stepRadius cf ((Z.setting.parameterSystem Z.run.x).α₀ z.n)
        ((Z.setting.parameterSystem Z.run.x).α₁ z.n) →
      R = min (3 / 4) (cF / (2 * cG)) * a →
      q ≤ Z.setting.cubeSystem.M ∧
      2 * (L ^ z.n + 8 * Z.setting.cubeSystem.M) ≤ Z.setting.cubeSystem.M * L ^ z.n ∧
      Z.runData.δ z.n ≤ Z.runData.c.a₁v ∧
      Z.runData.c.minimiser.B₃ * Z.runData.δ z.n ≤ a₀ ∧
      0 < R ∧ R ≤ a ∧ R ≤ 1 / 512 ∧ 10 * R ≤ cF * a ∧ R ≤ δ ∧
      (z.term.label.NoLargeFields → ∀ X : Finset (Site Z.scales.size),
        PairOn.ofCurrent (Z.scales.spacing 0) Z.runData.c.hG X z.backgroundConfig ∈
          stepNbhd G Z.scales β cF z.n a z.backgroundConfig X) := by
  filter_upwards [C.eventually_runData_δ_le P eMc O Hc ha₀,
    C.eventually_cauchyRadius_and_mem_stepNbhd P eMc O Hc cf cF cG β δ hC hcf hcF hcG hδ]
    with γ hdata hradius hγ Z z a R ha hR
  obtain ⟨hR₀, hRa, hR₁, hRF, hRδ, hmem⟩ := hradius hγ Z z a R ha hR
  obtain ⟨hδ₁, hδ₂⟩ := hdata hγ Z z.n
  exact ⟨hq, hcollar z.n z.one_le, hδ₁, hδ₂, hR₀, hRa, hR₁, hRF, hRδ,
    fun hz ↦ hmem hz Z.runData.c.hG⟩

/-- **The constants of the comparison gauge, chosen before the setting and the constants of the
construction** ([WL] `lem:background-gauge`, `eq:background-gauge-conditions`,
`eq:cauchy-constants`, `prop:new-deviation`, `app:constants`; Core `thm:minimiser` on a support,
`thm:support`).  For a compact connected gauge group with log radius `r`, an odd `L ≥ 49` and
`ε > 0` there are a grid `L ^ m`, a separation `R₂`, cutoffs `a₁ ≤ a₀` with `a₁ ≤ ε` and `a₀` at
most the constant `c₂` of Core `prop:regular-averages` at `r`, and `B₃ ≥ 1`, at which the minimal
configurations on a support form one regular orbit, and a block exponent `e₀`, such that the
following holds.  For every setting `P`, all constants `C` of the construction with `C.m ≥ e₀`, and
`c_𝖿, c_F > 0`, `c_G ≥ 5` and `β` fixed before `γ`, for all small `γ`, at every field of the support
of a term of order `n ≥ 1` of a chain run, with the radius `𝖺 = 𝖺_n` of the step
(`eq:step-radius`) and `R = min(3/4, c_F/(2 c_G)) 𝖺`:

* `L R₂ L ^ m ≤ M` and `2 (L ^ n + 8 M) ≤ M L ^ n` for the block size `M` of the run;
* `δ̄_n ≤ a^v_1` and `B₃' δ̄_n ≤ a₀`, with the number `B₃'` of the minimisers of the run;
* `0 < R ≤ 𝖺`, `R ≤ 1/512`, `10 R ≤ c_F 𝖺` and `R ≤ B₃ a₁ R₂ L ^ m`;
* on a term without large-field regions the background with its current lies in `𝒮_n(U_n)` on every
  set of sites (`eq:space-of-step`).

These are hypotheses on numbers, and the membership of the background pair, of
`InsertionGroup.norm_ofCurrent_le_of_axialBackground` with `H ≥ B₃` and the collar `8 M`.  The
theorem is used at `r = P.r`, the log radius of the run: the conclusions above hold for every `P`,
and only the hypothesis `a₀ ≤ c₂` of that estimate reads the log radius of the run. -/
theorem exists_eventually_comparisonGaugeData [ConnectedSpace G.carrier] {r : ℝ}
    (hr : G.IsLogRadius r) (hodd : Odd L) (hL : 49 ≤ L) (ε : ℝ) (hε : 0 < ε) :
    ∃ (m R₂ e₀ : ℕ) (a₀ a₁ B₃ : ℝ), 2 ≤ m ∧ 21 * L ≤ R₂ ∧ 0 < a₁ ∧
      a₁ ≤ ε ∧ 1 ≤ B₃ ∧ 2 * B₃ * a₁ ≤ a₀ ∧ a₁ ≤ a₀ ∧
      a₀ ≤ regAvgSmallConst G r L ∧
      RetainedSupportOrbitAtCutoffs G.lieInput_of_compactSpace L m R₂ a₀ a₁ B₃ ∧
      ∀ (P : ZeroCouplingSetting G L) (C : PreCouplingConstants L) (eMc : ℕ)
        (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (cf cF cG β : ℝ),
        e₀ ≤ C.m → C.toConstructionExponents.IsStageZero → 0 < cf → 0 < cF → 5 ≤ cG →
        ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
          (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
          (z : Z.TermField) (a R : ℝ),
          a = stepRadius cf ((Z.setting.parameterSystem Z.run.x).α₀ z.n)
            ((Z.setting.parameterSystem Z.run.x).α₁ z.n) →
          R = min (3 / 4) (cF / (2 * cG)) * a →
          L * R₂ * L ^ m ≤ Z.setting.cubeSystem.M ∧
          2 * (L ^ z.n + 8 * Z.setting.cubeSystem.M) ≤ Z.setting.cubeSystem.M * L ^ z.n ∧
          Z.runData.δ z.n ≤ Z.runData.c.a₁v ∧
          Z.runData.c.minimiser.B₃ * Z.runData.δ z.n ≤ a₀ ∧
          0 < R ∧ R ≤ a ∧ R ≤ 1 / 512 ∧ 10 * R ≤ cF * a ∧ R ≤ B₃ * a₁ * R₂ * (L ^ m : ℕ) ∧
          (z.term.label.NoLargeFields → ∀ X : Finset (Site Z.scales.size),
            PairOn.ofCurrent (Z.scales.spacing 0) Z.runData.c.hG X z.backgroundConfig ∈
              stepNbhd G Z.scales β cF z.n a z.backgroundConfig X) := by
  obtain ⟨m, R₂, e₀, a₀, a₁, B₃, hm, hR₂, ha₁, ha₁ε, hB₃, hB₃a, ha₁₀, ha₀, hOrbit, hblock⟩ :=
    exists_comparisonGaugeConstants G.lieInput_of_compactSpace hr hε L hodd hL
  refine ⟨m, R₂, e₀, a₀, a₁, B₃, hm, hR₂, ha₁, ha₁ε, hB₃, hB₃a, ha₁₀, ha₀, hOrbit,
    fun P C eMc O Hc cf cF cG β he hC hcf hcF hcG ↦ ?_⟩
  obtain ⟨hM, hcollar⟩ := hblock C.m he
  have hL₀ : 0 < L := NeZero.pos L
  have hR₂₀ : 0 < R₂ := by omega
  exact C.eventually_comparisonGaugeData P eMc O Hc cf cF cG β hM hcollar
    (ha₁.trans_le ha₁₀) (by positivity) hC hcf hcF hcG

end CoreLean.WilsonLoop.PreCouplingConstants
