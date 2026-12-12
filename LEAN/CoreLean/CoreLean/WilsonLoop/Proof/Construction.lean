import CoreLean.WilsonLoop.Core.OneLoopWindow
import CoreLean.WilsonLoop.Proof.Reduction
import CoreLean.WilsonLoop.Proof.FlowData
import CoreLean.WilsonLoop.Core.MovedPairAnalytic
import CoreLean.WilsonLoop.Core.StepMoveFieldLocality

/-!
# The RG construction of [WL] and its results

This file holds the statement about the construction which remains to be proved for [WL]
Theorem 1.5 and its Nonvanishing proposition,
`CoreLean.WilsonLoop.exists_flowData_stepCoefficients_of_window`, derives from it and the one-loop
window the RG construction of `CoreLean.WilsonLoop.exists_flowData_stepCoefficients`, and from
that the four results of [WL] on which the two rest:

* the coupling flow, [WL] `thm:coupling-flow`.  It is **proved**
  (`CoreLean.WilsonLoop.FlowData.couplingFlow`) from the two results of [WL] Section 4 about the
  coefficients of the flow, `prop:coefficients` and `thm:one-loop-window`, which are fields of
  the structure `CoreLean.WilsonLoop.FlowData`;
* the uniform bound ([WL] `thm:uniform-bound`), the comparison of two cutoffs
  ([WL] `thm:cauchy`), and the nonvanishing ([WL] `prop:nonvanishing`), which are the conclusion
  of the remaining statement.

The coefficients `b_{k+1}` at zero coupling are the defined `CoreLean.WilsonLoop.zeroCouplingCoeff`
(`Core/ZeroCoupling.lean`), and their window ([WL] `thm:one-loop-window`) is the theorem
`CoreLean.WilsonLoop.exists_abs_sum_zeroCouplingCoeff_sub_le` about them
(`Core/OneLoopWindow.lean`), which gives the constant `C_W` with which the remaining statement is
applied.

`CoreLean.WilsonLoop.boundAndLimit` follows by
`CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of`.

## Why there is one remaining statement and not two

The remaining statement has two parts of different kinds: the existence of the constants and of
the coefficients of the flow with the properties of [WL] Section 4 (a `FlowData`), and the
existence of step coefficients for which the construction with the couplings of that flow has
the three results.  They cannot be two independent theorems.  The densities of the construction
of [WL] are not yet defined in Lean, so that a `FlowData` is not tied to them, and

* the first part alone has little content: for constant `b`, constant coefficients form a
  `FlowData`, and for the defined `b` it says that some coefficients are close to `b`;
* the second part for every `FlowData` is not what [WL] proves: its bare couplings are those
  of the flow of the coefficients of its own densities, and its results are about the lattice
  theory at these bare couplings;
* the second part for a `FlowData` chosen by `Classical.choice` from the first could never be
  proved.

The two parts therefore share the existential quantifier over the `FlowData`.
-/

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **The statement which remains to be proved.**  For `Λ_* ≥ 2` and every odd blocking factor
`L ≥ L₀(Λ_*) = max(2^52, 4 Λ_*² L₀^×)` ([WL] `eq:blocking-factor-condition`,
`blockingThreshold`), in the regime of the settings of the coefficients at zero coupling
(`ZeroCouplingSetting.regime`), for every number `C_W ≥ 0` of the one-loop window of the
coefficients `b_{k+1}` at zero coupling (`zeroCouplingCoeff`, [WL] `eq:beta-split`) there are

* a `FlowData` for the first coefficient `c = 11 κ / (48 π²)` of the `β`-function of `G`
  ([WL] `eq:one-loop-coefficient`, `GaugeGroup.oneLoopCoefficient`) and these `b`, with the
  window constant `C_W`: constants of the construction with the conditions of [WL] Sections 3
  and 4 (`ConstructionConstants`, in which `γ` is chosen after `C_W`, [WL] `eq:flow-gamma`) and the
  decrease `A = 2 c ln L` per step at zero coupling, and coefficients `β_{k+1} + β^c_{k+1}` on the
  histories of the tube of every target with the continuity and the bound `|β - b| ≤ δ'` of
  [WL] `prop:coefficients`;
* step coefficients `μ` and `ζ` ([WL] `def:step-factor`)

such that the RG construction which they form has the uniform bound ([WL] `thm:uniform-bound`),
the comparison of two cutoffs ([WL] `thm:cauchy`), and the nonvanishing
([WL] `prop:nonvanishing`).  In this RG construction the running couplings are *defined* from
the coefficients as in [WL] (`FlowData.runningCoupling`: the flow which starts at the smallest
bare coupling for which it ends at `ḡ`); they do not depend on the torus.  The stopping index and
the level threshold are those of [WL] `def:stopping-index` and `eq:level-threshold`, and the
constants of the window are `b = 2 c ln L - δ'`, `b' = 2 c ln L + δ'`
(`FlowData.hasOneLoopRate`).  The coupling flow [WL] `thm:coupling-flow` is not part of this
statement: it is proved for every `FlowData` in `FlowData.couplingFlow`.  The window itself is
the theorem `exists_abs_sum_zeroCouplingCoeff_sub_le` ([WL] `thm:one-loop-window`), about the
defined coefficients; `exists_flowData_stepCoefficients` combines the two.

The three results have content only jointly, and for this reason they stand under one
quantifier over the step coefficients.  The uniform bound alone holds with `μ = ζ = 0`, for
which the normalisation is `1` and `|W_K(𝒞)| = |𝔼_K[W_𝒞]| ≤ 1`, and the uniform bound and the
comparison of two cutoffs hold together for step coefficients which make the normalisation of
a loop of `P` bonds equal to `e^{P K}` (compare `CoreLean.WilsonLoop.boundOnly_trivial`).  Only
the nonvanishing excludes such choices.

**What is not tied to the construction of [WL].**  The coefficients `b` at zero coupling are those
of [WL] (`zeroCouplingCoeff`, from the Gaussian normalisation `Z^{(k)}` and the polarisation
coefficient).  In [WL] the other data are those of the same construction: `β K ḡ k` is the sum of
the coefficients in infinite volume (`eq:beta-definition`) of the two families of regular terms
which the step `k + 1` creates from the densities of a history of the tube of `(K, ḡ)`, and `μ`,
`ζ` are the perimeter and corner coefficients of the step factors of the densities of the
construction started at `g₀(K, ḡ)` (`eq:step-factor`).  The densities, the families of their
terms, the `R`-operation, and the step factors are not yet defined in Lean, and the statement
asserts only that data with the stated properties exist; it does not say that they are the ones
of [WL].  The coefficients `β` are tied to `b` by `|β - b| ≤ δ'`, and the decrease per step at
zero coupling is pinned, `A = 2 c ln L`, so that the bare couplings run at the rate of [WL].  It
is not vacuous for that: the three results are statements about the expectations `𝔼_K` of the
lattice theory at the bare couplings of the flow.  The condition `bUpp_mul_sq_le_inv` of
`ConstructionConstants` is not in [WL]; it holds for `γ` small, as the other conditions on `γ`
do. -/
theorem exists_flowData_stepCoefficients_of_window (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ CW : ℝ, 0 ≤ CW →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW) →
      ∃ F : FlowData G.oneLoopCoefficient L (zeroCouplingCoeff P), F.CW = CW ∧
        ∃ (μ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
          (ζ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ),
          (F.rgConstruction G μ ζ).UniformBound Λstar ∧
          (F.rgConstruction G μ ζ).CutoffComparison Λstar ∧
          Nonvanishing (F.rgConstruction G μ ζ) Λstar := by
  -- Infrastructure built for this statement, recorded here so that the dependency graph shows
  -- it until the steps that use it are stated: the expansion of the words of the dressed loop
  -- at the step ([WL] `lem:word-expansion`, with covariant insertions analytic along the moved
  -- pairs) and the locality of the field `B'(A)` of a fluctuation ([WL]
  -- `sec:localisation-expansion`), inputs of the localisation expansion of `thm:uniform-bound`.
  have _ :=
    @HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong.{0, 0}
  have _ := @HistoryTests.stepMoveField_apply_congr
  sorry

/-- **The RG construction with the coefficients at zero coupling of [WL]**: for `Λ_* ≥ 2` and
every odd `L ≥ L₀(Λ_*)`, at every setting of the coefficients at zero coupling in the regime
(`ZeroCouplingSetting.regime`: `a^v_1` small and `M = L^e` large, the regime of [WL]
`lem:zero-coupling-family` and `thm:one-loop-window`) there are a `FlowData` for the one-loop
coefficient of `G` and the coefficients `b = zeroCouplingCoeff P` of [WL] `eq:beta-split`, and
step coefficients, such that the RG construction has the uniform bound, the comparison of two
cutoffs, and the nonvanishing.  It follows from the one-loop window ([WL] `thm:one-loop-window`,
`exists_abs_sum_zeroCouplingCoeff_sub_le`), which gives `C_W` in the regime, and
`exists_flowData_stepCoefficients_of_window`.  That `b` does not depend on the setting is
`eventuallyConst_zeroCouplingCoeff`, and that the regime has settings is
`ZeroCouplingSetting.regime_neBot`. -/
theorem exists_flowData_stepCoefficients (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.regime G L,
      ∃ (F : FlowData G.oneLoopCoefficient L (zeroCouplingCoeff P))
        (μ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
        (ζ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ),
        (F.rgConstruction G μ ζ).UniformBound Λstar ∧
        (F.rgConstruction G μ ζ).CutoffComparison Λstar ∧
        Nonvanishing (F.rgConstruction G μ ζ) Λstar := by
  have := hsimple.neZero
  exact ((exists_abs_sum_zeroCouplingCoeff_sub_le hsimple).and
    (exists_flowData_stepCoefficients_of_window G hsimple Λstar L hΛ hOdd hL)).mono
    fun P ⟨⟨CW, hCW, hwin⟩, h⟩ ↦
      let ⟨F, _, μ, ζ, hF⟩ := h CW hCW hwin
      ⟨F, μ, ζ, hF⟩

/-- The RG construction of [WL] with the four results from which Theorem 1.5 and the
Nonvanishing proposition follow, for every odd `L ≥ L₀(Λ_*)`.  The coupling flow, with the
one-loop coefficient of `G`, is the proved `FlowData.couplingFlow`; the other three are
`exists_flowData_stepCoefficients`, at a setting of the regime (`ZeroCouplingSetting.regime_neBot`).
-/
theorem exists_rgConstruction (G : GaugeGroup N) [CompactSpace G.carrier]
    [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ rg : RGConstruction G L,
      rg.CouplingFlow G.oneLoopCoefficient ∧ rg.UniformBound Λstar ∧
        rg.CutoffComparison Λstar ∧ Nonvanishing rg Λstar := by
  have := hsimple.neZero
  have h3 : 3 ≤ L := by
    have : (3 : ℝ) ≤ L := le_trans (by norm_num) ((two_pow_le_blockingThreshold Λstar).trans hL)
    exact_mod_cast this
  have := ZeroCouplingSetting.regime_neBot G hOdd h3
  obtain ⟨_, F, μ, ζ, h⟩ :=
    (exists_flowData_stepCoefficients G hsimple Λstar L hΛ hOdd hL).exists
  exact ⟨F.rgConstruction G μ ζ, F.couplingFlow G μ ζ, h⟩

end WilsonLoop

end CoreLean
