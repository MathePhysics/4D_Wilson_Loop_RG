import CoreLean.WilsonLoop.Proof.Reduction
import CoreLean.WilsonLoop.Proof.FlowData

/-!
# The RG construction of [WL] and its results

This file holds the one statement which remains to be proved for [WL] Theorem 1.5 and its
Nonvanishing proposition, `CoreLean.WilsonLoop.exists_flowData_stepCoefficients`, and derives
from it the RG construction with the four results of [WL] on which the two rest:

* the coupling flow, [WL] `thm:coupling-flow`.  It is **proved**
  (`CoreLean.WilsonLoop.FlowData.couplingFlow`) from the two results of [WL] Section 4 about the
  coefficients of the flow, `prop:coefficients` and `thm:one-loop-window`, which are fields of
  the structure `CoreLean.WilsonLoop.FlowData`;
* the uniform bound ([WL] `thm:uniform-bound`), the comparison of two cutoffs
  ([WL] `thm:cauchy`), and the nonvanishing ([WL] `prop:nonvanishing`), which are the conclusion
  of the remaining statement.

`CoreLean.WilsonLoop.boundAndLimit` follows by
`CoreLean.WilsonLoop.RGConstruction.boundAndLimit_of`.

## Why there is one remaining statement and not two

The remaining statement has two parts of different kinds: the existence of the constants and of
the coefficients of the flow with the properties of [WL] Section 4 (a `FlowData`), and the
existence of step coefficients for which the construction with the couplings of that flow has
the three results.  They cannot be two independent theorems.  The densities of the construction
of [WL] are not yet defined in Lean, so that a `FlowData` is not tied to them, and

* the first part alone has no content: constant coefficients form a `FlowData`;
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
`blockingThreshold`) there are

* a `FlowData` for the first coefficient `c = 11 κ / (48 π²)` of the `β`-function of `G`
  ([WL] `eq:one-loop-coefficient`, `GaugeGroup.oneLoopCoefficient`): constants of the
  construction with the conditions of [WL] Sections 3 and 4 (`ConstructionConstants`) and the
  decrease `A = 2 c ln L` per step at zero coupling, coefficients `b_{k+1}` at zero coupling with
  the window of [WL] `thm:one-loop-window`, and coefficients `β_{k+1} + β^c_{k+1}` on the
  histories of the tube of every target with the bound and the continuity of
  [WL] `prop:coefficients`;
* step coefficients `μ` and `ζ` ([WL] `def:step-factor`)

such that the RG construction which they form has the uniform bound ([WL] `thm:uniform-bound`),
the comparison of two cutoffs ([WL] `thm:cauchy`), and the nonvanishing
([WL] `prop:nonvanishing`).  In this RG construction the running couplings are *defined* from
the coefficients as in [WL] (`FlowData.runningCoupling`: the flow which starts at the smallest
bare coupling for which it ends at `ḡ`); they do not depend on the torus.  The stopping index and
the level threshold are those of [WL] `def:stopping-index` and `eq:level-threshold`, and the
constants of the window are `b = 2 c ln L - δ'`, `b' = 2 c ln L + δ'`
(`FlowData.hasOneLoopRate`).  The coupling flow
[WL] `thm:coupling-flow` is not part of this statement: it is proved for every `FlowData` in
`FlowData.couplingFlow`.

The three results have content only jointly, and for this reason they stand under one
quantifier over the step coefficients.  The uniform bound alone holds with `μ = ζ = 0`, for
which the normalisation is `1` and `|W_K(𝒞)| = |𝔼_K[W_𝒞]| ≤ 1`, and the uniform bound and the
comparison of two cutoffs hold together for step coefficients which make the normalisation of
a loop of `P` bonds equal to `e^{P K}` (compare `CoreLean.WilsonLoop.boundOnly_trivial`).  Only
the nonvanishing excludes such choices.

**What is not tied to the construction of [WL].**  In [WL] the data are those of one
construction: `β K ḡ k` is the sum of the coefficients in infinite volume
(`eq:beta-definition`) of the two families of regular terms which the step `k + 1` creates from
the densities of a history of the tube of `(K, ḡ)`, `bz k` is the part of order zero of the
first of them (`eq:beta-split`), and `μ`, `ζ` are the perimeter and corner coefficients of the
step factors of the densities of the construction started at `g₀(K, ḡ)` (`eq:step-factor`).
The densities, the families of their terms, the `R`-operation, and the step factors are not yet
defined in Lean, and the statement asserts only that data with the stated properties exist; it
does not say that they are the ones of [WL].  The decrease per step at zero coupling is pinned,
`A = 2 c ln L` with the one-loop coefficient `c` of `G` (`FlowData.A_eq`), so that the bare
couplings run at the rate of [WL].  It is not vacuous for that: the three results are statements
about the expectations `𝔼_K` of the lattice theory at the bare couplings of the flow.  The
condition `bUpp_mul_sq_le_inv` of `ConstructionConstants` is not in [WL]; it holds for `γ`
small, as the other conditions on `γ` do. -/
theorem exists_flowData_stepCoefficients (G : GaugeGroup N) [CompactSpace G.carrier]
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (F : FlowData G.oneLoopCoefficient L)
      (μ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → ℂ)
      (ζ : ℕ → ℝ → ℕ → (G.carrier → ℂ) → Fin 4 × Bool → Fin 4 × Bool → ℂ),
      (F.rgConstruction G μ ζ).UniformBound Λstar ∧
      (F.rgConstruction G μ ζ).CutoffComparison Λstar ∧
      Nonvanishing (F.rgConstruction G μ ζ) Λstar := by
  sorry

/-- The RG construction of [WL] with the four results from which Theorem 1.5 and the
Nonvanishing proposition follow, for every odd `L ≥ L₀(Λ_*)`.  The coupling flow, with the
one-loop coefficient of `G`, is the proved `FlowData.couplingFlow`; the other three are
`exists_flowData_stepCoefficients`. -/
theorem exists_rgConstruction (G : GaugeGroup N) [CompactSpace G.carrier]
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ rg : RGConstruction G L,
      rg.CouplingFlow G.oneLoopCoefficient ∧ rg.UniformBound Λstar ∧
        rg.CutoffComparison Λstar ∧ Nonvanishing rg Λstar := by
  obtain ⟨F, μ, ζ, h⟩ := exists_flowData_stepCoefficients G hconn hsimple Λstar L hΛ hOdd hL
  exact ⟨F.rgConstruction G μ ζ, F.couplingFlow G μ ζ, h⟩

end WilsonLoop

end CoreLean
