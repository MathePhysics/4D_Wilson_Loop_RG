module

public import CoreLean.WilsonLoop.Proof.Construction

/-!
# Theorem 1.5 of [WL] (Uniform Bound and Limit)

The headline is `CoreLean.WilsonLoop.boundAndLimit`: for a compact connected group `G ⊂ U(N)`
(`[CompactSpace G.carrier]`, `[ConnectedSpace G.carrier]`) with simple Lie algebra, every
`Λ_* ≥ 2`, and every odd blocking factor `L ≥ L₀(Λ_*)` with the explicit `L₀` of [WL]
`eq:blocking-factor-condition` (`blockingThreshold`), at the settings `P` of the construction
(`ZeroCouplingSetting.wlRegime`) there is an RG construction which is the construction of [WL]
(`RGConstruction.IsWLConstruction`, `def:construction`) and for which [WL] Theorem 1.5
(`BoundAndLimit`) and the Nonvanishing proposition (`Nonvanishing`) hold.  In it the constants of
the window of the bare coupling are those of [WL] `thm:coupling-flow`, `b = 2 c ln L - δ'` and
`b' = 2 c ln L + δ'` with the one-loop coefficient `c = 11 κ / (48 π²)` of `G`
(`CoreLean.GaugeGroup.oneLoopCoefficient`), and the running couplings and the step coefficients
depend neither on the torus nor on the loops.  `CoreLean.WilsonLoop.exists_boundAndLimit` forgets
the identities of the construction, and `CoreLean.WilsonLoop.existentialBoundAndLimit` derives
from it the construction-free form `ExistentialBoundAndLimit`.

The construction and its estimates remain to be formalised in the three statements from which
`CoreLean.WilsonLoop.exists_isWLConstruction_stoppingTermEstimates_of_window` is proved
(`CoreLean.WilsonLoop.exists_isWLConstruction_hasDensities_of_window`,
`CoreLean.WilsonLoop.exists_eventually_hasStoppingTermEstimates_of_hasDensities`, which is proved
from its three parts in `Proof/StoppingTermSteps.lean`,
`CoreLean.WilsonLoop.exists_eventually_hasTwoRunTermBounds_of_hasDensities`, which is proved
from the estimates at the stopping step and its two parts in `Proof/TwoRunTermSteps.lean`), and
the one-loop window of the coefficients at zero coupling,
`CoreLean.WilsonLoop.exists_abs_sum_zeroCouplingCoeff_sub_le`, in the two estimates of symbols from
which it is proved,
`CoreLean.WilsonLoop.exists_gaussianTotal_symbol_sub_le` and
`CoreLean.WilsonLoop.exists_gaussianTotal_symbol_sub_oneLoop_le`; the coupling flow is proved from
the identities of the construction in
`CoreLean.WilsonLoop.RGConstruction.IsWLConstruction.couplingFlow`.

## The construction: characterised by its defining identities

[WL] defines one RG construction (`def:construction`) and proves its results.  The headline asserts
that there is an RG construction with the identities by which [WL] defines it
(`RGConstruction.IsWLConstruction`), rather than evaluating a concrete definition: the proofs of
the estimates are to use these identities, not unfold a definition, and the identities are the
paper's own.  Without them the statement says little: an RG construction with free step
coefficients `μ`, `ζ` can make the bound and the limit trivial (`boundOnly_trivial`), and the
nonvanishing constrains them only character by character at small coupling.

The predicate pins the constants and the stopping index of [WL] (`def:stopping-index`), the decrease
`A = 2 c ln L`, the block size and the window constant `C_W` of the setting; the running couplings,
as the flow of `β_{k+1} + β^c_{k+1}` from the bare coupling ending at `ḡ`, whose inverse squares
are histories of the tube, with `β_{k+1}` defined from the setting (`eq:beta-definition`,
`ZeroCouplingSetting.historyStepBeta`); and the step factors `κ_j(C, χ)`, as those recovered from
the conditional words of the run (`eq:recover-step`) on every loop of the ensembles of `thm:main`
(`RGConstruction.IsWLConstruction.isChainLoopAt`), which determine `μ`, `ζ` up to a gauge freedom
which the normalisation does not see.  The bare coupling is one of the solutions of
`thm:coupling-flow`, of which [WL] asserts existence, not uniqueness.  Still free, each a debt:
the coefficients `β^c` of the second family, pinned only by their causality, continuity and the
bound `C₉ C_δ E^c_0 ĝ^{κ₀-4}`, for constants `T` of the terms (`TermConstants`, [WL]
`app:constants`, stage 4) whose `C₉`, `δ₄` and lower bound of `E^c_0` are not formalised
(`β^c ≡ 0` satisfies this; ledger #2114, gated by #113), and the numbers of the run data `𝔇`
beyond those of `ParameterConstants.RunFamily.IsWLRun` and
`ParameterConstants.RunFamily.HasTermBounds`.  In `boundAndLimit` the constants `T` of the terms
are existential together with `PC`, which contains `γ`, so the bound of `β^c` there is no stronger
than a free constant; the order of [WL] Appendix A, `T` before `C_W` and `γ`, and the construction
at every small `γ`, is `exists_isWLConstruction_boundAndLimit_of_window`, from which the headline
follows.

## The settings: the order of choice of [WL] Appendix A

The coefficients `b_{k+1}` at zero coupling are formed at a setting `P` (`ZeroCouplingSetting`):
the log radius, the numbers of Core `thm:minimiser` (`M₁ = L^{eM₁}`, `R₂`, `a^v_0`, `a^v_1`, `B₃`)
and the block size `M = L^e`.  They are chosen in this order, and "`∀ᶠ P in wlRegime`" is that order
of choice, for the filter `ZeroCouplingSetting.wlRegime`, the infimum of three:
* the numbers of `thm:minimiser` belong to stage 2 of [WL] `app:constants`, the numbers of the Core
  which depend on `L` and `G` only.  The Core chooses `M₁` and `R₂` beyond bounds of this kind and
  then `a^v_0` below bounds in terms of them (the proof of `thm:minimiser`, "Constants"):
  `ZeroCouplingSetting.minimiserThresholds`, the settings with `eM₁ ≥ e₀`, `R₂ ≥ R₀` and
  `a^v_0 ≤ ā₀(eM₁, R₂)`;
* `a^v_1` is chosen after `a^v_0`, and it is small: `ZeroCouplingSetting.regime`, the settings with
  `2 B₃ a^v_1` below and `M` beyond numbers which do not depend on the setting;
* stage 3 chooses `M` after all these numbers: `ZeroCouplingSetting.largeBlock`.  Among its lower
  bounds is the layer condition `M_c ≥ L (R₂ + 1) M₁` of Core `eq:layer-condition` with
  `M ≥ L² M_c`.

So the headline is a statement about the settings whose numbers are beyond thresholds chosen in this
order, not about all numbers with which the conclusion of `thm:minimiser` holds.

The construction forces the layer condition (`RGConstruction.IsWLConstruction.layerCondition`),
which fails at settings of every set of the coarser `ZeroCouplingSetting.regime`
(`ZeroCouplingSetting.frequently_not_layerCondition_regime`), so the statement could not be made
over `regime`.  The filter has settings (`ZeroCouplingSetting.wlRegime_neBot`), which gives
`exists_boundAndLimit`.
-/

@[expose] public section

noncomputable section

namespace CoreLean
namespace WilsonLoop

variable {N : ℕ}

variable (G : GaugeGroup N) [CompactSpace G.carrier]

/-- **Theorem 1.5 of [WL] and the Nonvanishing proposition in the order of choice of [WL]
Appendix A**: for every `Λ_* ≥ 2` and every odd `L ≥ L₀(Λ_*)`, at every setting `P` of
`ZeroCouplingSetting.wlRegime` there are constants `T` of the terms (`TermConstants`: `κ₀ ≥ 13`,
`E₀`, `E^c_0`, `C₉`, `δ₄`; stage 4) such that for every constant `C_W ≥ 0` of the one-loop window
of `P` one can fix `C` with this `C_W` at stage 6 of [WL] `app:constants`. For every small enough
`γ > 0` (stage 6, last) there are coefficients `β^c` of the second family with
`|β^c_{k+1}| ≤ C₉ C_δ E^c_0 ĝ_{k+1}^{κ₀ - 4}`, run data `𝔇` and an RG construction which is the
construction of [WL] with these data and has the bound, the limit and the nonvanishing
(`ZeroCouplingSetting.ExistsWLConstruction`).  The headline `boundAndLimit` is this statement at
one `γ`. -/
theorem exists_isWLConstruction_boundAndLimit_of_window [ConnectedSpace G.carrier]
    (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∃ T : TermConstants, ∀ CW : ℝ, 0 ≤ CW →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        2 * G.oneLoopCoefficient * Real.log L * ((n : ℝ) - m)| ≤ CW) →
      P.ExistsWLConstruction T CW fun w ↦ BoundAndLimit w.rg Λstar ∧ Nonvanishing w.rg Λstar := by
  have := hsimple.neZero
  filter_upwards [exists_isWLConstruction_uniformBound_of_window G hsimple Λstar L hΛ hOdd hL]
    with P ⟨T, h⟩
  exact ⟨T, fun CW hCW hwin ↦ (h CW hCW hwin).mono fun w h ↦
    ⟨RGConstruction.boundAndLimit_of w.isWLConstruction.couplingFlow h.1 h.2.1, h.2.2⟩⟩

/-- **Theorem 1.5 of [WL]** (Uniform Bound and Limit), with the Nonvanishing proposition of [WL],
for the construction of [WL].  For every `Λ_* ≥ 2` and every odd blocking factor
`L ≥ L₀(Λ_*) = max(2^52, 4 Λ_*² L₀^×)` ([WL] `eq:blocking-factor-condition`), at every setting `P`
of the coefficients at zero coupling whose numbers of Core `thm:minimiser` are beyond thresholds
(`M₁` and `R₂` large, then `a^v_0` small, then `a^v_1` small) and whose block size is large after
these numbers (`ZeroCouplingSetting.wlRegime`, the order of choice of [WL] Appendix A),
there are constants `T` of the terms (`TermConstants`), constants `PC` of the construction,
coefficients `β^c` of the second family, run data `𝔇` and an RG construction which is the
construction of [WL] with these data (`RGConstruction.IsWLConstruction`, `def:construction`;
among its identities `|β^c_{k+1}| ≤ C₉ C_δ E^c_{k+1}`, `E^c_{k+1} = E^c_0 ĝ_{k+1}^{κ₀ - 4}`) and
for which the bound, the limit (`BoundAndLimit`, whose window is that of [WL] `thm:coupling-flow`
for the one-loop coefficient of `G`) and the nonvanishing (`Nonvanishing`) hold.  The group is
compact and connected ([WL] `sec:lattice-theory`, the Core's `sec:group`), as the typeclasses
`[CompactSpace G.carrier]` and `[ConnectedSpace G.carrier]`.

Here `T` is existential together with `PC`, which contains `γ`.  The order of [WL] Appendix A,
`T` before `C_W` and `γ` and the construction at every small `γ`, is the statement
`exists_isWLConstruction_boundAndLimit_of_window`, from which this one follows.

What the predicate pins, and what is still free (`β^c` up to its bound, ledger #2114, and some
numbers of the run data), is in the module docstring. -/
theorem boundAndLimit [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L,
      ∃ (T : TermConstants) (PC : ParameterConstants L) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ)
        (𝔇 : PC.RunFamily G) (rg : RGConstruction G L), rg.IsWLConstruction PC T P βc 𝔇 ∧
          BoundAndLimit rg Λstar ∧ Nonvanishing rg Λstar := by
  have := hsimple.neZero
  filter_upwards [(exists_abs_sum_zeroCouplingCoeff_sub_le hsimple).filter_mono
      (ZeroCouplingSetting.wlRegime_le_regime G L),
    exists_isWLConstruction_boundAndLimit_of_window G hsimple Λstar L hΛ hOdd hL]
    with P ⟨CW, hCW, hwin⟩ ⟨T, h⟩
  obtain ⟨w, hQ⟩ := (h CW hCW hwin).exists_wlConstruction
  exact ⟨T, w.PC, w.βc, w.runFamily, w.rg, w.isWLConstruction, hQ⟩

/-- **Theorem 1.5 of [WL] and the Nonvanishing proposition for some RG construction**: the
headline `boundAndLimit` at one setting of `ZeroCouplingSetting.wlRegime`
(`ZeroCouplingSetting.wlRegime_neBot`; `L ≥ 2^52 ≥ 49`), forgetting the identities of the
construction. -/
theorem exists_boundAndLimit [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ rg : RGConstruction G L, BoundAndLimit rg Λstar ∧ Nonvanishing rg Λstar := by
  have := hsimple.neZero
  have h49 : 49 ≤ L := by
    have : (49 : ℝ) ≤ L := le_trans (by norm_num) ((two_pow_le_blockingThreshold Λstar).trans hL)
    exact_mod_cast this
  have := ZeroCouplingSetting.wlRegime_neBot G hOdd h49
  obtain ⟨_, _, _, _, _, rg, -, h⟩ := (boundAndLimit G hsimple Λstar L hΛ hOdd hL).exists
  exact ⟨rg, h⟩

private theorem MainBound.later {W : ℕ → ℂ} {J₀ J₁ : ℕ} {B : ℝ}
    (h : MainBound W J₀ B) (hJ : J₀ ≤ J₁) : MainBound W J₁ B := by
  refine ⟨fun K hK ↦ h.1 K (hJ.trans hK), ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hJ
  simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using (summable_nat_add_iff d).2 h.2

/-- **The construction-free form of Theorem 1.5 and of the Nonvanishing proposition of [WL]**
(`ExistentialBoundAndLimit`), from `exists_boundAndLimit`, with the later of the two starting
cutoffs for each ensemble. -/
theorem existentialBoundAndLimit [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ExistentialBoundAndLimit G := by
  intro Λstar L _ hΛ hOdd hL
  obtain ⟨rg, ⟨hflow, hb⟩, hn⟩ := exists_boundAndLimit G hsimple Λstar L hΛ hOdd hL
  refine ⟨rg.constants, hflow.hasOneLoopRate, rg.bareCoupling, rg.stoppingIndex,
    fun gbar K ↦ rg.stepMass K gbar, fun gbar K ↦ rg.stepCorner K gbar, fun gbar hg hg' ↦
      ⟨hflow.inWindow hg hg', fun q ↦ rg.level_le_stoppingIndex gbar q hg hg'⟩, fun mT ↦ ?_⟩
  obtain ⟨nv, hn⟩ := hn mT
  refine ⟨nv, fun gbar hg hg' q hq ↦ ?_⟩
  obtain ⟨J₀, B, hb⟩ := hb gbar hg hg' mT q hq
  by_cases hsmall : gbar ≤ (nv q).gbar₁
  · obtain ⟨J₁, hn⟩ := hn gbar hg hg' q hq hsmall
    refine ⟨fun d ↦ max (J₀ d) (J₁ d), B, fun E hE ↦ ⟨?_, ?_⟩⟩
    · intro hlevel
      obtain ⟨hj, hB⟩ := hb E hE hlevel
      have hmax : J₀ E.data ≤ max (J₀ E.data) (J₁ E.data) := le_max_left _ _
      refine ⟨hj.trans_le hmax, ?_⟩
      simpa only [MainBound, RGConstruction.renormExpect_eq, RGConstruction.coefficients] using
        hB.later hmax
    · intro _ hD hlen
      obtain ⟨hlevel, _, hmin⟩ := hn E hE hD hlen
      refine ⟨hlevel, fun K hK ↦ ?_⟩
      have hmax : J₁ E.data ≤ max (J₀ E.data) (J₁ E.data) := le_max_right _ _
      simpa only [RGConstruction.renormExpect_eq, RGConstruction.coefficients] using
        hmin K (hmax.trans hK)
  · refine ⟨J₀, B, fun E hE ↦ ⟨?_, ?_⟩⟩
    · intro hlevel
      obtain ⟨hj, hB⟩ := hb E hE hlevel
      refine ⟨hj, ?_⟩
      simpa only [MainBound, RGConstruction.renormExpect_eq, RGConstruction.coefficients] using hB
    · intro hg₁
      exact (hsmall hg₁).elim

end WilsonLoop
end CoreLean
