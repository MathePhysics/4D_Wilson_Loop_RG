module

public import CoreLean.WilsonLoop.Proof.StoppingTermSteps
public import CoreLean.WilsonLoop.Proof.CanonicalLoops
public import CoreLean.WilsonLoop.Proof.SummedTermBounds
public import CoreLean.WilsonLoop.Proof.TwoRunTermSteps

/-!
# The estimates at the stopping step and on two runs from the summed loop

[WL] `thm:uniform-bound`, `thm:cauchy` and `prop:nonvanishing` read the labelled terms at the
stopping step only through their masses `Z_ℓ` and their numerators `Z_ℓ ⟨Ŵ_ℓ⟩_ℓ`, and through the
bounds of the loops (`lem:term-bound`).  A summed loop has the numerators of the carried loop, so
the bounds of `lem:term-bound` for a summed loop
(`ZeroCouplingSetting.WLConstruction.HasSummedTermBounds`) serve in the place of those for the
carried loop: the weight of the large-field terms, the matching of two runs and the bounds of the
young pairs are those of the terms with the carried loop.  The bounds of the young pairs are taken
as they are (`ZeroCouplingSetting.WLConstruction.HasPairBounds`); their own proof reads the carried
loop on the terms keyed by their histories, which are finer than the labels.

The replacement of the loop is an operation on any labelled terms (`StoppingTerms.replaceLoop`,
`Proof/StoppingTermsLoop.lean`), which keeps the matching and the bounds of the pairs
(`StoppingTerms.HasMatchedPairBounds.replaceLoop`).

## Main definitions

* `ZeroCouplingSetting.WLConstruction.summedStoppingTermsSucc`: the labelled terms of run B with a
  summed loop, typed at the step `K' + 1`.

## Main statements

* `ZeroCouplingSetting.WLConstruction.hasMatchedPairBounds_summedStoppingTerms`: the matching and
  the pair bounds of two runs pass from the carried loops to the summed loops.
* `ZeroCouplingSetting.WLConstruction.HasStoppingValue.hasStoppingEstimates_of_summed`,
  `ZeroCouplingSetting.WLConstruction.HasStoppingValue.hasTwoRunTermBounds_of_summed`: the estimates
  at the stopping step and the bounds on two runs from the bounds of the summed loops.
* `exists_eventually_hasStoppingEstimates_hasTwoRunTermBounds_of_hasDensities`: both for every
  construction of [WL] with the densities of the Core.

## References

* [WL] `thm:stopping-identity`, `lem:term-bound`, `prop:large-field-weight`, `thm:uniform-bound`,
  `lem:matched-decomposition`, `thm:lf-comparison`, `sec:cauchy-proof`, `thm:cauchy`,
  `prop:nonvanishing`, `app:constants`.
* Supplement `S-prop:ensemble-operation`.
-/

@[expose] public section

noncomputable section

open scoped NNReal Topology

namespace CoreLean

namespace WilsonLoop

/-! ### The terms of a run with a summed loop -/

namespace ZeroCouplingSetting.WLConstruction

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)
  {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)

/-- Data of the carried loop on `ℓ₀` exist for every run of a construction
(`TubeSetting.nonempty_stoppingTermsData`). -/
instance nonempty_stoppingTermsData {mT q K : ℕ} (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) : Nonempty (w.StoppingTermsData hg hle hK E) :=
  ParameterConstants.TubeSetting.nonempty_stoppingTermsData ..

/-- **The labelled terms of run B with a summed loop** ([WL] `sec:two-runs`): the terms of the run
of the target `(K + 1, ḡ)` at its stopping step (`summedStoppingTerms`), typed at the step `K' + 1`
of run B for the stopping step `K' = K - j_q` of run A, as `stoppingTermsSucc`. -/
def summedStoppingTermsSucc {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G)
    (D : w.SummedStoppingTermsData hg hle (hK.trans K.le_succ) E) :
    StoppingTerms (w.stoppingValue hg hle (hK.trans K.le_succ) E) L
      (K - w.rg.stoppingIndex gbar q + 1) :=
  (w.summedStoppingTerms hg hle hmq (hK.trans K.le_succ) E D).castStep
    (Nat.sub_add_comm (m := 1) hK)

variable {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
  (E : Ensemble (2 * L ^ (mT + q)) G)

/-- The terms of the run of a construction with a summed loop are those of `stoppingTerms` with
another loop (`TubeSetting.exists_summedStoppingTerms_eq_replaceLoop`). -/
theorem exists_summedStoppingTerms_eq_replaceLoop (D : w.SummedStoppingTermsData hg hle hK E)
    (D' : w.StoppingTermsData hg hle hK E) :
    ∃ R : (w.stoppingTerms hg hle hmq hK E D').LoopReplacement,
      w.summedStoppingTerms hg hle hmq hK E D =
        (w.stoppingTerms hg hle hmq hK E D').replaceLoop R :=
  ParameterConstants.TubeSetting.exists_summedStoppingTerms_eq_replaceLoop
    _ _ _ _ _ _ _ _ _ _ _ D D'

/-- The terms of run B with a summed loop are those of `stoppingTermsSucc` with another loop. So
they have the same labels, masses and numerators (`StoppingTerms.termNumerator_replaceLoop`; [WL]
`eq:term-expectation`). -/
theorem exists_summedStoppingTermsSucc_eq_replaceLoop
    (D : w.SummedStoppingTermsData hg hle (hK.trans K.le_succ) E)
    (D' : w.StoppingTermsData hg hle (hK.trans K.le_succ) E) :
    ∃ R : (w.stoppingTermsSucc hg hle hmq hK E D').LoopReplacement,
      w.summedStoppingTermsSucc hg hle hmq hK E D =
        (w.stoppingTermsSucc hg hle hmq hK E D').replaceLoop R := by
  obtain ⟨R, hR⟩ :=
    w.exists_summedStoppingTerms_eq_replaceLoop hg hle hmq (hK.trans K.le_succ) E D D'
  rw [summedStoppingTermsSucc, hR]
  exact StoppingTerms.exists_castStep_replaceLoop _ R _

variable {w hg hle}

/-- **The matching and the pair bounds of two runs pass to the summed loops** ([WL]
`lem:matched-decomposition`, `thm:lf-comparison`, `prop:stopping-shells`): they read the labels, the
masses and the numerators of the terms, which are those of the terms with the carried loops. -/
theorem hasMatchedPairBounds_summedStoppingTerms {DA : w.StoppingTermsData hg hle hK E}
    {DB : w.StoppingTermsData hg hle (hK.trans K.le_succ) E} {m : ℕ} {r : ℝ}
    (h : (w.stoppingTerms hg hle hmq hK E DA).HasMatchedPairBounds
      (w.stoppingTermsSucc hg hle hmq hK E DB) m r)
    (SA : w.SummedStoppingTermsData hg hle hK E)
    (SB : w.SummedStoppingTermsData hg hle (hK.trans K.le_succ) E) :
    (w.summedStoppingTerms hg hle hmq hK E SA).HasMatchedPairBounds
      (w.summedStoppingTermsSucc hg hle hmq hK E SB) m r := by
  obtain ⟨RA, hA⟩ := w.exists_summedStoppingTerms_eq_replaceLoop hg hle hmq hK E SA DA
  obtain ⟨RB, hB⟩ := w.exists_summedStoppingTermsSucc_eq_replaceLoop hg hle hmq hK E SB DB
  rw [hA, hB]
  exact h.replaceLoop RA RB

variable {Λstar : ℝ}

/-- [WL] `prop:large-field-weight` for the terms with any summed loop
(`largeFieldWeight_summedStoppingTerms_iff`). -/
theorem HasLargeFieldWeight.summedStoppingTerms {Bh : ℝ} (hC : w.HasLargeFieldWeight Bh)
    (mT q : ℕ) (hmq : 1 ≤ mT + q) : ∃ δ : ℝ → ℝ, (∀ g, 0 ≤ δ g) ∧
      Filter.Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
      ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G),
        w.rg.constants.qsharp E.repConst g ≤ q →
        ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K) (D : w.SummedStoppingTermsData hg hle hK.le E),
          (w.summedStoppingTerms hg hle hmq hK.le E D).LargeFieldWeight Bh (δ g) := by
  obtain ⟨δ, hδ₀, hδ, hLF⟩ := hC mT q hmq
  refine ⟨δ, hδ₀, hδ, fun g hg hle E hlevel K hK D ↦ ?_⟩
  obtain ⟨D'⟩ : Nonempty (w.StoppingTermsData hg hle hK.le E) := inferInstance
  exact (w.largeFieldWeight_summedStoppingTerms_iff hg hle hmq hK.le E D D').2
    (hLF g hg hle E hlevel K hK D')

/-- **The estimates at the stopping step from the bounds of the summed loops** ([WL] §8,
`thm:stopping-identity`): the value of the identity (`HasStoppingValue`, `eq:two-integrals`), the
bounds of the terms with a summed loop (`HasSummedTermBounds`, `lem:term-bound`) and the weight of
the large-field terms (`HasLargeFieldWeight`, `prop:large-field-weight`) give
`RGConstruction.HasStoppingEstimates`. It is `HasStoppingTermEstimates.hasStoppingEstimates` with
the terms of the summed loop in the convex combination. -/
theorem HasStoppingValue.hasStoppingEstimates_of_summed (c : LargeFieldConstants)
    (hv : w.HasStoppingValue) (hB : w.HasSummedTermBounds Λstar c.weightConstant)
    (hC : w.HasLargeFieldWeight c.historyCoefficient) : w.rg.HasStoppingEstimates Λstar := by
  intro mT q hmq
  obtain ⟨Q, hQ⟩ := hB mT q hmq
  obtain ⟨δ, hδ₀, hδ, hLF⟩ := hC.summedStoppingTerms mT q hmq
  refine ⟨{ Q with
    largeFieldWeight := δ
    largeFieldWeight_nonneg := hδ₀
    tendsto_largeFieldWeight := hδ
    exists_stoppingCombination := fun g hg hle E hE hlevel K hK ↦ ?_ }⟩
  obtain ⟨D, hT, hy⟩ := hQ g hg hle E hE hlevel K hK
  have hL := hLF g hg hle E hlevel K hK D
  rw [← hv mT q hmq g hg hle K hK.le E]
  exact ⟨StoppingTerms.toStoppingCombination hT hL c.weightConstant_le_historyCoefficient,
    fun hd hf ↦ StoppingTerms.le_norm_value_trivialTerm hT (hy hd hf) hL.mass_trivialTerm_ne_zero⟩

/-- **The bounds on two runs from the bounds of the summed loops** ([WL] §9–§11): as
`HasStoppingValue.hasTwoRunTermBounds`, with the bounds of the terms with a summed loop
(`HasSummedTermBounds`, `lem:term-bound`) in the place of those of the carried loop. The weight of
the large-field terms, the matching of the terms (`HasMatchedTerms`) and the bounds of the young
pairs (`HasPairBounds`) are hypotheses on the terms with the carried loops, and pass to the summed
loops (`hasMatchedPairBounds_summedStoppingTerms`). -/
theorem HasStoppingValue.hasTwoRunTermBounds_of_summed (c : LargeFieldConstants)
    (hv : w.HasStoppingValue) (hB : w.HasSummedTermBounds Λstar c.weightConstant)
    (hC : w.HasLargeFieldWeight c.historyCoefficient) (hM : w.HasMatchedTerms Λstar)
    (hP : w.HasPairBounds Λstar) : w.rg.HasTwoRunTermBounds Λstar := by
  refine hv.hasTwoRunTermBounds_of_terms c
    (fun hmq _ hg hle _ hK E ↦ Set.range (w.summedStoppingTerms hg hle hmq hK E))
    (fun mT q hmq ↦ ?_) (fun mT q hmq ↦ ?_) fun mT q hmq g hg hle E hE hlevel ↦ ?_
  · obtain ⟨Q, hQ⟩ := hB mT q hmq
    refine ⟨Q.remainderSum, Q.insertionTotal, fun g hg hle E hE hlevel K hK ↦ ?_⟩
    obtain ⟨D, hT, -⟩ := hQ g hg hle E hE hlevel K hK
    exact ⟨_, ⟨D, rfl⟩, hT⟩
  · obtain ⟨δ, hδ, -, hLF⟩ := hC.summedStoppingTerms mT q hmq
    exact ⟨δ, hδ, fun g hg hle E hlevel K hK ↦
      Set.forall_mem_range.2 (hLF g hg hle E hlevel K hK)⟩
  · obtain ⟨S, C, c₀, ρ, k₀, hc, hρ₀, hρ₁, h⟩ :=
      hM.exists_hasMatchedPairBounds hP hmq hg hle E hE hlevel
    refine ⟨S, C, c₀, ρ, k₀, hc, hρ₀, hρ₁, fun K hK hk ↦
      Set.forall_mem_range.2 fun SA ↦ Set.forall_mem_range.2 fun SB ↦ ?_⟩
    obtain ⟨DA⟩ : Nonempty (w.StoppingTermsData hg hle hK.le E) := inferInstance
    obtain ⟨DB⟩ : Nonempty (w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E) := inferInstance
    exact hasMatchedPairBounds_summedStoppingTerms hmq hK.le E (h K hK hk DA DB) SA SB

end ZeroCouplingSetting.WLConstruction

/-! ### Every construction with the densities of the Core -/

variable {N : ℕ}

/-- **The bounds of the terms with a summed loop for every construction of [WL] with the densities
of the Core** ([WL] `lem:term-bound`, `eq:nonvanishing-quantities`, from `thm:inductive-step` and
`cor:dressed-every-step` for the summed loops, via `TubeSetting.exists_summedLoopFor` and its
open inputs). Beyond a threshold of the constants there is `C_w ≥ 1`, chosen before `γ_♯` and `γ`,
such that the constructions have `ZeroCouplingSetting.WLConstruction.HasSummedTermBounds` with
`C_w`.

The run data are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆`, `s`, `M₀ > 0`
(`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`; Core `def:step-regions`(vi), `eq:a-star`,
`sec:constants`), in the order of `ForallFixedNumbersBeyond`; `C_w` may depend on them. -/
theorem exists_eventually_hasSummedTermBounds_of_hasDensities (G : GaugeGroup N)
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦ ∃ Cw : ℝ, 1 ≤ Cw ∧
      P.ForallWLConstructionsBelow T C eMc O Hc
        (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p)
        (·.HasSummedTermBounds Λstar Cw) := by
  have := hsimple.neZero
  refine (ParameterConstants.TubeSetting.exists_summedLoopFor Λstar hΛ hL).mono ?_
  rintro P T C eMc O Hc K p _ ⟨hC, hs⟩
  obtain ⟨Cw, hCw, h⟩ := P.exists_forallWLConstructionsBelow_hasSummedTermBounds_of_step T C hC eMc
    O Hc hΛ hL (· = K) (· = p) hs.summedLoopFor
  exact ⟨Cw, hCw, h.mono_left fun _ hw ↦ by simpa using hw⟩

/-- **A construction of [WL] with the densities of the Core has the estimates at the stopping step
and the bounds on two runs** ([WL] §5–§11), through the summed loops: beyond a threshold of the
constants there is a bound `γ_♯¹` such that for every small `γ > 0` every construction with a bound
`γ_♯ ≤ γ_♯¹` and the densities of the Core has `RGConstruction.HasStoppingEstimates` and
`RGConstruction.HasTwoRunTermBounds`. The order of the constants is that of
`exists_eventually_hasStoppingTermEstimates_of_hasDensities`.

The run data are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆`, `s`, `M₀ > 0`, and
the radii at the reference couplings which two runs share
(`ZeroCouplingSetting.WLConstruction.HasFixedRunNumbers`; [WL] `lem:shared-parameters`(i), Core
`def:step-regions`(vi), `eq:a-star`, `lem:collection-depth`, `sec:constants`), in the order of
`ForallFixedNumbersBeyond`. Only the comparison of the two runs uses the radii, and the comparison
of the coefficients `β^c` at adjacent cutoffs
(`ZeroCouplingSetting.WLConstruction.HasComparableCoefficients`; Supplement `eq:affine-two-runs`),
which is assumed too, with any constants fixed before `γ_♯`.

Proved from the value of the identity (`eq:two-integrals`), the bounds of the terms with a summed
loop (`lem:term-bound`), the weight of the large-field terms (`prop:large-field-weight`) with the
coefficient `B_h = 2 C_w + 4`, the matching of the terms of two runs (`lem:matched-decomposition`)
and the bounds of the young pairs (`thm:lf-comparison`, `prop:stopping-shells`). -/
theorem exists_eventually_hasStoppingEstimates_hasTwoRunTermBounds_of_hasDensities
    (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (Λstar : ℝ) (L : ℕ) [NeZero L] (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∀ cβ : CoefficientComparisonConstants T, P.ForallWLConstructionsBelow T C eMc O Hc
        (·.HasTwoRunPremise K p cβ) fun w ↦
        w.rg.HasStoppingEstimates Λstar ∧ w.rg.HasTwoRunTermBounds Λstar := by
  have := hsimple.neZero
  have h := ((((exists_eventually_hasStoppingValue_of_hasDensities G hsimple L).and
    (exists_eventually_hasMatchedTerms_of_hasDensities G hsimple Λstar L)
    ).forallFixedNumbersBeyond.and
    (exists_eventually_hasSummedTermBounds_of_hasDensities G hsimple Λstar L hΛ hL)).and
    (exists_eventually_hasLargeFieldWeight_of_hasDensities G hsimple Λstar L hΛ hOdd hL)).and
    (exists_eventually_hasPairBounds_of_hasDensities G hsimple Λstar L hΛ hOdd hL)
  exact h.mono fun P T C eMc O Hc K p _ ⟨⟨⟨⟨hv, hM⟩, Cw, hCw, hB⟩, hC⟩, hP⟩ cβ ↦
    ((((hv.and hM).mono_left fun _ h ↦ ⟨_, h.1⟩).and hB).and (hC (2 * Cw + 4) (by linarith))
      |>.mono_left fun _ h ↦ h.hasDensities_hasFixedNumbers).and (hP cβ) |>.mono
      fun _ _ ⟨⟨⟨⟨hv, hM⟩, hB⟩, hC⟩, hP⟩ ↦
        ⟨hv.hasStoppingEstimates_of_summed (.ofWeightConstant Cw hCw) hB hC,
          hv.hasTwoRunTermBounds_of_summed (.ofWeightConstant Cw hCw) hB hC hM hP⟩

end WilsonLoop

end CoreLean
