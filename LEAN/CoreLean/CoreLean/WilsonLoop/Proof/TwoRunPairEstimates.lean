module

public import CoreLean.WilsonLoop.Proof.PairPresentation
public import CoreLean.WilsonLoop.Proof.TwoRunTermEstimates

/-!
# The estimates of the young pairs of the two runs of a construction — [WL] §10–§11

The bounds of the young pairs of the two runs of a construction of [WL]
(`ZeroCouplingSetting.WLConstruction.HasPairBounds`) are proved in `sec:cauchy-proof` from
estimates on each pair in common variables: `thm:lf-comparison` with Supplement
`S-prop:two-run-stopping` for the densities, Supplement `S-prop:dressed-loops-two-runs` for the
words, `lem:term-bound` for their size, and the excesses of `eq:three-piece` by `thm:lf-comparison`
and, for `ℓ₀`, `prop:stopping-shells`; the sums over the pairs carry the history factors by
`prop:large-field-weight`.  This file states these estimates for a construction
(`HasPairEstimates`) and proves that with the weight of the large-field terms they give the bounds
of the young pairs.

## Main definitions

* `ZeroCouplingSetting.WLConstruction.HasPairEstimates`: the estimates of the all-small-field pair
  and of the other young pairs of the two runs, each run divided by a constant, at the rate
  `C a_K` of [WL] `eq:cauchy-sequence` relative to the history factors `e^{b P}`.

## Main statements

* `ZeroCouplingSetting.WLConstruction.HasPairEstimates.hasPairBounds`: the estimates of the pairs
  with the weight of the large-field terms (`HasLargeFieldWeight`, `prop:large-field-weight`) at a
  coefficient `B_h ≥ b` give the bounds of the young pairs (`HasPairBounds`).

## Implementation notes

* The constants are those of `HasPairBounds`: the exponents of the comparison, `C`, `c`, `ρ` and
  the index from which the estimates hold depend on the ensemble, `ḡ` and `q`, and each run is
  divided by a constant `c_A`, `c_B > 0` (`Proof/TwoRunTermEstimates.lean`, implementation notes).
* The coefficient `b` of the history factors is `C_w + 1` in [WL] (`sec:cauchy-proof`: "we may use
  `e^{(C_w + 1) P(X)}` on every component, since `1 + P ≤ e^P`"), a constant chosen with the
  constants of the construction.  The bounds of the pairs read `prop:large-field-weight` at the
  coefficient `B_h = b`; the constant `C` of the bounds is that of the estimates times
  `max(3, 1 + 2 δ̄_LF)`.

## References

* [WL] `thm:lf-comparison`, `prop:stopping-shells`, `lem:term-bound`, `prop:large-field-weight`,
  `sec:cauchy-proof`, `eq:cauchy-sequence`.
* Supplement `S-prop:two-run-stopping`, `S-prop:dressed-loops-two-runs`.
-/

@[expose] public section

noncomputable section

open scoped NNReal

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace ZeroCouplingSetting.WLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)

/-- **The estimates of the young pairs of the two runs** ([WL] `thm:lf-comparison`,
`prop:stopping-shells`, Supplement `S-prop:dressed-loops-two-runs`, `lem:term-bound`, as the proof
of `thm:cauchy` in `sec:cauchy-proof` uses them), with the coefficient `b` of the history factors:
for every ensemble `𝒞` with admissible loops at a level `q ≥ q_♯(c_𝒞, ḡ)`, with `m_T + q ≥ 1`,
there are exponents of the comparison (`ComparisonScales`), constants `C`, `c > 0` and a ratio
`0 ≤ ρ < 1` such that for `K` large, with `θ = C a_K` and
`a_K = C (ρ^K + e^{-cH} + H^{2 - a_*} + x^W_K)` (`ComparisonScales.cauchyRate`), the labelled terms
of run A at `K' = K - j_q` and of run B at `K' + 1`, each divided by a constant `c_A, c_B > 0`
(`StoppingTerms.smulMeasure`), have

* a presentation of the all-small-field pair in common variables with the estimates of a pair at
  the rate `θ` (`StoppingTerms.TrivialPairEstimate`);
* for every matching, presentations of the other young pairs at the depth `m = ⌊H/2⌋`
  (`eq:young-old`) with the estimates of a pair at the rate `θ` relative to the history factors
  `e^{b P}` (`StoppingTerms.Matching.YoungPairEstimate`).

In [WL] the factor of the comparison is `C (N_q⁴ + P) (e^{-cH} + H^{2 - a_*} + (1 + H) w)`
(`eq:lf-comparison`), the bound of the words `𝔟(𝒞) e^{C_w P}` (`lem:term-bound`), that of their
difference `C (1 + P) e^{C_w P} (x^W_K + λ_K)` (`S-prop:dressed-loops-two-runs`), and the excesses
of the nontrivial pairs, with the weight `e^{C_w P}`, sum to at most `C (e^{-cH} + w) (Z_A + Z_B)`
(`thm:lf-comparison`), those of `ℓ₀` to at most `b^{(S)}_K` times its mass (`prop:stopping-shells`
with `lem:soft-shells`); with `b = C_w + 1` these are estimates at the rate `C a_K`, the geometric
terms `λ_K + b^{(S)}_K` being at most `C ρ^K`
(`Ensemble.leadingWordRate_add_stoppingShellRate_le`).

As in `HasPairBounds`, Lean groups terms in the first indexing of the Core
(`lem:operation-gluing`) by label. If a later treatment gives a term of run B the label of a
matched term, the estimates apply to the merged term, including the contribution from the
nontrivial extra step.

For the runs of a construction the young set is read by descent: `HasHistoryPairEstimates`
(`Proof/TwoRunHistoryEstimates.lean`).  The set of the pairs which are young by their labels, used
here, contains it (`StoppingTerms.ComponentHistory.youngSet_subset`). -/
def HasPairEstimates (Λstar b : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    (E : Ensemble (2 * L ^ (mT + q)) G), E.Admissible Λstar →
    w.rg.constants.qsharp E.repConst g ≤ q →
    ∃ (S : ComparisonScales) (C c ρ : ℝ) (k₀ : ℕ), 0 < c ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K), k₀ ≤ K →
      ∀ (DA : w.StoppingTermsData hg hle hK.le E)
        (DB : w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E),
        ∃ (cA cB : ℝ≥0) (hA : cA ≠ 0) (hB : cB ≠ 0),
          ((w.stoppingTerms hg hle hmq hK.le E DA).smulMeasure cA hA).TrivialPairEstimate
              ((w.stoppingTermsSucc hg hle hmq hK.le E DB).smulMeasure cB hB)
              (C * S.cauchyRate c ρ K) ∧
            ∀ M : (w.stoppingTerms hg hle hmq hK.le E DA).Matching
                (w.stoppingTermsSucc hg hle hmq hK.le E DB),
              (M.smulMeasure hA hB).YoungPairEstimate b (S.youngDepth K) (C * S.cauchyRate c ρ K)

variable {w}

/-- **The bounds of the young pairs from their estimates** ([WL] `sec:cauchy-proof`): the estimates
of the pairs (`HasPairEstimates`) with the coefficient `b ≥ 0` of the history factors and the weight
of the large-field terms (`HasLargeFieldWeight`, `prop:large-field-weight`) at a coefficient
`B_h ≥ b` give the bounds of the young pairs (`HasPairBounds`), with the constant `C` of the
estimates times `max(3, 1 + 2 δ̄_LF)` (`StoppingTerms.TrivialPairEstimate.trivialPairBound`,
`StoppingTerms.Matching.YoungPairEstimate.youngPairBound`).

For the runs of a construction the bounds are proved from the estimates of the pairs which are young
by descent instead (`HasHistoryPairEstimates.hasPairBounds`,
`Proof/TwoRunHistoryEstimates.lean`). -/
theorem HasPairEstimates.hasPairBounds {Λstar b Bh : ℝ} (h : w.HasPairEstimates Λstar b)
    (hLF : w.HasLargeFieldWeight Bh) (hb : 0 ≤ b) (hbh : b ≤ Bh) : w.HasPairBounds Λstar := by
  intro mT q hmq g hg hle E hE hq
  obtain ⟨δ, -, -, hLF⟩ := hLF mT q hmq
  obtain ⟨S, C, c, ρ, k₀, hc, hρ₀, hρ₁, h⟩ := h mT q hmq g hg hle E hE hq
  refine ⟨S, C * max 3 (1 + 2 * δ g), c, ρ, k₀, hc, hρ₀, hρ₁, fun K hK hk DA DB ↦ ?_⟩
  obtain ⟨cA, cB, hA, hB, h₀, hy⟩ := h K hK hk DA DB
  have hθ := h₀.nonneg
  have hC : C * max 3 (1 + 2 * δ g) * S.cauchyRate c ρ K =
      max 3 (1 + 2 * δ g) * (C * S.cauchyRate c ρ K) := by ring
  -- the weight of the large-field terms of the two runs, each divided by its constant
  have hLA := (StoppingTerms.largeFieldWeight_smulMeasure_iff _ cA hA).2
    (hLF g hg hle E hq K hK DA)
  have hLB := (StoppingTerms.largeFieldWeight_smulMeasure_iff _ cB hB).2
    ((StoppingTerms.largeFieldWeight_castStep_iff (Nat.sub_add_comm (m := 1) hK.le)).2
      (hLF g hg hle E hq (K + 1) (hK.trans K.lt_succ_self) DB))
  refine ⟨cA, cB, hA, hB, h₀.trivialPairBound.mono ?_, fun M ↦
    ((hy M).youngPairBound (cubeSystem_isShift_stoppingTermsSucc hmq hK.le E DA DB) hLA hLB hb hbh
      hθ).mono ?_⟩
  · rw [hC]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hθ
  · rw [hC, max_self, mul_comm (C * S.cauchyRate c ρ K)]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hθ

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
