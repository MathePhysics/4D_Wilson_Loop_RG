module

public import CoreLean.WilsonLoop.Proof.StoppedComparison
public import CoreLean.WilsonLoop.Proof.HistoryMatchingUnique
public import CoreLean.WilsonLoop.Proof.TwoRunGeometricRates
import CoreLean.WilsonLoop.Proof.HistoryTrivialPair

/-!
# The stopped comparisons of two runs of a construction

## Main definition and result

* `ZeroCouplingSetting.WLConstruction.HasStoppedComparisons` asks for the density, word
  and integrated excess estimates at the stopping step on every history-preserving
  matching, with constants independent of the cutoff.
* `HasStoppedComparisons.hasHistoryPairEstimates` derives the estimates of the trivial and
  young pairs at one rate as in [WL] `eq:cauchy-sequence`, assuming a matching of labels
  and its lift to histories.

## Implementation notes

The leading word error and the stopping shell keep their own geometric rates in the
cutoff. Only the proof of the pair estimates bounds both by powers of
`L ^ (-min κ δ)`. Every constant precedes the cutoff and the matching. At a single
cutoff `StoppingTerms.Matching.HasStoppedComparison` says little, since its constants
could then be taken large.

Both runs are grouped by label and history, including the trivial term. The estimate of
the trivial pair is transported to the labelled terms by
`trivialPairEstimate_historyTerms_iff`.

## References

* [WL] `def:stopping-index`, `lem:matched-decomposition`, `eq:young-old`,
  `thm:lf-comparison`, `prop:stopping-shells`, `eq:leading-word-difference`,
  `eq:cauchy-sequence`, `sec:cauchy-proof`.
* Supplement `def:matched-terms`, `lem:matched-terms`, `eq:comparison-scales`,
  `prop:two-run-stopping`, `prop:dressed-loops-two-runs`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped NNReal

namespace CoreLean.WilsonLoop

namespace ZeroCouplingSetting.WLConstruction

variable {N L : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants}

/-- The comparison at the stopping step for all large cutoffs, on every matching of the
terms with histories that preserves births and volumes by descent. Each run is first
divided by a constant, which may depend on the cutoff and the matching.

The scales `S` and all other constants may depend on the ensemble, the coupling `g` and
the level `q`, but are fixed before the cutoff `K`. The coefficient `Cw` of the history
volumes is given (`C_w` in [WL] `eq:attached-weight`). At `K' = K - j_q`
(`def:stopping-index`) the two geometric errors are

* `λ_K` of [WL] `eq:leading-word-difference`, with constant `a`, threshold `ε`, exponent
  `κ` and refinement `r` of the lattice of the ensemble;
* `b^(S)_K` of `eq:stopping-shells`, with soft width `s`, exponent `U` for `C_K`, side
  `Nq` and test error `D L^(-δ K')`.

The volume parameter `V` can be `Nq ^ 4`, and `b` bounds the words before the history
factor. The estimates themselves are those of
`StoppingTerms.Matching.HasStoppedComparison` (expected from `thm:lf-comparison`,
`lem:term-bound`, `prop:stopping-shells`, Supplement `prop:two-run-stopping` and
`prop:dressed-loops-two-runs`). -/
def HasStoppedComparisons (w : P.WLConstruction T) (Λ Cw : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    (E : Ensemble (2 * L ^ (mT + q)) G), E.Admissible Λ →
    w.rg.constants.qsharp E.repConst g ≤ q →
    ∃ (S : ComparisonScales) (c C V b a ε κ s U D δ : ℝ) (r Nq : ℕ),
      0 < c ∧ 0 ≤ C ∧ 0 ≤ V ∧ 0 ≤ b ∧ 0 ≤ a ∧ 0 ≤ ε ∧ 0 < κ ∧ 0 < s ∧
      0 ≤ D ∧ 0 < δ ∧
      ∀ᶠ K : ℕ in atTop, ∀ (hK : w.rg.stoppingIndex g q < K)
        (DA : w.StoppingTermsData hg hle hK.le E)
        (DB : w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E)
        (M : (w.historyTerms hg hle hmq hK.le E DA).Matching
          (w.historyTermsSucc hg hle hmq hK.le E DB)),
        M.PreservesHistory (w.descentHistory hg hle hmq hK.le E DA)
          (w.descentHistorySucc hg hle hmq hK.le E DB) →
        ∃ (u v : ℝ≥0) (hu : u ≠ 0) (hv : v ≠ 0),
          (M.smulMeasure hu hv).HasStoppedComparison
            ((w.descentHistory hg hle hmq hK.le E DA).smulMeasure u hu) S K c C V b Cw
            (E.leadingWordRate a ε κ r L (K - w.rg.stoppingIndex g q))
            (stoppingShellRate s U Nq
              (D * (L : ℝ) ^ (-(δ * ((K - w.rg.stoppingIndex g q : ℕ) : ℝ)))))

/-- The estimates of the trivial pair and of the pairs young by descent in [WL]
`sec:cauchy-proof`, at the rate of `eq:cauchy-sequence` and with history coefficient
`Cw + 1`. The physical estimates `h` are assumed here (expected from
`thm:lf-comparison`, `prop:stopping-shells` and Supplement `prop:dressed-loops-two-runs`),
as are the matching of labels `ht` and its lift to histories `hh` (expected from
`lem:matched-decomposition` and Supplement `lem:matched-terms`). -/
theorem HasStoppedComparisons.hasHistoryPairEstimates
    {w : P.WLConstruction T} {Λ Cw : ℝ} (h : w.HasStoppedComparisons Λ Cw)
    (hL : 1 < (L : ℝ)) (hw : 0 ≤ Cw) (ht : w.HasMatchedTerms Λ)
    (hh : w.HasHistoryMatching Λ) :
    w.HasHistoryPairEstimates Λ (Cw + 1) := by
  apply hasHistoryPairEstimates_of_exists_matching
  intro mT q hmq g hg hle E hE hq
  obtain ⟨S, c, C, V, b, a, ε, κ, s, U, D, δ, r, Nq,
    hc, hC, hV, hb, ha, hε, hκ, hs, hD, hδ, hcomp⟩ := h mT q hmq g hg hle E hE hq
  have hL₀ : (0 : ℝ) ≤ L := zero_le_one.trans hL.le
  -- The coefficient of the joint geometric rate, independent of the cutoff.
  set j := w.rg.stoppingIndex g q
  set Γ := E.leadingWordCoeff a ε r * (L : ℝ) ^ (κ * j) +
    stoppingShellRate s U Nq D * (L : ℝ) ^ (δ * j)
  have hΓ : 0 ≤ Γ := add_nonneg
    (mul_nonneg (E.leadingWordCoeff_nonneg ha hε r) (Real.rpow_nonneg hL₀ _))
    (mul_nonneg (stoppingShellRate_nonneg hs.le Nq hD) (Real.rpow_nonneg hL₀ _))
  refine ⟨S, (1 + b) * ((1 + C) * (1 + Γ)) * (1 + V + (1 + C) * (1 + Γ)), c,
    (L : ℝ) ^ (-min κ δ), hc, Real.rpow_nonneg hL₀ _,
    Real.rpow_lt_one_of_one_lt_of_neg hL (neg_lt_zero.2 (lt_min hκ hδ)), ?_⟩
  filter_upwards [hcomp, ht.existsUnique_historyMatching hh hmq hg hle E hE hq] with K hcomp hmatch
  intro hK DA DB
  obtain ⟨M, hM⟩ := (hmatch hK DA DB).exists
  obtain ⟨u, v, hu, hv, hcomp⟩ := hcomp hK DA DB M hM
  have hlam : 0 ≤ E.leadingWordRate a ε κ r L (K - j) := by
    rw [E.leadingWordRate_eq]
    exact mul_nonneg (E.leadingWordCoeff_nonneg ha hε r) (Real.rpow_nonneg hL₀ _)
  have hshell := stoppingShellRate_nonneg (C := U) hs.le Nq
    (mul_nonneg hD (Real.rpow_nonneg hL₀ (-(δ * ((K - j : ℕ) : ℝ)))))
  obtain ⟨htriv, hyoung⟩ := hcomp.estimates hC hV hb hw hlam hshell (Real.rpow_nonneg hL₀ _) hΓ
    (E.leadingWordRate_add_stoppingShellRate_le ha hε hκ.le hL.le hs.le Nq hD hδ.le r j K) le_rfl
  -- Only the estimate of the trivial pair concerns the labelled terms.
  exact ⟨u, v, hu, hv, M, hM,
    (trivialPairEstimate_historyTerms_iff hg hle hmq hK.le E DA DB hu hv _).mp htriv, hyoung⟩

end ZeroCouplingSetting.WLConstruction

end CoreLean.WilsonLoop
