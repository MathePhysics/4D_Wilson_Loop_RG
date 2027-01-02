module

public import CoreLean.WilsonLoop.Proof.HistoryPairRates
public import CoreLean.WilsonLoop.Proof.TrivialPairRates
import CoreLean.WilsonLoop.Proof.StoppedDensityRate

/-!
# One Cauchy rate for the young pairs of a matching

## Main definition and result

* `StoppingTerms.Matching.HasStoppedComparison` collects the density, word and
  integrated excess estimates on two fixed runs after rescaling.
* `StoppingTerms.Matching.HasStoppedComparison.estimates` combines them at the rate of
  [WL] `eq:cauchy-sequence`, using a joint geometric bound on the leading word error
  and the stopping shell.
* `StoppingTerms.Matching.HasStoppedComparison.mono` enlarges the constants.

## Implementation notes

The pointwise hypotheses apply to every young pair in [WL] `eq:young-old`.
The same excess bound `σ` enters the separate estimate at the trivial term and
the sum over `ComponentHistory.youngSet`, which omits that term. The latter sum
is assumed directly, without assigning charges to individual histories.

In [WL] the volume parameter `V` can be taken to be `N_q⁴` or a fixed upper
bound, `b` bounds the words before the history factor, and `lam` and `r` are the
leading word and shell rates. Each run uses its own constant loop exponent.

The trivial pair estimate with coefficient `U` already includes the factor
`1 + V + U`. Using `V + U` as the volume bound for the other pairs gives the
same factor there. The increase of the history coefficient by one pays for
`1 + P` in the word and density bounds.

## References

* [WL] `thm:lf-comparison`, `prop:stopping-shells`, `sec:cauchy-proof`.
* Supplement `prop:two-run-stopping`, `prop:dressed-loops-two-runs`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

namespace StoppingTerms.Matching

variable {W W' : ℂ} {L n : ℕ} {A : StoppingTerms W L n} {B : StoppingTerms W' L (n + 1)}

/-- The comparison at a fixed cutoff on the given matching, with the following
inputs assumed here.

* Presentations in common variables for all young terms, including the trivial term
  (expected from Supplement `def:matched-terms`, `lem:matched-terms` and [WL]
  `eq:young-old`, `sec:cauchy-proof`).
* The density comparison on the common support (expected from Supplement
  `prop:two-run-stopping`, `eq:stopped-density` and [WL] `thm:lf-comparison`).
* The individual word bounds on the respective supports (expected from [WL]
  `lem:term-bound`) and their difference bound on the common support, with the
  constant of run B restored (expected from Supplement `prop:dressed-loops-two-runs`,
  `eq:loop-numbers` and [WL] `sec:cauchy-proof`).
* An integrable excess on each young pair, bounded in integral by `σ i` as in
  [WL] `eq:three-piece`. The trivial term has its own shell bound (expected from
  [WL] `prop:stopping-shells`). For the other young terms we assume summability
  and the bound on the weighted sum expected from [WL] `thm:lf-comparison`.

The history volume is that of `H` in run A ([WL] `eq:history-quantities`). The
presentation may be chosen separately for each young pair.

At one cutoff the constants can be taken large enough for many pairs of runs. The content
is that they can be fixed before the cutoff and the matching, as in
`ZeroCouplingSetting.WLConstruction.HasStoppedComparisons`. -/
def HasStoppedComparison (M : A.Matching B) (H : A.ComponentHistory)
    (S : ComparisonScales) (K : ℕ) (c C V b Cw lam r : ℝ) : Prop :=
  ∃ σ : A.expansion.Index → ℝ,
    (∀ i, H.IsYoung (n - S.youngDepth K) i →
      ∃ p : A.PairPresentation B i (M i),
        p.Estimate (C * (V + H.totalVolume i) * S.stoppedDensityRate c K)
          (b * H.historyWeight Cw i)
          (C * (1 + H.totalVolume i) * H.historyWeight Cw i * (S.loopNumber K + lam))
          (σ i)) ∧
    σ A.trivialTerm ≤ r * (A.totalMass + B.totalMass) ∧
    Summable ((H.youngSet (S.youngDepth K)).indicator fun i ↦ H.historyWeight Cw i * σ i) ∧
    ∑' i, (H.youngSet (S.youngDepth K)).indicator
      (fun j ↦ H.historyWeight Cw j * σ j) i ≤
        C * (Real.exp (-(c * S.intervalLength K)) + S.comparisonRate K) *
          (A.totalMass + B.totalMass)

/-- The comparison of [WL] `sec:cauchy-proof` at a fixed cutoff holds with a smaller decay
rate `c'` and with larger constants and errors, so estimates with different constants can
be combined. The coefficient `Cw` of the history volumes is kept. -/
theorem HasStoppedComparison.mono
    {M : A.Matching B} {H : A.ComponentHistory} {S : ComparisonScales} {K : ℕ}
    {c c' C C' V V' b b' Cw lam lam' r r' : ℝ}
    (h : M.HasStoppedComparison H S K c C V b Cw lam r)
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hlam : 0 ≤ lam) (hc : c' ≤ c) (hCC : C ≤ C') (hVV : V ≤ V')
    (hb : b ≤ b') (hll : lam ≤ lam') (hr : r ≤ r') :
    M.HasStoppedComparison H S K c' C' V' b' Cw lam' r' := by
  obtain ⟨σ, hp, hσ, hs, ht⟩ := h
  have hC' := hC.trans hCC
  have hV' := hV.trans hVV
  have hZ := add_nonneg A.totalMass_nonneg B.totalMass_nonneg
  have hx := S.loopNumber_nonneg K
  have hw := S.comparisonRate_nonneg K
  have hexp : Real.exp (-(c * S.intervalLength K)) ≤ Real.exp (-(c' * S.intervalLength K)) := by
    gcongr
  have hrate : S.stoppedDensityRate c K ≤ S.stoppedDensityRate c' K := by
    unfold ComparisonScales.stoppedDensityRate
    gcongr
  have hrate₀ := S.stoppedDensityRate_nonneg c K
  refine ⟨σ, fun i hi ↦ ?_, hσ.trans (mul_le_mul_of_nonneg_right hr hZ), hs, ht.trans ?_⟩
  · obtain ⟨p, he⟩ := hp i hi
    have hP := H.totalVolume_nonneg i
    have hW := (H.historyWeight_pos Cw i).le
    exact ⟨p, he.mono (by gcongr) (by gcongr) (by gcongr) le_rfl⟩
  · gcongr

/-- The trivial pair and all other young pairs have the same rate in [WL]
`sec:cauchy-proof`, with history coefficient `Cw + 1` for the nontrivial ones.
The physical estimates are assumed in `h`. The joint geometric bound `hgeo` for
[WL] `eq:leading-word-difference` and `eq:stopping-shells` is assumed here, as
in `Ensemble.leadingWordRate_add_stoppingShellRate_le`. -/
theorem HasStoppedComparison.estimates
    {M : A.Matching B} {H : A.ComponentHistory} {S : ComparisonScales} {K : ℕ}
    {c C V b Cw lam r ρ G U : ℝ}
    (h : M.HasStoppedComparison H S K c C V b Cw lam r)
    (hC : 0 ≤ C) (hV : 0 ≤ V) (hb : 0 ≤ b) (hw : 0 ≤ Cw)
    (hlam : 0 ≤ lam) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hG : 0 ≤ G)
    (hgeo : lam + r ≤ G * ρ ^ K) (hU : (1 + C) * (1 + G) ≤ U) :
    A.TrivialPairEstimate B ((1 + b) * U * (1 + V + U) * S.cauchyRate c ρ K) ∧
      M.YoungPairEstimateWith H (Cw + 1) (S.youngDepth K)
        ((1 + b) * U * (1 + V + U) * S.cauchyRate c ρ K) := by
  obtain ⟨σ, hp, hσ, hs, ht⟩ := h
  have hCG : C * (1 + G) ≤ U :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (add_nonneg zero_le_one hG)).trans hU
  have hCU : C ≤ U :=
    (le_mul_of_one_le_right hC (le_add_of_nonneg_right hG)).trans hCG
  have hGU : G ≤ U :=
    (le_add_of_nonneg_left zero_le_one).trans <|
      (le_mul_of_one_le_left (add_nonneg zero_le_one hG) (le_add_of_nonneg_right hC)).trans hU
  have hu := hC.trans hCU
  have hpow := pow_nonneg hρ K
  have hD := S.stoppedDensityRate_nonneg c K
  have hx := S.loopNumber_nonneg K
  constructor
  · -- The trivial term is young at every depth and has zero history volume.
    have hp₀ := hp A.trivialTerm (fun X ↦ isEmptyElim X)
    rw [M.map_trivialTerm] at hp₀
    obtain ⟨p, he⟩ := hp₀
    simp only [ComponentHistory.totalVolume, ComponentHistory.historyWeight,
      Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty, add_zero, mul_one] at he
    refine trivialPairEstimate_of_rates S K hρ hu hV hr hlam
      (hgeo.trans (mul_le_mul_of_nonneg_right hGU hpow)) p he ?_ le_rfl ?_ hσ
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCU hV) hD
    · exact mul_le_mul_of_nonneg_right hCU (add_nonneg hx hlam)
  · -- On the other pairs only the leading word error needs a geometric bound.
    have hword : S.loopNumber K + lam ≤ (1 + G) * (S.loopNumber K + ρ ^ K) := by
      have hl : lam ≤ G * ρ ^ K := (le_add_of_nonneg_right hr).trans hgeo
      linarith only [hl, mul_nonneg hG hx, hpow]
    rw [add_assoc (1 : ℝ) V U]
    refine M.youngPairEstimateWith_of_rates H S K hρ hu (add_nonneg hV hu) hb hw
      (fun i ↦ C * (V + H.totalVolume i) * S.stoppedDensityRate c K)
      (fun i ↦ b * H.historyWeight Cw i)
      (fun i ↦ C * (1 + H.totalVolume i) * H.historyWeight Cw i * (S.loopNumber K + lam))
      σ (fun i hi ↦ hp i (H.mem_youngSet.mp hi).1) ?_ (fun _ _ ↦ le_rfl) ?_ hs ?_
    · intro i _
      have hP := H.totalVolume_nonneg i
      have hVU : V ≤ V + U := le_add_of_nonneg_right hu
      gcongr
    · intro i _
      have hP := H.totalVolume_nonneg i
      have hW := H.historyWeight_pos Cw i
      calc
        _ ≤ C * (1 + H.totalVolume i) * H.historyWeight Cw i *
              ((1 + G) * (S.loopNumber K + ρ ^ K)) :=
          mul_le_mul_of_nonneg_left hword (by positivity)
        _ = C * (1 + G) * (1 + H.totalVolume i) * H.historyWeight Cw i *
              (S.loopNumber K + ρ ^ K) := by ac_rfl
        _ ≤ _ := by gcongr
    · refine ht.trans ?_
      have hwK := S.comparisonRate_nonneg K
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCU (by positivity))
        (add_nonneg A.totalMass_nonneg B.totalMass_nonneg)

end StoppingTerms.Matching

end CoreLean.WilsonLoop
