module

public import CoreLean.WilsonLoop.Proof.HistoryKeyedTerms
public import CoreLean.WilsonLoop.Proof.HistoryNumeratorScale
public import CoreLean.WilsonLoop.Proof.TwoRunTermEstimates

/-!
# The estimates of the young pairs with the histories read by descent — [WL] §10–§11

[WL] decides whether a matched pair is young by the births of its components, which continue
through the relics of the second class (the birth scale before `eq:young-old`).  The label of a term
forgets the relics, so more pairs are young by their labels than by their histories
(`StoppingTerms.ComponentHistory.youngSet_subset`), and [WL] gives no estimate of the additional
pairs.  This file groups the terms of the runs of a construction by label and history
(`ParameterConstants.TubeSetting.historyStoppingTerms`), states the estimates of
`sec:cauchy-proof` for these terms, and proves from them the bounds of the young pairs of the
labelled terms (`ZeroCouplingSetting.WLConstruction.HasPairBounds`).

## Main definitions

In the namespace `ZeroCouplingSetting.WLConstruction`, for the runs A and B of a target:

* `historyTerms`, `historyTermsSucc`: the terms grouped by label and history;
* `descentHistory`, `descentHistorySucc`: the histories of their components, read by descent;
* `historyCoarsening`, `historyCoarseningSucc`: the labelled terms are the sums of these terms;
* `HasHistoryPairEstimates`: the estimates of the all-small-field pair and of the pairs which are
  young by descent;
* `HasHistoryMatching`: the matching of the terms with histories over that of the labels
  (`lem:matched-decomposition`);
* `HasHistoryLargeFieldWeight`, `HasHistoryTermBounds`: `prop:large-field-weight` and the bound
  `eq:term-bound` of `lem:term-bound` with the history volumes by descent.
* `HasHistoryNumeratorBounds` bounds the integrated numerators with the same volumes.

## Main statements

* `HasHistoryPairEstimates.hasPairBounds_of_hasHistoryNumeratorBounds` uses integrated bounds
  to handle old keys inside young pairs of labels.
* `HasHistoryTermBounds.hasHistoryNumeratorBounds` integrates the pointwise bound, so
  `HasHistoryPairEstimates.hasPairBounds` follows with the same constants.
* `HasStoppingTermBounds.hasHistoryTermBounds`: the bound of the dressed loops with the volumes read
  from the labels implies that with the volumes by descent.

## Implementation notes

* The fields of a grouped term are the disjoint union of the fields of the terms of the density in
  the group (`ExpansionTerm.sigma`), and the dressed loop of the label and that of the history both
  have the value of the loop of the single term there (`regroupInsertion`).  A volume read from a
  label is at most the volume by descent (`ComponentHistory.historyVolume_le_volume`).  So the bound
  of the labelled terms gives that of the terms with histories
  (`HasStoppingTermBounds.hasHistoryTermBounds`).  The latter is the statement of `lem:term-bound`,
  whose history volume continues through the relics; the former asks more than [WL], since the label
  volume is smaller than the volume by descent.
* The history coefficient is `B_h ≥ max(2, C_w + 1)`.  `lem:old-component` is used at `C_P = 2`,
  which needs `C_P ≤ B_h` and `C_P + C_w ≤ B_h + 1`; at `C_P = 1` its second factor
  `e^{-(C_P - 1)(m + 1)}` does not decay.

## References

* [WL] `eq:history-quantities`, `prop:large-field-weight`, `lem:term-bound`, `eq:young-old`,
  `lem:old-component`, `cor:unmatched-old`, `thm:lf-comparison`, `prop:stopping-shells`,
  `sec:cauchy-proof`.
* Supplement `S-def:matched-terms`(iii), `S-prop:dressed-loops-two-runs`.
-/

@[expose] public section

noncomputable section

open Filter Topology

open scoped NNReal

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace ZeroCouplingSetting.WLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)
  {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)

/-! ### The terms of the two runs grouped by label and history -/

/-- **The terms of the run of the target `(K, ḡ)` at its stopping step `K - j_q`, grouped by label
and history** ([WL] `thm:stopping-identity`, `eq:history-quantities`): `stoppingTerms` with the
terms of one label separated by the births and the history volumes of their components. -/
def historyTerms {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) (D : w.StoppingTermsData hg hle hK E) :
    StoppingTerms (w.stoppingValue hg hle hK E) L (K - w.rg.stoppingIndex gbar q) :=
  (w.stoppingTubeSetting hg hle mT q K hK).historyStoppingTerms
    (w.runFamily.runData (w.stoppingTubeSetting hg hle mT q K hK)) (w.flowCoeff hg hle K)
    (w.rg.invSq K gbar) (w.stoppingObservable hg hle hK E) (measurable_stoppingObservable hK E)
    _ le_rfl _
    (ParameterConstants.TubeSetting.totalMass_historyDensity_ne_top _ _ _ _
      (w.runFamily.isRunData _) (isOperationNumbers_levelTubeSetting _ hmq)
      (isHistory_levelTubeSetting _) le_rfl (isStepNumbers_levelTubeSetting _))
    ⟨1, ParameterConstants.TubeSetting.norm_carriedLoop_le _ _ _ _ _ _ (w.runFamily.isRunData _)
      (isOperationNumbers_levelTubeSetting _ hmq) (isHistory_levelTubeSetting _) le_rfl
      (isStepNumbers_levelTubeSetting _) (E.norm_castObservable_le_one _ _)⟩ D

/-- **The terms of run B grouped by label and history** ([WL] `sec:two-runs`): those of the target
`(K + 1, ḡ)`, at the step `K' + 1` for the stopping step `K' = K - j_q` of run A
(`stoppingTermsSucc`). -/
def historyTermsSucc {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) (D : w.StoppingTermsData hg hle (hK.trans K.le_succ) E) :
    StoppingTerms (w.stoppingValue hg hle (hK.trans K.le_succ) E) L
      (K - w.rg.stoppingIndex gbar q + 1) :=
  (w.historyTerms hg hle hmq (hK.trans K.le_succ) E D).castStep (Nat.sub_add_comm (m := 1) hK)

/-- **The histories by descent of the components of the terms** ([WL] `eq:history-quantities` and
the birth scale before `eq:young-old`), continued through the relics of the second class. -/
def descentHistory {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) (D : w.StoppingTermsData hg hle hK E) :
    (w.historyTerms hg hle hmq hK E D).ComponentHistory :=
  ParameterConstants.TubeSetting.descentHistory _ _ _ _ _ _ _ _ _ _ _ _

/-- The histories by descent of the components of the terms of run B
([WL] `eq:history-quantities`). -/
def descentHistorySucc {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) (D : w.StoppingTermsData hg hle (hK.trans K.le_succ) E) :
    (w.historyTermsSucc hg hle hmq hK E D).ComponentHistory :=
  (w.descentHistory hg hle hmq (hK.trans K.le_succ) E D).castStep _

/-- The labelled terms of a run are the sums of its terms with histories over the histories of each
label ([WL] `sec:cauchy-proof`). -/
def historyCoarsening {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) (D : w.StoppingTermsData hg hle hK E) :
    (w.historyTerms hg hle hmq hK E D).Coarsening (w.stoppingTerms hg hle hmq hK E D) :=
  ParameterConstants.TubeSetting.historyCoarsening _ _ _ _ _ _ _ _ _ _ _ _

/-- The labelled terms of run B are the sums of its terms with histories
([WL] `sec:cauchy-proof`). -/
def historyCoarseningSucc {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) (D : w.StoppingTermsData hg hle (hK.trans K.le_succ) E) :
    (w.historyTermsSucc hg hle hmq hK E D).Coarsening (w.stoppingTermsSucc hg hle hmq hK E D) :=
  (w.historyCoarsening hg hle hmq (hK.trans K.le_succ) E D).castStep _

variable {w hg hle} in
/-- **[WL] `lem:shared-parameters`(i) for the grids** of the terms with histories: the cube system
of run B is the shift of that of run A (`cubeSystem_isShift_stoppingTermsSucc`). -/
theorem cubeSystem_isShift_historyTermsSucc {mT q K : ℕ} (hmq : 1 ≤ mT + q)
    (hK : w.rg.stoppingIndex gbar q ≤ K) (E : Ensemble (2 * L ^ (mT + q)) G)
    (DA : w.StoppingTermsData hg hle hK E)
    (DB : w.StoppingTermsData hg hle (hK.trans K.le_succ) E) :
    (w.historyTerms hg hle hmq hK E DA).cubeSystem.IsShift
      (w.historyTermsSucc hg hle hmq hK E DB).cubeSystem := by
  rw [historyTermsSucc, StoppingTerms.cubeSystem_castStep]
  exact (stoppingTubeSetting_isShift hK).cubeSystem

/-! ### The estimates on the terms with histories -/

/-- **The estimates of the young pairs of the two runs, with the histories read by descent** ([WL]
`thm:lf-comparison`, `prop:stopping-shells`, Supplement `S-prop:dressed-loops-two-runs`,
`lem:term-bound`, as `sec:cauchy-proof` uses them), with the coefficient `b` of the history factors:
for every ensemble `𝒞` with admissible loops at a level `q ≥ q_♯(c_𝒞, ḡ)`, with `m_T + q ≥ 1`,
there are exponents of the comparison, constants `C`, `c > 0` and a ratio `0 ≤ ρ < 1` such that for
`K` large, with `θ = C a_K` (`ComparisonScales.cauchyRate`, `eq:cauchy-sequence`) and each run
divided by a constant `c_A, c_B > 0`, there are

* a presentation of the all-small-field pair of the labelled terms in common variables with the
  estimates of a pair at the rate `θ` (`StoppingTerms.TrivialPairEstimate`);
* for every matching of the terms with histories which keeps the histories, presentations of the
  pairs whose components are all born at the shared scales `≥ K' - m`, `m = ⌊H/2⌋`
  (`eq:young-old`), with the estimates of a pair at the rate `θ` relative to the history factors
  `e^{b P}`, with the history volumes by descent (`StoppingTerms.Matching.YoungPairEstimateWith`).

`HasPairEstimates` asks the second for the larger set of the pairs which are young by their labels;
[WL] does not assert it there.  The constants are those of `HasPairBounds`. -/
def HasHistoryPairEstimates (Λstar b : ℝ) : Prop :=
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
            ∀ M : (w.historyTerms hg hle hmq hK.le E DA).Matching
                (w.historyTermsSucc hg hle hmq hK.le E DB),
              M.PreservesHistory (w.descentHistory hg hle hmq hK.le E DA)
                (w.descentHistorySucc hg hle hmq hK.le E DB) →
              (M.smulMeasure hA hB).YoungPairEstimateWith
                ((w.descentHistory hg hle hmq hK.le E DA).smulMeasure cA hA) b
                (S.youngDepth K) (C * S.cauchyRate c ρ K)

/-- **[WL] `prop:large-field-weight` at the stopping step with the history volumes by descent**
(`eq:history-quantities`: "continuing through every retained component of the second class"), with
the coefficient `B_h`: as `HasLargeFieldWeight`, for the terms grouped by label and history.

The numbers `1 ≤ ω(X) ≤ e^{B_h P(X)}` are functions of the component of a term with its history
(`StoppingTerms.LargeFieldWeightWith`), as in [WL], where they "depend on `X` and its history
only"; they are not functions of the fields. -/
def HasHistoryLargeFieldWeight (Bh : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∃ δ : ℝ → ℝ, (∀ g, 0 ≤ δ g) ∧ Tendsto δ (𝓝[>] 0) (𝓝 0) ∧
    ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G),
      w.rg.constants.qsharp E.repConst g ≤ q →
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K) (D : w.StoppingTermsData hg hle hK.le E),
        (w.historyTerms hg hle hmq hK.le E D).LargeFieldWeightWith
          (w.descentHistory hg hle hmq hK.le E D).volume Bh (δ g)

/-- **The matching of the terms with histories** ([WL] `lem:matched-decomposition`, Supplement
`S-def:matched-terms`(iii), `S-lem:matched-terms`): for every ensemble `𝒞` with admissible loops at
a level `q ≥ q_♯(c_𝒞, ḡ)` and `K` large, every matching `M` of the labelled terms of the two runs
lifts to a matching `M'` of the terms with histories which

* keeps the births, as shared scales, and the history volumes of the components;
* lies over `M`: the label of `M' κ` is the image of the label of `κ`;
* reaches every term of run B whose components are all born at the shared scales `≥ K' - m`, at
  every depth `m` with `m + 1 ≤ K'`: such a term has no large field in its history at the extra
  step, the shared scale `0`. -/
def HasHistoryMatching (Λstar : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    (E : Ensemble (2 * L ^ (mT + q)) G), E.Admissible Λstar →
    w.rg.constants.qsharp E.repConst g ≤ q → ∃ k₀ : ℕ,
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K), k₀ ≤ K →
      ∀ (DA : w.StoppingTermsData hg hle hK.le E)
        (DB : w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E)
        (M : (w.stoppingTerms hg hle hmq hK.le E DA).Matching
          (w.stoppingTermsSucc hg hle hmq hK.le E DB)),
        ∃ M' : (w.historyTerms hg hle hmq hK.le E DA).Matching
            (w.historyTermsSucc hg hle hmq hK.le E DB),
          M'.PreservesHistory (w.descentHistory hg hle hmq hK.le E DA)
            (w.descentHistorySucc hg hle hmq hK.le E DB) ∧
          (∀ κ, (w.historyCoarseningSucc hg hle hmq hK.le E DB).toFun (M' κ) =
            M ((w.historyCoarsening hg hle hmq hK.le E DA).toFun κ)) ∧
          ∀ m : ℕ, m + 1 ≤ K - w.rg.stoppingIndex g q →
            ∀ κ' ∈ (w.descentHistorySucc hg hle hmq hK.le E DB).youngSet m, κ' ∈ Set.range M'

/-- **The bound `eq:term-bound` of [WL] `lem:term-bound` on the terms with histories**, with the
constant `C_w` of `eq:attached-weight`: at every torus size and level with `m_T + q ≥ 1` there is a
number `B(ḡ, 𝒞)`, independent of `K` (`B_E(𝒞) + I_*(𝒞)` in [WL]), such that for every ensemble `𝒞`
with admissible loops at a level `q ≥ q_♯(c_𝒞, ḡ)` and every `K > j_q` the dressed loops are at most
`e^B ∏_X e^{C_w P(X)}` on the support of every term, with the history volumes `P(X)` by descent
(`StoppingTerms.DressedLoopBoundWith`).

`HasStoppingTermBounds` implies it (`HasStoppingTermBounds.hasHistoryTermBounds`), and asks more
than [WL]: it bounds the same loops with the volumes read from the labels, which are smaller than
the volumes by descent. -/
def HasHistoryTermBounds (Λstar Cw : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∃ B : (g : ℝ) → Ensemble (2 * L ^ (mT + q)) G → ℝ,
    ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G),
      E.Admissible Λstar → w.rg.constants.qsharp E.repConst g ≤ q →
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K) (D : w.StoppingTermsData hg hle hK.le E),
        (w.historyTerms hg hle hmq hK.le E D).DressedLoopBoundWith
          (w.descentHistory hg hle hmq hK.le E D).volume (B g E) Cw

/-- The integrated form of [WL] `eq:term-bound` for the terms grouped by label and history.
For fixed torus parameters, a single exponent `B g E` works for every cutoff above the stopping
index and every choice of stopping data. Each numerator is bounded in norm by its mass times
`e^B ∏_X e^{C_w P(X)}`, with `P(X)` read by descent through the relics of the second class
(`eq:history-quantities`). The pointwise bound implies this one by
`HasHistoryTermBounds.hasHistoryNumeratorBounds`. -/
def HasHistoryNumeratorBounds (Λstar Cw : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∃ B : (g : ℝ) → Ensemble (2 * L ^ (mT + q)) G → ℝ,
    ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G),
      E.Admissible Λstar → w.rg.constants.qsharp E.repConst g ≤ q →
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K) (D : w.StoppingTermsData hg hle hK.le E),
        (w.historyTerms hg hle hmq hK.le E D).NumeratorBoundWith
          (w.descentHistory hg hle hmq hK.le E D).volume (B g E) Cw

variable {w}

/-- Integrating the pointwise bound of [WL] `eq:term-bound` preserves the exponent `B g E`
uniformly in the cutoff and the stopping data. -/
theorem HasHistoryTermBounds.hasHistoryNumeratorBounds {Λstar Cw : ℝ}
    (ht : w.HasHistoryTermBounds Λstar Cw) : w.HasHistoryNumeratorBounds Λstar Cw := by
  intro mT q hmq
  obtain ⟨B, hB⟩ := ht mT q hmq
  exact ⟨B, fun g hg hle E hE hq K hK D ↦ (hB g hg hle E hE hq K hK D).numeratorBoundWith⟩

/-- The dressed loops of the terms with histories have the bound of those of the labelled terms,
with the volumes by descent in place of the smaller volumes read from the labels ([WL]
`eq:term-bound`, `eq:history-quantities`).  The supplied data of the loop on `ℓ₀` of the two sides
may differ: the dressed loops do not read them. -/
theorem dressedLoopBoundWith_historyTerms {mT q K : ℕ} (hmq : 1 ≤ mT + q)
    (hK : w.rg.stoppingIndex gbar q ≤ K) (E : Ensemble (2 * L ^ (mT + q)) G)
    (D D' : w.StoppingTermsData hg hle hK E) {B Cw : ℝ}
    (h : (w.stoppingTerms hg hle hmq hK E D').DressedLoopBoundWith
      (w.stoppingTerms hg hle hmq hK E D').labelHistory.volume B Cw) :
    (w.historyTerms hg hle hmq hK E D).DressedLoopBoundWith
      (w.descentHistory hg hle hmq hK E D).volume B Cw := by
  refine ⟨fun κ x hx ↦ ?_, h.weightConstant_nonneg⟩
  -- a field of the term `κ` is a field of its label, with the same dressed loop
  obtain ⟨⟨i, hi⟩, y⟩ := x
  refine (h.norm_dressedLoop_le κ.1.label ⟨⟨i, congrArg (fun κ ↦ κ.1.label) hi⟩, y⟩ hx).trans
    (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  refine Finset.prod_le_prod₀ (fun _ _ ↦ (Real.exp_pos _).le) fun X _ ↦ Real.exp_le_exp.2 <|
    mul_le_mul_of_nonneg_left (Nat.cast_le.2 ?_) h.weightConstant_nonneg
  exact (w.descentHistory hg hle hmq hK E D).historyVolume_le_volume κ X

/-- **The bound of the dressed loops of the labelled terms implies that of the terms with
histories** ([WL] `lem:term-bound`), with the same `C_w` and `B = B_E(𝒞) + I_*(𝒞)`.  The hypothesis
asks more than [WL]: the label volume is smaller than the volume by descent. -/
theorem HasStoppingTermBounds.hasHistoryTermBounds {Λstar Cw : ℝ}
    (h : w.HasStoppingTermBounds Λstar Cw) : w.HasHistoryTermBounds Λstar Cw := by
  intro mT q hmq
  obtain ⟨Q, h⟩ := h mT q hmq
  refine ⟨fun g E ↦ Q.remainderSum g E.data + Q.insertionTotal g E.data,
    fun g hg hle E hE hq K hK D ↦ ?_⟩
  obtain ⟨D', hT, -⟩ := h g hg hle E hE hq K hK
  exact dressedLoopBoundWith_historyTerms hg hle hmq hK.le E D D'
    (StoppingTerms.termBoundWith_iff.2 hT).dressedLoopBoundWith

/-- **Young pairs of labels from integrated bounds on terms with histories** ([WL]
`sec:cauchy-proof`). Assume the estimates on pairs young by descent (expected from
`thm:lf-comparison`, `prop:stopping-shells` and Supplement `prop:dressed-loops-two-runs`),
the history matching, the weight bound of `prop:large-field-weight` and the integrated
form of `eq:term-bound`.

For `0 ≤ b` and `B_h ≥ max(b, 2, C_w + 1)`, the trivial pair and the sum over nontrivial
young pairs each cost at most `C' cauchyRate(min(c, 1/2), ρ, K) (Z_A + Z_B)`, where
`C' = max(C, 0) max(3, 1 + 2δ) + δ (1 + e^B)`. Here `δ = δ(g)` and `B = B(g, E)` are common
to both cutoffs, with each run normalised separately. At `C_P = 2`, old keys contribute
at decay rate `1/2` by `lem:old-component` and `m + 1 ≥ H/2` in `eq:young-old`. -/
theorem HasHistoryPairEstimates.hasPairBounds_of_hasHistoryNumeratorBounds {Λstar b Cw Bh : ℝ}
    (h : w.HasHistoryPairEstimates Λstar b) (hT : w.HasHistoryNumeratorBounds Λstar Cw)
    (hM : w.HasHistoryMatching Λstar) (hLF : w.HasHistoryLargeFieldWeight Bh)
    (hb : 0 ≤ b) (hbh : b ≤ Bh) (hBh : 2 ≤ Bh) (hCw : Cw + 1 ≤ Bh) :
    w.HasPairBounds Λstar := by
  intro mT q hmq g hg hle E hE hq
  obtain ⟨δ, hδ, -, hLF⟩ := hLF mT q hmq
  obtain ⟨B, hT⟩ := hT mT q hmq
  obtain ⟨k₁, hM⟩ := hM mT q hmq g hg hle E hE hq
  obtain ⟨S, C, c, ρ, k₀, hc, hρ₀, hρ₁, h⟩ := h mT q hmq g hg hle E hE hq
  have hδ := hδ g
  refine ⟨S, max C 0 * max 3 (1 + 2 * δ g) + δ g * (1 + Real.exp (B g E + 0)), min c (1 / 2), ρ,
    max (max k₀ k₁) (2 * w.rg.stoppingIndex g q), by positivity, hρ₀, hρ₁,
    fun K hK hk DA DB ↦ ?_⟩
  obtain ⟨⟨hk₀, hk₁⟩, hkj⟩ := (max_le_iff.1 hk).imp_left max_le_iff.1
  obtain ⟨cA, cB, hA, hB, h₀, hy⟩ := h K hK hk₀ DA DB
  -- the rates at the smaller decay constant `min c (1/2)`
  have hr := S.cauchyRate_nonneg (c := min c (1 / 2)) hρ₀ K
  have hθ : C * S.cauchyRate c ρ K ≤ max C 0 * S.cauchyRate (min c (1 / 2)) ρ K :=
    mul_le_mul (le_max_left _ _) (S.cauchyRate_antitone ρ K (min_le_left _ _))
      (S.cauchyRate_nonneg hρ₀ K) (le_max_right _ _)
  have hold := mul_le_mul_of_nonneg_left (S.oldComponentFactor_le_mul_cauchyRate (K := K)
    (B := B g E) (I := 0) (CP := 2) (c := min c (1 / 2)) one_le_two
    ((min_le_right _ _).trans (by norm_num)) hρ₀ le_rfl) hδ
  have hpairs {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ max 3 (1 + 2 * δ g)) :
      C * S.cauchyRate c ρ K * t ≤
        max C 0 * S.cauchyRate (min c (1 / 2)) ρ K * max 3 (1 + 2 * δ g) :=
    mul_le_mul hθ ht' ht (by positivity)
  refine ⟨cA, cB, hA, hB, h₀.trivialPairBound.mono ?_, fun M ↦ ?_⟩
  · have := hpairs zero_le_three (le_max_left _ _)
    have : 0 ≤ δ g * ((1 + Real.exp (B g E + 0)) * S.cauchyRate (min c (1 / 2)) ρ K) := by
      positivity
    linarith
  -- the matching of the terms with histories over `M`
  obtain ⟨M', hM', hcomm, honto⟩ := hM K hK hk₁ DA DB M
  have hdepth : S.youngDepth K + 1 ≤ K - w.rg.stoppingIndex g q := by
    have := S.two_mul_youngDepth_le_sub hkj
    omega
  -- the bounds of the terms with histories of the two runs, each divided by its constant
  have hTA := (StoppingTerms.numeratorBoundWith_smulMeasure_iff _ cA hA).2
    (hT g hg hle E hE hq K hK DA)
  have hTB := (StoppingTerms.numeratorBoundWith_smulMeasure_iff _ cB hB).2
    ((StoppingTerms.ComponentHistory.numeratorBoundWith_castStep_iff _
      (Nat.sub_add_comm (m := 1) hK.le)).2
      (hT g hg hle E hE hq (K + 1) (hK.trans K.lt_succ_self) DB))
  have hLA := (StoppingTerms.largeFieldWeightWith_smulMeasure_iff _ cA hA).2
    (hLF g hg hle E hq K hK DA)
  have hLB := (StoppingTerms.largeFieldWeightWith_smulMeasure_iff _ cB hB).2
    ((StoppingTerms.ComponentHistory.largeFieldWeightWith_castStep_iff _
      (Nat.sub_add_comm (m := 1) hK.le)).2
      (hLF g hg hle E hq (K + 1) (hK.trans K.lt_succ_self) DB))
  refine (StoppingTerms.Matching.youngPairBound_of_coarsening_of_numeratorBoundWith
    ((w.historyCoarsening hg hle hmq hK.le E DA).smulMeasure cA hA)
    ((w.historyCoarseningSucc hg hle hmq hK.le E DB).smulMeasure cB hB)
    (M.smulMeasure hA hB) (hM'.smulMeasure hA hB)
    (cubeSystem_isShift_historyTermsSucc hmq hK.le E DA DB) hcomm
    (fun κ' hκ' _ ↦ honto _ hdepth κ' hκ') hTA hTB hLA hLB one_le_two hBh (by linarith)
    (hy M' hM') hb hbh h₀.nonneg).mono ?_
  rw [max_self, TwoRunTerms.oldVolume]
  have := hpairs (by positivity) (le_max_right 3 (1 + 2 * δ g))
  linarith

/-- **Young pairs of labels from pointwise loop bounds** ([WL] `sec:cauchy-proof`).
Assume `eq:term-bound` for histories and the pair estimates, matching and large-field
weights of `HasHistoryPairEstimates.hasPairBounds_of_hasHistoryNumeratorBounds`. For `0 ≤ b` and
`B_h ≥ max(b, 2, C_w + 1)`, the trivial pair and the sum over nontrivial young pairs each
cost at most `C' cauchyRate(min(c, 1/2), ρ, K) (Z_A + Z_B)` with the same constant
`C' = max(C, 0) max(3, 1 + 2δ) + δ (1 + e^B)`. -/
theorem HasHistoryPairEstimates.hasPairBounds {Λstar b Cw Bh : ℝ}
    (h : w.HasHistoryPairEstimates Λstar b) (hT : w.HasHistoryTermBounds Λstar Cw)
    (hM : w.HasHistoryMatching Λstar) (hLF : w.HasHistoryLargeFieldWeight Bh)
    (hb : 0 ≤ b) (hbh : b ≤ Bh) (hBh : 2 ≤ Bh) (hCw : Cw + 1 ≤ Bh) :
    w.HasPairBounds Λstar :=
  h.hasPairBounds_of_hasHistoryNumeratorBounds hT.hasHistoryNumeratorBounds hM hLF
    hb hbh hBh hCw

@[deprecated (since := "2027-01-01")]
alias HasHistoryPairEstimates.hasPairBounds_of_numerators :=
  HasHistoryPairEstimates.hasPairBounds_of_hasHistoryNumeratorBounds

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
