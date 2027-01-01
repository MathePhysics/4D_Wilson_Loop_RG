module

public import CoreLean.WilsonLoop.Proof.MatchedPairBounds
public import CoreLean.WilsonLoop.Proof.SharedParameters
public import CoreLean.WilsonLoop.Proof.StoppingTermEstimates
public import CoreLean.WilsonLoop.Proof.TwoRunMatching

/-!
# The bounds on two runs with the labelled terms of the runs of a construction — [WL] §9–§11

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) compares the renormalised
expectations `W_K(𝒞)` and `W_{K+1}(𝒞)` through the labelled terms of two runs of the construction
(`sec:two-runs`): run A for the target `(K, ḡ)`, stopped after `K' = K - j_q` steps, and run B for
`(K + 1, ḡ)`, stopped after `K' + 1` steps.  This file names these runs for a construction of [WL]
(`ZeroCouplingSetting.WLConstruction`), states the two parts of [WL] §9–§11 which are about them,
and proves that with the three parts of the estimates at the stopping step
(`Proof/StoppingTermEstimates.lean`) they give the bounds on two runs with the labelled terms
(`RGConstruction.HasTwoRunTermBounds`).

## Main definitions

* `ZeroCouplingSetting.WLConstruction.stoppingTermsSucc`: the labelled terms of run B, the run of
  the target `(K + 1, ḡ)` at its stopping step, typed at the step `K' + 1`.
* `ZeroCouplingSetting.WLConstruction.HasMatchedTerms`: the terms of the two runs are matched
  ([WL] `lem:matched-decomposition`), and the matching covers the terms of run B without large
  fields at a scale `e` with `2 e ≤ K' + 2`.
* `ZeroCouplingSetting.WLConstruction.HasShiftedLabels`,
  `ZeroCouplingSetting.WLConstruction.HasUnshiftedLabels`: the two halves of the matching, on the
  labels: the labels of run A have shifts among those of run B (Supplement `S-lem:matched-terms`),
  and those of run B with no large field at the scale `e` are shifts. For these labels
  `e = 1` is false (`StoppingTerms.Matching.Covers`).
* `ZeroCouplingSetting.WLConstruction.HasPairBounds`: the bounds of the all-small-field pair and
  of the other young pairs by `C a_K (Z_A + Z_B)`, for the two runs each divided by a constant
  ([WL] `thm:lf-comparison`, `prop:stopping-shells`, the proof of `thm:cauchy`).

## Main statements

* `ZeroCouplingSetting.WLConstruction.cubeSystem_isShift_stoppingTermsSucc`: the grids of run B
  at the shared scales are those of run A ([WL] `lem:shared-parameters`(i)).
* `ZeroCouplingSetting.WLConstruction.label_stoppingTerms_injective`,
  `ZeroCouplingSetting.WLConstruction.label_stoppingTermsSucc_injective`: the labels of the runs
  determine their terms, so that there is at most one matching of the two runs.
* `ZeroCouplingSetting.WLConstruction.hasMatchedTerms_iff`: the terms of the two runs are matched
  iff their labels are the shifts of each other (`StoppingTerms.exists_covers_iff`).
* `ZeroCouplingSetting.WLConstruction.HasStoppingValue.hasTwoRunTermBounds_of_terms`: the bounds on
  two runs from any families of labelled terms of the stopping step with these properties.
* `ZeroCouplingSetting.WLConstruction.HasStoppingValue.hasTwoRunTermBounds`: the value of the
  identity, the bounds of the terms and the weight of the large-field terms at the stopping step,
  with the matching and the pair bounds, give `RGConstruction.HasTwoRunTermBounds`.

## Implementation notes

* **The constant of run B is kept.**  [WL] compares the numerators of run B with the constant
  loop exponent of run A and restores it in `eq:constant-swap`, by `|E^B_const - E^A_const| ≤
  C x^W_K` (Supplement `S-eq:loop-numbers`, `S-prop:dressed-loops-two-runs`).  The constant
  `E_const` is supplied data of the terms in Lean (`TubeSetting.StoppingTermsData`), so the pair
  bounds are stated for the dressed loops of the two runs as they are, with `constSwap = 0`: the
  difference `(e^{E^B - E^A} - 1) Ŵ^B` of the two forms is at most `C x^W_K` times the bound of
  `lem:term-bound`, and `x^W_K` is a term of `a_K` (`ComparisonScales.loopNumber_le_cauchyRate`).
* **Each run is divided by a constant.**  The total mass of a run is the partition function of its
  own lattice (`Proof/RunTotalMass.lean`), and the lattice of run B has `L` times as many sites
  per side (`CubeSystem.IsShift.size_eq`), so the raw masses of the two runs are not close.  [WL]
  compares them "after division by the scalar constant of its own trivial label"
  (`sec:cauchy-proof`; `thm:lf-comparison`; Supplement `S-prop:two-run-stopping`).  These
  constants are not defined in Lean, so the pair bounds assert constants `c_A, c_B > 0` by which
  the runs are divided (`StoppingTerms.smulMeasure`).  The division changes neither the numbers
  `W_K`, `W_{K+1}` nor the bounds of [WL] §8 (`StoppingTerms.termBound_smulMeasure_iff`,
  `StoppingTerms.largeFieldWeight_smulMeasure_iff`), and the bounds on two runs are stated for
  some presentation of the two numbers, so it is invisible in `RGConstruction.HasTwoRunTermBounds`.
* **What the parts read.**  The matching and the pair bounds read the indices, the labels, the
  masses and the dressed loops of the terms, which are those of the densities of the runs, and not
  the supplied data of the form of the loop on `ℓ₀`; they are stated for all supplied data.  The
  labelled terms of a density are indexed by their labels (`Density.labelledTerms`,
  `label_stoppingTerms_injective`), and the labels of run A with the trivial choices at the extra
  step fix those of run B (`StoppingTerms.Matching.label_eq`), so there is at most one matching
  (`StoppingTerms.Matching.subsingleton_of_injective_label`): the pair bounds are stated for every
  matching.
* **The setting** is that of [WL] `sec:two-runs`: an ensemble `𝒞` with admissible loops at a level
  `q ≥ q_♯(c_𝒞, ḡ)`, and `K` large.  The numbers of the comparison (the exponents
  `ComparisonScales`, the constants `C`, `c`, the ratio `ρ` and the index from which the bounds
  hold) depend on the ensemble, `ḡ` and `q`, as the constants of `thm:cauchy` do.

## References

* [WL] `sec:two-runs`, `lem:shared-parameters`, `lem:matched-decomposition`, `eq:young-old`,
  `thm:lf-comparison`, `prop:stopping-shells`, `sec:cauchy-proof`, `eq:cauchy-sequence`,
  `eq:constant-swap`.
* Supplement `S-lem:matched-terms`, `S-prop:dressed-loops-two-runs`, `S-eq:loop-numbers`.
-/

@[expose] public section

noncomputable section

open scoped NNReal Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace ZeroCouplingSetting.WLConstruction

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} [NeZero L]
  {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)
  {gbar : ℝ} (hg : 0 < gbar) (hle : gbar ≤ w.rg.constants.γ₀)

/-- **The labelled terms of run B** ([WL] `sec:two-runs`): the labelled terms of the run of the
target `(K + 1, ḡ)` at its stopping step `K + 1 - j_q` (`stoppingTerms`), at the step `K' + 1` of
run B for the stopping step `K' = K - j_q` of run A ([WL] `lem:shared-parameters`(ii)). -/
def stoppingTermsSucc {mT q K : ℕ} (hmq : 1 ≤ mT + q) (hK : w.rg.stoppingIndex gbar q ≤ K)
    (E : Ensemble (2 * L ^ (mT + q)) G) (D : w.StoppingTermsData hg hle (hK.trans K.le_succ) E) :
    StoppingTerms (w.stoppingValue hg hle (hK.trans K.le_succ) E) L
      (K - w.rg.stoppingIndex gbar q + 1) :=
  (w.stoppingTerms hg hle hmq (hK.trans K.le_succ) E D).castStep (Nat.sub_add_comm (m := 1) hK)

variable {w hg hle}

/-- **[WL] `lem:shared-parameters`(i) for the grids**: the cube system of run B is the shift of that
of run A, as the tube settings of the two stopping steps are (`stoppingTubeSetting_isShift`,
`ParameterConstants.TubeSetting.IsShift.cubeSystem`). -/
theorem cubeSystem_isShift_stoppingTermsSucc {mT q K : ℕ} (hmq : 1 ≤ mT + q)
    (hK : w.rg.stoppingIndex gbar q ≤ K) (E : Ensemble (2 * L ^ (mT + q)) G)
    (DA : w.StoppingTermsData hg hle hK E)
    (DB : w.StoppingTermsData hg hle (hK.trans K.le_succ) E) :
    (w.stoppingTerms hg hle hmq hK E DA).cubeSystem.IsShift
      (w.stoppingTermsSucc hg hle hmq hK E DB).cubeSystem := by
  rw [stoppingTermsSucc, StoppingTerms.cubeSystem_castStep]
  exact (stoppingTubeSetting_isShift hK).cubeSystem

/-- **The labels of the run of the target at the stopping step determine its terms**: the labelled
terms of a density are indexed by their labels (`Density.labelledTerms`). -/
theorem label_stoppingTerms_injective {mT q K : ℕ} (hmq : 1 ≤ mT + q)
    (hK : w.rg.stoppingIndex gbar q ≤ K) (E : Ensemble (2 * L ^ (mT + q)) G)
    (D : w.StoppingTermsData hg hle hK E) :
    Function.Injective (w.stoppingTerms hg hle hmq hK E D).label :=
  Subtype.val_injective

/-- **The labels of run B determine its terms** (`label_stoppingTerms_injective`). -/
theorem label_stoppingTermsSucc_injective {mT q K : ℕ} (hmq : 1 ≤ mT + q)
    (hK : w.rg.stoppingIndex gbar q ≤ K) (E : Ensemble (2 * L ^ (mT + q)) G)
    (D : w.StoppingTermsData hg hle (hK.trans K.le_succ) E) :
    Function.Injective (w.stoppingTermsSucc hg hle hmq hK E D).label :=
  (StoppingTerms.injective_label_castStep_iff _).2 (label_stoppingTerms_injective hmq _ E D)

/-- **There is at most one matching of the terms of the two runs**
(`StoppingTerms.Matching.subsingleton_of_injective_label`). -/
instance {mT q K : ℕ} {hmq : 1 ≤ mT + q} {hK : w.rg.stoppingIndex gbar q ≤ K}
    {E : Ensemble (2 * L ^ (mT + q)) G} {DA : w.StoppingTermsData hg hle hK E}
    {DB : w.StoppingTermsData hg hle (hK.trans K.le_succ) E} :
    Subsingleton ((w.stoppingTerms hg hle hmq hK E DA).Matching
      (w.stoppingTermsSucc hg hle hmq hK E DB)) :=
  StoppingTerms.Matching.subsingleton_of_injective_label
    (label_stoppingTermsSucc_injective hmq hK E DB)

variable (w) in
/-- **The terms of the two runs are matched** ([WL] `lem:matched-decomposition`, Supplement
`S-lem:matched-terms`): for every ensemble `𝒞` with admissible loops at a level
`q ≥ q_♯(c_𝒞, ḡ)`, with `m_T + q ≥ 1`, for `K` large there is a matching
(`StoppingTerms.Matching`) of the labelled terms of run A at its stopping step `K' = K - j_q`
(`stoppingTerms`) with those of run B at `K' + 1` (`stoppingTermsSucc`), whatever the supplied
data of the form of the loop on `ℓ₀`, which the matching does not read, and it covers the terms of
run B without large fields at a scale `e` of run B with `2 e ≤ K' + 2`
(`StoppingTerms.Matching.Covers`).

This is a statement about the labels alone (`hasMatchedTerms_iff`). For a construction
we can take `e = N + 1`, one more than the largest depth of run B's operations
(`StoppingTerms.Matching.Covers`). -/
def HasMatchedTerms (Λstar : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    (E : Ensemble (2 * L ^ (mT + q)) G), E.Admissible Λstar →
    w.rg.constants.qsharp E.repConst g ≤ q → ∃ k₀ : ℕ,
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K), k₀ ≤ K →
      ∀ (DA : w.StoppingTermsData hg hle hK.le E)
        (DB : w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E),
        ∃ (M : (w.stoppingTerms hg hle hmq hK.le E DA).Matching
          (w.stoppingTermsSucc hg hle hmq hK.le E DB)) (e : ℕ),
          2 * e ≤ K - w.rg.stoppingIndex g q + 2 ∧ M.Covers e

variable (w) in
/-- **The labels of run A have shifts among those of run B** ([WL] `lem:matched-decomposition`,
first sentence, with Supplement `S-lem:matched-terms` at the order `K'`): in the setting of
`HasMatchedTerms`, for `K` large every label of run A at `K' = K - j_q` (`stoppingTerms`) agrees
at the shared scales with a label of run B at `K' + 1` (`stoppingTermsSucc`) which has no large
field at the extra step (`StoppingTerms.HasShiftedLabels`). -/
def HasShiftedLabels (Λstar : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    (E : Ensemble (2 * L ^ (mT + q)) G), E.Admissible Λstar →
    w.rg.constants.qsharp E.repConst g ≤ q → ∃ k₀ : ℕ,
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K), k₀ ≤ K →
      ∀ (DA : w.StoppingTermsData hg hle hK.le E)
        (DB : w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E),
        (w.stoppingTerms hg hle hmq hK.le E DA).HasShiftedLabels
          (w.stoppingTermsSucc hg hle hmq hK.le E DB)

variable (w) in
/-- **The labels of run B with no large field at a scale `e` are shifts of those of run A.**
This is the label version of the last assertion of [WL] `lem:matched-decomposition`
(`StoppingTerms.HasUnshiftedLabels`). In the setting of `HasMatchedTerms`, for `K` large there is a
scale `e` of run B with `2 e ≤ K' + 2` such that every label of run B at `K' + 1` with `Z^B_e = ∅`
agrees at the shared scales with a label of run A at `K'`.

For labels `e = 1` is false because a relic can retain an earlier birth erased from the
label (`StoppingTerms.Matching.Covers`, Supplement `S-def:matched-terms`(iii)). The construction
uses `e` one more than the largest depth of run B's operations (`hasUnshiftedLabels`). -/
def HasUnshiftedLabels (Λstar : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    (E : Ensemble (2 * L ^ (mT + q)) G), E.Admissible Λstar →
    w.rg.constants.qsharp E.repConst g ≤ q → ∃ k₀ : ℕ,
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K), k₀ ≤ K →
      ∀ (DA : w.StoppingTermsData hg hle hK.le E)
        (DB : w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E), ∃ e : ℕ,
        2 * e ≤ K - w.rg.stoppingIndex g q + 2 ∧
          (w.stoppingTerms hg hle hmq hK.le E DA).HasUnshiftedLabels
            (w.stoppingTermsSucc hg hle hmq hK.le E DB) e

/-- **The terms of the two runs are matched iff their labels are the shifts of each other** ([WL]
`lem:matched-decomposition`; `StoppingTerms.exists_covers_iff`): the cube system of run B is a
shift of that of run A (`cubeSystem_isShift_stoppingTermsSucc`) and the labels of each run
determine its terms (`label_stoppingTerms_injective`, `label_stoppingTermsSucc_injective`).  The
scale `e` of the second half may be taken `≥ 1` (`StoppingTerms.HasUnshiftedLabels.mono`). -/
theorem hasMatchedTerms_iff {Λstar : ℝ} :
    w.HasMatchedTerms Λstar ↔ w.HasShiftedLabels Λstar ∧ w.HasUnshiftedLabels Λstar := by
  have key : ∀ {mT q : ℕ} (hmq : 1 ≤ mT + q) {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
      (E : Ensemble (2 * L ^ (mT + q)) G) {K : ℕ} (hK : w.rg.stoppingIndex g q < K)
      (DA : w.StoppingTermsData hg hle hK.le E)
      (DB : w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E),
      (∃ (M : (w.stoppingTerms hg hle hmq hK.le E DA).Matching
          (w.stoppingTermsSucc hg hle hmq hK.le E DB)) (e : ℕ),
          2 * e ≤ K - w.rg.stoppingIndex g q + 2 ∧ M.Covers e) ↔
        (w.stoppingTerms hg hle hmq hK.le E DA).HasShiftedLabels
            (w.stoppingTermsSucc hg hle hmq hK.le E DB) ∧
          ∃ e : ℕ, 2 * e ≤ K - w.rg.stoppingIndex g q + 2 ∧
            (w.stoppingTerms hg hle hmq hK.le E DA).HasUnshiftedLabels
              (w.stoppingTermsSucc hg hle hmq hK.le E DB) e := by
    intro mT q hmq g hg hle E K hK DA DB
    have hiff := fun {e : ℕ} (he : 1 ≤ e) ↦ StoppingTerms.exists_covers_iff
      (cubeSystem_isShift_stoppingTermsSucc hmq hK.le E DA DB)
      (label_stoppingTerms_injective hmq hK.le E DA)
      (label_stoppingTermsSucc_injective (hg := hg) (hle := hle) hmq hK.le E DB) he
    refine ⟨fun ⟨M, e, he, hM⟩ ↦ ⟨M.hasShiftedLabels, e, he, hM.hasUnshiftedLabels⟩,
      fun ⟨h, e, he, h'⟩ ↦ ?_⟩
    obtain ⟨M, hM⟩ := (hiff (le_max_right e 1)).2 ⟨h, h'.mono (le_max_left e 1)⟩
    exact ⟨M, max e 1, by omega, hM⟩
  refine ⟨fun h ↦ ⟨fun mT q hmq g hg hle E hE hq ↦ ?_, fun mT q hmq g hg hle E hE hq ↦ ?_⟩,
    fun ⟨h, h'⟩ mT q hmq g hg hle E hE hq ↦ ?_⟩
  · obtain ⟨k₀, hk⟩ := h mT q hmq g hg hle E hE hq
    exact ⟨k₀, fun K hK hk₀ DA DB ↦ ((key hmq hg hle E hK DA DB).1 (hk K hK hk₀ DA DB)).1⟩
  · obtain ⟨k₀, hk⟩ := h mT q hmq g hg hle E hE hq
    exact ⟨k₀, fun K hK hk₀ DA DB ↦ ((key hmq hg hle E hK DA DB).1 (hk K hK hk₀ DA DB)).2⟩
  · obtain ⟨k₀, hk⟩ := h mT q hmq g hg hle E hE hq
    obtain ⟨k₁, hk'⟩ := h' mT q hmq g hg hle E hE hq
    exact ⟨max k₀ k₁, fun K hK hk₀ DA DB ↦ (key hmq hg hle E hK DA DB).2
      ⟨hk K hK (le_of_max_le_left hk₀) DA DB, hk' K hK (le_of_max_le_right hk₀) DA DB⟩⟩

variable (w) in
/-- **The bounds of the young pairs of the two runs** ([WL] `thm:lf-comparison`,
`prop:stopping-shells`, with `lem:soft-shells`, `cor:tested-quantities` and Supplement
`S-prop:dressed-loops-two-runs`, as the proof of `thm:cauchy` in `sec:cauchy-proof` combines
them): for every ensemble `𝒞` with admissible loops at a level `q ≥ q_♯(c_𝒞, ḡ)`, with
`m_T + q ≥ 1`, there are exponents of the comparison (`ComparisonScales`), constants `C`, `c > 0`
and a ratio `0 ≤ ρ < 1` such that for `K` large, with `a_K = C (ρ^K + e^{-cH} + H^{2 - a_*} +
x^W_K)` (`ComparisonScales.cauchyRate`, [WL] `eq:cauchy-sequence`), the labelled terms of run A at
`K' = K - j_q` and of run B at `K' + 1`, each divided by a constant `c_A, c_B > 0`
(`StoppingTerms.smulMeasure`), have

* the bound of the all-small-field pair, `|Z^B_{ℓ₀} - Z^A_{ℓ₀}| + |N^B_{ℓ₀} - N^A_{ℓ₀}| ≤
  a_K (Z_A + Z_B)` (`StoppingTerms.TrivialPairBound`);
* for every matching (there is at most one, `label_stoppingTermsSucc_injective`), the bound of the
  other young pairs at the depth `m = ⌊H/2⌋` (`eq:young-old`) by `a_K (Z_A + Z_B)`
  (`StoppingTerms.Matching.YoungPairBound`).

[WL] divides each run by the scalar constant of its own trivial label (`sec:cauchy-proof`), a
constant which Lean does not define; without a division the statement would be false, the total
masses of the two runs being partition functions of lattices of different sizes (module
docstring).  The dressed loops of run B keep its constant (module docstring); the terms with their
masses and dressed loops are those of the runs, whatever the supplied data of the form of the loop
on `ℓ₀`.

In the first indexing of the Core (`lem:operation-gluing`), a later treatment can erase
the large fields of a nontrivial extra step from the label (the new label after
`lem:r-integrals`). If the resulting label is that of a matched term, Lean merges the terms
and counts their combined mass in the pair. In the exponentiated indexing used in [WL]
(Core `thm:r-operation`(iii), (iv), `lem:operation-seeds`), first-class histories enter the
exponent of the term on which the treated regions are small. A second-class relic retains
its history by descent (Supplement `S-def:matched-terms`(iii)). -/
def HasPairBounds (Λstar : ℝ) : Prop :=
  ∀ mT q : ℕ, ∀ hmq : 1 ≤ mT + q, ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
    (E : Ensemble (2 * L ^ (mT + q)) G), E.Admissible Λstar →
    w.rg.constants.qsharp E.repConst g ≤ q →
    ∃ (S : ComparisonScales) (C c ρ : ℝ) (k₀ : ℕ), 0 < c ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K), k₀ ≤ K →
      ∀ (DA : w.StoppingTermsData hg hle hK.le E)
        (DB : w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E),
        ∃ (cA cB : ℝ≥0) (hA : cA ≠ 0) (hB : cB ≠ 0),
          ((w.stoppingTerms hg hle hmq hK.le E DA).smulMeasure cA hA).TrivialPairBound
              ((w.stoppingTermsSucc hg hle hmq hK.le E DB).smulMeasure cB hB)
              (C * S.cauchyRate c ρ K) ∧
            ∀ M : (w.stoppingTerms hg hle hmq hK.le E DA).Matching
                (w.stoppingTermsSucc hg hle hmq hK.le E DB),
              (M.smulMeasure hA hB).YoungPairBound (S.youngDepth K) (C * S.cauchyRate c ρ K)

variable {Λstar : ℝ}

/-- **The terms of the two runs are matched with the pair bounds** ([WL] `sec:cauchy-proof`): the
matching (`HasMatchedTerms`) and the bounds of the young pairs (`HasPairBounds`) in one statement
for the labelled terms of the two runs (`StoppingTerms.HasMatchedPairBounds`), with the grids of
`lem:shared-parameters`(i). -/
theorem HasMatchedTerms.exists_hasMatchedPairBounds (hM : w.HasMatchedTerms Λstar)
    (hP : w.HasPairBounds Λstar) {mT q : ℕ} (hmq : 1 ≤ mT + q) {g : ℝ} (hg : 0 < g)
    (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G) (hE : E.Admissible Λstar)
    (hlevel : w.rg.constants.qsharp E.repConst g ≤ q) :
    ∃ (S : ComparisonScales) (C c ρ : ℝ) (k₀ : ℕ), 0 < c ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K), k₀ ≤ K →
      ∀ (DA : w.StoppingTermsData hg hle hK.le E)
        (DB : w.StoppingTermsData hg hle (hK.le.trans K.le_succ) E),
        (w.stoppingTerms hg hle hmq hK.le E DA).HasMatchedPairBounds
          (w.stoppingTermsSucc hg hle hmq hK.le E DB) (S.youngDepth K)
          (C * S.cauchyRate c ρ K) := by
  obtain ⟨k₁, hM⟩ := hM mT q hmq g hg hle E hE hlevel
  obtain ⟨S, C, c, ρ, k₂, hc, hρ₀, hρ₁, hP⟩ := hP mT q hmq g hg hle E hE hlevel
  refine ⟨S, C, c, ρ, max k₁ k₂, hc, hρ₀, hρ₁, fun K hK hk DA DB ↦ ?_⟩
  obtain ⟨M, e, he, hMe⟩ := hM K hK (le_of_max_le_left hk) DA DB
  obtain ⟨cA, cB, hA, hB, h₀, hy⟩ := hP K hK (le_of_max_le_right hk) DA DB
  exact ⟨cubeSystem_isShift_stoppingTermsSucc hmq hK.le E DA DB, M, e, he, hMe, cA, cB, hA, hB,
    h₀, hy M⟩

/-- **The bounds on two runs from any families of labelled terms at the stopping step** ([WL]
§9–§11): let `𝒯` be a set of labelled terms of the number `W_K(𝒞)` of the identity at the stopping
step, for every ensemble and every `K ≥ j_q`. If for every ensemble and `K > j_q` of the setting one
of them has the bounds of `lem:term-bound`, with quantities `B_E(𝒞)`, `I_*(𝒞)` which do not depend
on `K`, if all have the bound of `prop:large-field-weight`, and if for `K` large those at `K` and at
`K + 1` are matched with the pair bounds by `C (ρ^K + e^{-cH} + H^{2 - a_*} + x^W_K)`
(`StoppingTerms.HasMatchedPairBounds`, `eq:cauchy-sequence`), the construction has the bounds on two
runs (`RGConstruction.HasTwoRunTermBounds`).

It is used for the terms with the carried loops (`hasTwoRunTermBounds`) and for those with summed
loops (`hasTwoRunTermBounds_of_summed`). The constant `C` of `eq:cauchy-sequence` is the larger of
that of the pair bounds and `e^{B_E + I_*} (1 + δ̄_LF)`. -/
theorem HasStoppingValue.hasTwoRunTermBounds_of_terms (c : LargeFieldConstants)
    (hv : w.HasStoppingValue)
    (𝒯 : ∀ {mT q : ℕ}, 1 ≤ mT + q → ∀ {g : ℝ} (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) {K : ℕ}
      (hK : w.rg.stoppingIndex g q ≤ K) (E : Ensemble (2 * L ^ (mT + q)) G),
      Set (StoppingTerms (w.stoppingValue hg hle hK E) L (K - w.rg.stoppingIndex g q)))
    (hB : ∀ (mT q : ℕ) (hmq : 1 ≤ mT + q), ∃ BE I : ℝ → EnsembleData G → ℝ,
      ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G),
        E.Admissible Λstar → w.rg.constants.qsharp E.repConst g ≤ q →
        ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K), ∃ A ∈ 𝒯 hmq hg hle hK.le E,
          A.TermBound (BE g E.data) (I g E.data) c.weightConstant)
    (hC : ∀ (mT q : ℕ) (hmq : 1 ≤ mT + q), ∃ δ : ℝ → ℝ, (∀ g, 0 ≤ δ g) ∧
      ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀) (E : Ensemble (2 * L ^ (mT + q)) G),
        w.rg.constants.qsharp E.repConst g ≤ q →
        ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K), ∀ A ∈ 𝒯 hmq hg hle hK.le E,
          A.LargeFieldWeight c.historyCoefficient (δ g))
    (hP : ∀ (mT q : ℕ) (hmq : 1 ≤ mT + q) (g : ℝ) (hg : 0 < g) (hle : g ≤ w.rg.constants.γ₀)
      (E : Ensemble (2 * L ^ (mT + q)) G), E.Admissible Λstar →
      w.rg.constants.qsharp E.repConst g ≤ q →
      ∃ (S : ComparisonScales) (C c₀ ρ : ℝ) (k₀ : ℕ), 0 < c₀ ∧ 0 ≤ ρ ∧ ρ < 1 ∧
        ∀ (K : ℕ) (hK : w.rg.stoppingIndex g q < K), k₀ ≤ K →
        ∀ A ∈ 𝒯 hmq hg hle hK.le E, ∀ B ∈ 𝒯 hmq hg hle (hK.le.trans K.le_succ) E,
          A.HasMatchedPairBounds (B.castStep (Nat.sub_add_comm (m := 1) hK.le)) (S.youngDepth K)
            (C * S.cauchyRate c₀ ρ K)) :
    w.rg.HasTwoRunTermBounds Λstar := by
  intro mT g hg hle q hmq E hE hlevel
  obtain ⟨BE, I, hT⟩ := hB mT q hmq
  obtain ⟨δ, hδ, hLF⟩ := hC mT q hmq
  obtain ⟨S, C₀, c₀, ρ, k₀, hc₀, hρ₀, hρ₁, hP⟩ := hP mT q hmq g hg hle E hE hlevel
  set j := w.rg.stoppingIndex g q
  set C := max C₀ (Real.exp (BE g E.data + I g E.data) * (1 + δ g))
  have hC₀ : 0 ≤ C := le_max_of_le_right (by have := hδ g; positivity)
  refine ⟨{ c with
    scales := S
    const := C
    decay := c₀
    ratio := ρ
    start := max k₀ (j + 1)
    decay_pos := hc₀
    ratio_nonneg := hρ₀
    ratio_lt_one := hρ₁
    remainderSum := BE g E.data
    insertionTotal := I g E.data
    largeFieldWeight := δ g
    exp_mul_le_const := le_max_right _ _
    exists_twoRunTerms := fun K hK ↦ ?_ }⟩
  have hjK : j < K := (le_max_right _ _).trans hK
  have hjK' : j < K + 1 := hjK.trans K.lt_succ_self
  obtain ⟨A, hA, hTA⟩ := hT g hg hle E hE hlevel K hjK
  obtain ⟨B, hB, hTB⟩ := hT g hg hle E hE hlevel (K + 1) hjK'
  have hrate : C₀ * S.cauchyRate c₀ ρ K ≤ C * S.cauchyRate c₀ ρ K :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (S.cauchyRate_nonneg hρ₀ K)
  -- the runs at the numbers `W_K`, `W_{K+1}` (`eq:two-integrals`)
  obtain ⟨R, hRA, hRB, hLA, hLB, h₀, hy, hs, he⟩ :=
    ((hP K hjK (le_of_max_le_left hK) A hA B hB).mono hrate).exists_twoRunTerms
      (hv mT q hmq g hg hle K hjK.le E)
      (hv mT q hmq g hg hle (K + 1) (hjK.le.trans K.le_succ) E) hTA
      ((StoppingTerms.termBound_castStep_iff _).2 hTB) (hLF g hg hle E hlevel K hjK A hA)
      ((StoppingTerms.largeFieldWeight_castStep_iff _).2
        (hLF g hg hle E hlevel (K + 1) hjK' B hB))
  refine ⟨R, hRA, hRB, hLA, hLB, h₀, hy, ?_, he⟩
  rw [hs, norm_zero]
  exact mul_nonneg hC₀ (S.loopNumber_nonneg K)

/-- **The bounds on two runs with the labelled terms of the runs** ([WL] §9–§11): the value of the
identity at the stopping step (`HasStoppingValue`, `eq:two-integrals`), the bounds of the terms with
the constant `C_w` of the constants `c` of the large-field weights (`HasStoppingTermBounds`,
`lem:term-bound`), the weight of the large-field terms with their coefficient `B_h`
(`HasLargeFieldWeight`, `prop:large-field-weight`), the matching of the terms of the two runs
(`HasMatchedTerms`, `lem:matched-decomposition`) and the bounds of the young pairs
(`HasPairBounds`, `thm:lf-comparison`, `prop:stopping-shells`) give the bounds on two runs with the
labelled terms (`RGConstruction.HasTwoRunTermBounds`).

The runs are the labelled terms of the run of the target at `K` and at `K + 1`
(`stoppingTerms`, `stoppingTermsSucc`), on the cube systems of `lem:shared-parameters`(i)
(`cubeSystem_isShift_stoppingTermsSucc`), each divided by the constant of the pair bounds
(`StoppingTerms.smulMeasure`), with the constant of run B kept (`constSwap = 0`); the
constants `B_E(𝒞)`, `I_*(𝒞)` and `δ̄_LF` are those of the stopping step, which do not depend on
`K`, and the constant `C` of `eq:cauchy-sequence` is the larger of that of the pair bounds and
`e^{B_E + I_*} (1 + δ̄_LF)`. -/
theorem HasStoppingValue.hasTwoRunTermBounds (c : LargeFieldConstants) (hv : w.HasStoppingValue)
    (hB : w.HasStoppingTermBounds Λstar c.weightConstant)
    (hC : w.HasLargeFieldWeight c.historyCoefficient) (hM : w.HasMatchedTerms Λstar)
    (hP : w.HasPairBounds Λstar) : w.rg.HasTwoRunTermBounds Λstar := by
  refine hv.hasTwoRunTermBounds_of_terms c
    (fun hmq _ hg hle _ hK E ↦ Set.range (w.stoppingTerms hg hle hmq hK E)) (fun mT q hmq ↦ ?_)
    (fun mT q hmq ↦ ?_) fun mT q hmq g hg hle E hE hlevel ↦ ?_
  · obtain ⟨Q, hQ⟩ := hB mT q hmq
    refine ⟨Q.remainderSum, Q.insertionTotal, fun g hg hle E hE hlevel K hK ↦ ?_⟩
    obtain ⟨D, hT, -⟩ := hQ g hg hle E hE hlevel K hK
    exact ⟨_, ⟨D, rfl⟩, hT⟩
  · obtain ⟨δ, hδ, -, hLF⟩ := hC mT q hmq
    exact ⟨δ, hδ, fun g hg hle E hlevel K hK ↦
      Set.forall_mem_range.2 (hLF g hg hle E hlevel K hK)⟩
  · obtain ⟨S, C, c, ρ, k₀, hc, hρ₀, hρ₁, h⟩ :=
      hM.exists_hasMatchedPairBounds hP hmq hg hle E hE hlevel
    exact ⟨S, C, c, ρ, k₀, hc, hρ₀, hρ₁, fun K hK hk ↦
      Set.forall_mem_range.2 fun DA ↦ Set.forall_mem_range.2 (h K hK hk DA)⟩

end ZeroCouplingSetting.WLConstruction

end WilsonLoop

end CoreLean
