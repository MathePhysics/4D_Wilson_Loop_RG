module

public import CoreLean.WilsonLoop.Proof.DensityTermRegularPart
public import CoreLean.WilsonLoop.Proof.RegularValues
public import CoreLean.WilsonLoop.Proof.SmallFieldTermRun
public import CoreLean.WilsonLoop.Proof.StoppingRuns
public import CoreLean.WilsonLoop.Proof.TrivialTermLowerBound
public import CoreLean.WilsonLoop.Proof.TubeSmallness
import CoreLean.WilsonLoop.Proof.RemainingRegularParts

/-!
# The small-field term of a stopping run — [WL] `prop:large-field-weight`

The lower bound of the mass of `ℓ₀` (`Proof/TrivialTermLowerBound.lean`,
`Proof/LargeFieldMass.lean`) reads three facts about the density `ϱ_{K'}` of a stopping run: a term
with the trivial index, the label `top` and the weight one where its test passes (Core
`lem:numbers-form`), and the two halves of Core `eq:theorem-two` on it, the first family and the
rest. Core `eq:theorem-two` is a statement about the Core's spaces of pairs; the halves are stated
for the spaces `DensitySpaces.core` with fixed numbers (`DensitySpaces.HasCoreNumbers`), and that
the densities of the run are densities with such spaces is a statement of its own.

## Main definitions

* `Density.TermMarks.IsTrivialAt`: a term of the trivial index.
* `Density.TermMarks.IsSmallFieldIndex`: a term of the trivial index with the label `top` and the
  weight one where its test passes, the term of small fields.
* `Density.HasTrivialTermValues`: such a term with the two bounds of `eq:theorem-two`.
* `DensitySpaces.HasCoreNumbers`: the spaces of the Core with given numbers.

## Main statements

* `ParameterConstants.TubeSetting.half_coupling_le_ε` compares the coupling to the
  plaquette threshold by [WL] `lem:tube-couplings`(i).
* `ParameterConstants.TubeSetting.exists_isSmallFieldIndex_historyDensity`: every density of a
  history has a term of small fields, Core `lem:numbers-form` (`Proof/SmallFieldTermRun.lean`).
* `exists_eventually_isSmallFieldIndex_of_hasDensities`: the term of small fields at the stopping
  step, Core `lem:numbers-form`, [WL] `thm:densities`.
* `exists_eventually_hasCoreNumbers_and_hasRemainingRegularBound_of_hasDensities` leaves open
  the uniform numbers of the Core spaces and the summed bound on top terms for one choice of
  shared data.
* `exists_eventually_hasCoreNumbers_of_hasDensities` projects the spaces and their numbers.
* `exists_eventually_hasRegularValues_stoppingRuns`: the first family of Core `eq:theorem-two` on
  every term of `ϱ_{K'}`, for the spaces of the Core with given numbers; from
  `exists_eventually_hasRegularValues`.
* `exists_eventually_hasRemainingRegularBound_of_hasDensities` transfers this summed bound
  to every compatible choice of shared data.
* `exists_eventually_hasTrivialTermValues_of_hasDensities`: the four together.
-/

@[expose] public section

noncomputable section

open MeasureTheory CoreLean.RetainedSmallField
open scoped ENNReal

namespace CoreLean.WilsonLoop

variable {N : ℕ}

/-- The half-coupling is within the test threshold ([WL] `lem:tube-couplings`(i),
`eq:trivial-term-lower`). The tube ratio is at most `3/2` and the logarithm is at least two. -/
theorem ParameterConstants.TubeSetting.half_coupling_le_ε {L : ℕ} {PC : ParameterConstants L}
    {S : PC.TubeSetting} {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) (hA : 1 ≤ PC.A₀)
    {n : ℕ} (hn : n ≤ S.k) : (S.parameterSystem x).coupling n / 2 ≤ (S.parameterSystem x).ε n := by
  have hρ : Real.sqrt S.tube.ratio ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, S.tube.ratio_le.trans (by norm_num)⟩
  have hg : (S.parameterSystem x).coupling n ≤ 2 * S.ref n :=
    (Tube.coupling_le_ref (hx.lower_le n hn)).trans
      (mul_le_mul_of_nonneg_right hρ (S.ref_pos n).le)
  have he : 1 ≤ Real.log (S.ref n ^ (-2 : ℤ)) ^ (PC.p₀ : ℝ) :=
    Real.one_le_rpow (one_le_two.trans (S.two_le_log_ref n)) PC.p₀_nonneg
  calc
    _ ≤ S.ref n := by linarith
    _ ≤ PC.A₀ * S.ref n := le_mul_of_one_le_left (S.ref_pos n).le hA
    _ ≤ _ := le_mul_of_one_le_right (mul_pos PC.A₀_pos (S.ref_pos n)).le he

/-- **The term `i` has the trivial index** (Core `def:local-density`, `lem:numbers-form`: the
trivial index `𝔥_⋆`): its marks are the trivial mark `HistoryMark.trivial`, of a cube in `Ω_i` and
`Λ_i`, not in `𝖱` and in no component which an operation may treat, at every pair `(i, □)`.  This is
the condition of `HistoryIndexing.HasSmallFieldTerm` (`HistoryIndexing.hasSmallFieldTerm_iff`).
In the Core's summed density this index selects the term of small fields whose constant
`E^{ℓ₀}` [WL] uses for the normalisation in `prop:large-field-weight`.  For the marks of the
unsummed run (`ParameterConstants.TubeSetting.historyMarks`) it selects only the pure history,
before summing over the first-class choices (Core `eq:r-exponentiation`).

In the Core the index determines the term (`def:local-density`); for the run this holds operation
by operation (`HistoryIndexing.step`, `HistoryIndexing.operation`), so that at most one term has the
trivial index, but it is not yet a lemma for the marks of the run. -/
def Density.TermMarks.IsTrivialAt {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}
    {ϱ : Density C G n} {hn : n ≤ C.k} (𝔥 : ϱ.TermMarks hn) (i : ϱ.Index) : Prop :=
  𝔥 i = fun _ ↦ Density.HistoryMark.trivial

/-- **The term of small fields of a marked density** (Core `def:local-density`,
`lem:numbers-form`; [WL] the proof of `prop:large-field-weight`): the term `i` has the trivial
index, the label `top` (no large-field region), and the weight one almost everywhere where its test
passes (the empty product of the weights of its components). -/
structure Density.TermMarks.IsSmallFieldIndex {C : CubeSystem} {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] {n : ℕ} {ϱ : Density C G n} {hn : n ≤ C.k} (𝔥 : ϱ.TermMarks hn)
    (c : DensityConstants C G) (i : ϱ.Index) : Prop where
  /-- The marks of the term are trivial. -/
  isTrivialAt : 𝔥.IsTrivialAt i
  /-- The term has no large-field region. -/
  label_eq_top : (ϱ.term i).label = Label.top C n hn
  /-- The weight is one almost everywhere where the test passes. -/
  ae_weight_eq_one :
    ∀ᵐ y ∂(ϱ.term i).measure, (ϱ.term i).testFunction c y = 1 → (ϱ.term i).weight y = 1

/-- **A term with the trivial marks, the label `top` and the weight one is a term of small
fields**: the weight one everywhere gives the third condition at every constants `c`. -/
theorem Density.HasTrivialTopTerm.exists_isSmallFieldIndex {C : CubeSystem} {G : GaugeGroup N}
    [NeZero N] [CompactSpace G.carrier] {n : ℕ} {ϱ : Density C G n} {hn : n ≤ C.k}
    {𝔥 : ϱ.TermMarks hn} (h : ϱ.HasTrivialTopTerm .trivial 𝔥)
    (hw : ∀ i, (ϱ.term i).weight = 1) (c : DensityConstants C G) :
    ∃ i, 𝔥.IsSmallFieldIndex c i :=
  let ⟨i, h𝔥, hℓ⟩ := h
  ⟨i, h𝔥, hℓ, .of_forall fun y _ ↦ by rw [hw i, Pi.one_apply]⟩

/-- **Every density `ϱ^h_n` of a history has a term of small fields** (Core `lem:numbers-form`;
[WL], the proof of `prop:large-field-weight`), for run data of the tube whose steps have the
numbers of the Core at the orders below `n`: the term of
`ParameterConstants.TubeSetting.hasTrivialTopTerm_historyDensity`, whose weight is one
(`ParameterConstants.TubeSetting.weight_term_historyDensity`). -/
theorem ParameterConstants.TubeSetting.exists_isSmallFieldIndex_historyDensity {G : GaugeGroup N}
    [NeZero N] [CompactSpace G.carrier] {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting)
    {𝔇 : RunData S.cubeSystem G} (hR : S.IsRunData 𝔇) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    {n : ℕ} (hn : n ≤ S.k) (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (c : DensityConstants S.cubeSystem G) :
    ∃ i, (S.historyMarks 𝔇 β x n hn).IsSmallFieldIndex c i :=
  (S.hasTrivialTopTerm_historyDensity 𝔇 β x hR hn hnum).exists_isSmallFieldIndex
    (S.weight_term_historyDensity 𝔇 β x hn) c

/-- The inputs for the term of small fields of a marked density (Core `lem:numbers-form`,
`eq:theorem-two`): a term of small fields with the bound of the first family per scale and a bound
of the sum over the scales of the second family and the uncollected terms. -/
def Density.HasTrivialTermValues {C : CubeSystem} {G : GaugeGroup N} [NeZero N]
    [CompactSpace G.carrier] {n : ℕ} (ϱ : Density C G n) {hn : n ≤ C.k}
    (𝔥 : ϱ.TermMarks hn) (c : DensityConstants C G) (D : DensityCouplings N C) (E b B : ℝ) :
    Prop :=
  ∃ i, 𝔥.IsSmallFieldIndex c i ∧ (ϱ.term i).HasRegularValues c D E b ∧
    (ϱ.term i).HasRemainingRegularBound c D B

/-- **The spaces of the Core with given numbers** (Core `def:density`, `sec:regular-values`):
`𝒮` is `DensitySpaces.core` with the reference couplings `ĝ`, for parameters of the spaces of
pairs with the constants `P₀` of the derived configurations, the exponent `β_d`, the number `B_r`
and the block size `M_c = L^{mc}` (`PairSpaceParams.HasNumbers`): the spaces of
`WLConstruction.HasRegularValues`. -/
def DensitySpaces.HasCoreNumbers {C : CubeSystem} {G : GaugeGroup N} [NeZero N]
    (𝒮 : DensitySpaces N C) (ĝ : ℕ → ℝ) {hG : G.LieInput} {L : ℕ}
    (P₀ : DerivedConstants hG L) (βd Br : ℝ) (mc : ℕ) : Prop :=
  ∃ (Pp : PairSpaceParams N C G)
    (derivedOver : (j : ℕ) → (hj : j ≤ C.k) → PairSetsOver N (C.pi j hj))
    (relicFamilies : (m : ℕ) → (Y : Finset (Site C.size)) →
      Set (PolydiscFamily (PairOn N Y × (Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) ×
        (Fin m → Form1 N C.size)))),
    Pp.HasNumbers P₀ βd Br mc ∧ 𝒮 = DensitySpaces.core Pp ĝ derivedOver relicFamilies

variable (G : GaugeGroup N) [CompactSpace G.carrier] [ConnectedSpace G.carrier]
  (hsimple : G.IsSimple) (Λstar : ℝ) (L : ℕ) [NeZero L]

omit [ConnectedSpace G.carrier] in
/-- **The term of small fields at the stopping step** ([WL] `thm:densities`, the proof of
`prop:large-field-weight`: "`ℓ₀` is its term of small fields, the term of the trivial index";
Core `lem:numbers-form`, `def:local-density`).

Every density `ϱ_{K'}` of a stopping run has a term of the trivial index with the label `top` whose
weight is one where its test passes: the steps keep the term without large fields with the trivial
marks, and every term of the run has the weight one, the operation putting the weight `1`
(`ParameterConstants.TubeSetting.exists_isSmallFieldIndex_historyDensity`, at the run data of the
stopping run, whose steps have the numbers of the Core).  This holds for every construction and
every choice of the constants: the hypotheses `HasDensities K`, `2 ≤ Λ_*`, `L` odd and
`L ≥ L₀(Λ_*)` are not used (nor is the connectedness of the group); they are kept so that the
statement has the form of the other inputs of
`exists_eventually_hasTrivialTermValues_of_hasDensities`. -/
theorem exists_eventually_isSmallFieldIndex_of_hasDensities (_hΛ : 2 ≤ Λstar) (_hOdd : Odd L)
    (_hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) fun w ↦
        w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
          ∃ i, (S.historyMarks 𝔇 β x n hn).IsSmallFieldIndex 𝔇.c i := by
  have := hsimple.neZero
  refine ForallWLConstantsBeyond.of_forall fun P T C eMc O Hc K _ ↦
    ZeroCouplingSetting.ForallWLConstructionsBelow.of_forall fun w _ ↦ ?_
  intro mT q _ g hg hle _ _ K' hK'
  exact (w.stoppingTubeSetting hg hle mT q K' hK'.le).exists_isSmallFieldIndex_historyDensity
    (w.runFamily.isRunData _) _ _ le_rfl
    (ZeroCouplingSetting.WLConstruction.isStepNumbers_levelTubeSetting _) _

/-- **Core spaces and the remaining regular bound on the term of small fields**
([WL] `thm:densities`(ii)–(iii), `prop:large-field-weight`, Core `thm:inductive`(ii)–(iii),
`eq:theorem-two`). Not proved.

Fix the numbers of the spaces and the bound `B` before the construction. On each stopping
run one choice of shared data must work for every term with label `top`.

The missing step is to obtain a `StepFrame` for the WL run with these numbers and the
regularity and pair memberships at its backgrounds (upstream #95 and #96). At `Y = univ`,
use `StepFrame.exists_norm_secondPartIn_le` and `StepFrame.exists_norm_rPartIn_le`
in `CoreTerm.hasRemainingRegularBound_of_layer_sums`. Only the last layer contributes
on a top label. The counterterm costs at most `3 (a₀v)² ∑ j, |βᶜ_j|` per last-layer
site by `CoreTerm.norm_remainingRegularParts_le`. The construction already assumes
`|βᶜ_{k+1}| ≤ C₉ C_δ Eᶜ_{k+1}` on the tube histories `H_k` in
`ConstructionConstants.IsCollectedCoeff.abs_le` ([WL] proof of `prop:coefficients`(i)).
`IsHistoryDensities.βc_eq` identifies the coefficients. It remains to check membership
of the run's history in each `H_k` using `isHistory_levelTubeSetting` and `Tube.IsHistory.mono`,
then sum the bounds uniformly in `n`. For `κ₀ > 8`, `StepFrame.IsFor.cell_le`
bounds the scale sum `∑_{j=1}^n ĝ_j⁻² (E^c_j + ϱ_j)` by `cellConst` uniformly in `n`.

The run data are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆ > 0`
(`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`; Core `def:step-regions`(vi), `eq:a-star`), in
the order of `ForallFixedNumbersBeyond`.  The numbers of the spaces are not expected to depend on
them, but the range of `γ` is: the frame has the bound `4 C_W / K_m ≤ 1` of `lem:mean-admissible`,
and its couplings are small in terms of `K_m`. -/
theorem exists_eventually_hasCoreNumbers_and_hasRemainingRegularBound_of_hasDensities :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good ∧ ∃ βd Br : ℝ, βd ≤ P₀.βb ∧
        ∃ B : ℝ, 0 ≤ B ∧
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ w.HasDensities K ∧ w.HasFixedNumbers p) fun w ↦
            w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
              ∃ (𝒮 : DensitySpaces N S.cubeSystem) (D : DensityCouplings N S.cubeSystem),
                𝒮.HasCoreNumbers S.ref P₀ βd Br eMc ∧ w.IsRunDensities K S 𝔇 𝒮 x D ∧
                  ∀ i, ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn →
                    ((S.historyDensity 𝔇 β x n hn).term i).HasRemainingRegularBound 𝔇.c D B := by
  have _ :=
    @ZeroCouplingSetting.WLConstruction.HasDensities.forallStoppingRuns_exists_isRunDensities
  have _ := @TermAction.rPartIn_univ.{0}
  have _ := @TermAction.secondRegularPart_eq_secondPartIn_univ_sub.{0}
  have _ := @CoreTerm.norm_remainingRegularParts_le
  have _ := @CoreTerm.hasRemainingRegularBound_of_layer_sums
  sorry

/-- **The densities of the stopping runs are densities with spaces of the Core with fixed
numbers** ([WL] `thm:densities`(ii), Core `def:density`).

Beyond a threshold of the constants there are good constants `P₀` of the derived configurations
and numbers `β_d ≤ β_b`, `B_r`, chosen before the construction, such that every density of a
stopping run is a density with spaces `DensitySpaces.core` with these numbers and the block size
`M_c = L^{eMc}` of the construction (`DensitySpaces.HasCoreNumbers`), and some shared data.
`WLConstruction.HasDensities` gives spaces of the Core on each tube setting
but leaves their numbers existential. Here we project the uniform choice from
`exists_eventually_hasCoreNumbers_and_hasRemainingRegularBound_of_hasDensities`, with its assumption
on the numbers `K_m` and `a_⋆` of the run data. -/
theorem exists_eventually_hasCoreNumbers_of_hasDensities :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good ∧ ∃ βd Br : ℝ, βd ≤ P₀.βb ∧
        P.ForallWLConstructionsBelow T C eMc O Hc
          (fun w ↦ w.HasDensities K ∧ w.HasFixedNumbers p) fun w ↦
          w.ForallStoppingRuns fun S 𝔇 _ x _ _ ↦
            ∃ (𝒮 : DensitySpaces N S.cubeSystem) (D : DensityCouplings N S.cubeSystem),
              𝒮.HasCoreNumbers S.ref P₀ βd Br eMc ∧ w.IsRunDensities K S 𝔇 𝒮 x D := by
  have := hsimple.neZero
  refine (exists_eventually_hasCoreNumbers_and_hasRemainingRegularBound_of_hasDensities
    G hsimple L).mono ?_
  rintro P T C eMc O Hc K p _ ⟨P₀, hP₀, βd, Br, hβ, _, _, hv⟩
  refine ⟨P₀, hP₀, βd, Br, hβ, hv.mono fun _ _ h ↦ h.mono ?_⟩
  rintro S 𝔇 β x n hn ⟨𝒮, D, h𝒮, hD, -⟩
  exact ⟨𝒮, D, h𝒮, hD⟩

/-- **The first family of Core `eq:theorem-two` at the stopping step** (Core `thm:inductive`(iii);
[WL] `thm:densities`(iii), `eq:balaban-theorem-two`).

Beyond a threshold of the constants, for all good constants `P₀` of the derived configurations and
numbers `β_d ≤ β_b`, `B_r`, there are `E ≥ 0` and `b > 0`, uniform in `q`, `K`, the ensemble and the
history, such that for all spaces of the Core with these numbers (`DensitySpaces.HasCoreNumbers`)
and all shared data with which the densities of a stopping run are densities, every term of
`ϱ_{K'}` has the bound `CoreTerm.HasRegularValues` with `E₁(b) = E`. This is
`exists_eventually_hasRegularValues` at the stopping runs, with `b = β_d` and `E = E₁(β_d)`. -/
theorem exists_eventually_hasRegularValues_stoppingRuns :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good → ∀ βd Br : ℝ, βd ≤ P₀.βb →
        ∃ E b : ℝ, 0 ≤ E ∧ 0 < b ∧
          P.ForallWLConstructionsBelow T C eMc O Hc (·.HasDensities K) fun w ↦
            w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
              ∀ (𝒮 : DensitySpaces N S.cubeSystem) (D : DensityCouplings N S.cubeSystem),
                𝒮.HasCoreNumbers S.ref P₀ βd Br eMc → w.IsRunDensities K S 𝔇 𝒮 x D →
                  ∀ i, ((S.historyDensity 𝔇 β x n hn).term i).HasRegularValues 𝔇.c D E b := by
  have := hsimple.neZero
  refine (exists_eventually_hasRegularValues G hsimple L).mono ?_
  intro P T C eMc O Hc K _ h P₀ hP₀ βd Br hβ
  rcases lt_or_ge 0 βd with hβd | hβd
  · obtain ⟨E₁, hE₁, hw⟩ := h P₀ hP₀ βd Br hβ
    refine ⟨E₁ βd, βd, hE₁ βd, hβd,
      (hw.mono_left fun w hd ↦ hd.isConstructionConstants).mono fun w _ hreg ↦ ?_⟩
    intro mT q hmq g hg hle A hA K' hK' 𝒮 D ⟨Pp, derivedOver, relicFamilies, hnum, h𝒮⟩ hD i
    have hk : K' - w.rg.stoppingIndex g q + w.rg.stoppingIndex g q ≤ K' := by omega
    subst h𝒮
    exact hreg _ (ParameterConstants.admits_levelTubeSetting (w.stoppingIndex_eq ▸ hk) hmq) Pp
      derivedOver relicFamilies hnum _ _ _
      (ZeroCouplingSetting.WLConstruction.isHistory_levelTubeSetting (hle := hle) hk) D hD _ _ i
      βd ⟨hβd, le_rfl⟩
  · refine ⟨0, 1, le_rfl, one_pos, .of_forall fun w _ ↦ .of_forall ?_⟩
    rintro S 𝔇 β x n hn 𝒮 D ⟨Pp, -, -, hnum, -⟩
    exact absurd (hnum.βd_eq ▸ Pp.βd_pos) hβd.not_gt

/-- **The rest of Core `eq:theorem-two` on the term of small fields, summed over the scales**
(Core `thm:inductive`(iii), the second and third clauses of `eq:theorem-two`; [WL] the proof of
`prop:large-field-weight`, `C_𝓔 = E₁(½β_d) C_𝖤`).

Beyond a threshold of the constants, for all good constants `P₀` and numbers `β_d ≤ β_b`, `B_r`,
there is `B ≥ 0`, uniform in `q`, `K`, the ensemble and the history, such that for all spaces of
the Core with these numbers and all shared data with which the densities of a stopping run are
densities, every term of `ϱ_{K'}` with the label `top` has `CoreTerm.HasRemainingRegularBound` with
`B`. This bounds the norm of the sum of the second family with its counterterm and the
`𝐑`-part by `B N⁴` on the full torus.

The step allows a free increment of the second family (`Density.IsStepFamilies.add_ofPolymer`).
Every term of the run has weight one. At each background with nonzero test function the
integrand therefore determines the sum of the two regular families.
The first-family bounds for the two choices of shared data then transfer the estimate
from the witnesses of
`exists_eventually_hasCoreNumbers_and_hasRemainingRegularBound_of_hasDensities`, whose assumption on
the numbers `K_m` and `a_⋆` of the run data it has. -/
theorem exists_eventually_hasRemainingRegularBound_of_hasDensities :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good → ∀ βd Br : ℝ, βd ≤ P₀.βb →
        ∃ B : ℝ, 0 ≤ B ∧
          P.ForallWLConstructionsBelow T C eMc O Hc
            (fun w ↦ w.HasDensities K ∧ w.HasFixedNumbers p) fun w ↦
            w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
              ∀ (𝒮 : DensitySpaces N S.cubeSystem) (D : DensityCouplings N S.cubeSystem),
                𝒮.HasCoreNumbers S.ref P₀ βd Br eMc → w.IsRunDensities K S 𝔇 𝒮 x D →
                  ∀ i, ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn →
                    ((S.historyDensity 𝔇 β x n hn).term i).HasRemainingRegularBound 𝔇.c D B := by
  have := hsimple.neZero
  refine ((exists_eventually_hasCoreNumbers_and_hasRemainingRegularBound_of_hasDensities
    G hsimple L).and (exists_eventually_hasRegularValues_stoppingRuns G hsimple L
      ).forallFixedNumbersBeyond).mono ?_
  rintro P T C eMc O Hc K p _ ⟨hcore, hfirst⟩ P₀ hP₀ βd Br hβ
  obtain ⟨P₁, hP₁, d, r, hd, B₀, hB₀, hcore⟩ := hcore
  -- The two choices of spaces may have different numbers.
  obtain ⟨E₀, b₀, hE₀, hb₀, hv₀⟩ := hfirst P₁ hP₁ d r hd
  obtain ⟨E, b, hE, hb, hv⟩ := hfirst P₀ hP₀ βd Br hβ
  refine ⟨B₀ + E₀ * (1 - (L : ℝ) ^ (-b₀))⁻¹ + E * (1 - (L : ℝ) ^ (-b))⁻¹, ?_,
    (hcore.and ((hv₀.and hv).mono_left fun _ ↦ And.left)).mono ?_⟩
  · have hq {p : ℝ} (hp : 0 < p) : 0 ≤ (1 - (L : ℝ) ^ (-p))⁻¹ :=
      inv_nonneg.mpr (sub_nonneg.mpr
        (Real.rpow_lt_one_of_one_lt_of_neg C.one_lt_cast_L (neg_lt_zero.mpr hp)).le)
    exact add_nonneg (add_nonneg hB₀ (mul_nonneg hE₀ (hq hb₀))) (mul_nonneg hE (hq hb))
  rintro w _ ⟨hcore, hv₀, hv⟩ mT q hmq g hg hle A hA k hk
  obtain ⟨⟨𝒮₀, D₀, h𝒮₀, hD₀, hr⟩, hv₀, hv⟩ :=
    (hcore.and (hv₀.and hv)) mT q hmq g hg hle A hA k hk
  intro 𝒮 D h𝒮 hD i htop
  let S := w.stoppingTubeSetting hg hle mT q k hk.le
  have hρ := hD.isHistoryDensities.isDensity S.k le_rfl
  have hρ₀ := hD₀.isHistoryDensities.isDensity S.k le_rfl
  refine CoreTerm.hasRemainingRegularBound_of_regularPart_eq
    (Label.noLargeFields_iff_eq_top.mpr htop) (hρ.term i).cutoff (hr i htop)
    (hv 𝒮 D h𝒮 hD i) (hv₀ 𝒮₀ D₀ h𝒮₀ hD₀ i) hE hb hE₀ hb₀ ?_
  intro y hy hχ
  have he := hD.isHistoryDensities.coupling_eq.trans hD₀.isHistoryDensities.coupling_eq.symm
  refine (hρ.term i).regularPart_eq_of_ne_zero (hρ₀.term i) hρ.real hρ₀.real
    (fun j _ ↦ congrFun he j) hy (mul_ne_zero ?_ hχ)
  have hw := S.weight_term_historyDensity (w.runFamily.runData S)
    (w.flowCoeff hg hle k) (w.rg.invSq k g) le_rfl i
  exact (congrArg (fun f ↦ (f y : ℝ)) hw).trans_ne (one_ne_zero : (1 : ℝ) ≠ 0)

/-- **The trivial index and the values of its regular terms at the stopping step** ([WL]
`thm:densities`, proof of `prop:large-field-weight`, Core `lem:numbers-form`,
`eq:theorem-two`). Beyond a threshold of the constants there are `E ≥ 0`, `b > 0` and `B ≥ 0`,
uniform in `q`, `K`, the ensemble and the history, such that every density `ϱ_{K'}` of a stopping
run, with spaces and shared data with which the densities of the run are densities, has a term of
small fields with the two bounds of `eq:theorem-two`.

The spaces and shared data are those of `exists_eventually_hasCoreNumbers_of_hasDensities`, the
term is that of `exists_eventually_isSmallFieldIndex_of_hasDensities`, and the bounds are
`exists_eventually_hasRegularValues_stoppingRuns` and
`exists_eventually_hasRemainingRegularBound_of_hasDensities` at the numbers of those spaces.
The numbers `K_m` and `a_⋆` of the run data are assumed as there. -/
theorem exists_eventually_hasTrivialTermValues_of_hasDensities (hΛ : 2 ≤ Λstar) (hOdd : Odd L)
    (hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ E b B : ℝ, 0 ≤ E ∧ 0 < b ∧ 0 ≤ B ∧
        P.ForallWLConstructionsBelow T C eMc O Hc
          (fun w ↦ w.HasDensities K ∧ w.HasFixedNumbers p) (fun w ↦
          w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
            ∃ (𝒮 : DensitySpaces N S.cubeSystem) (D : DensityCouplings N S.cubeSystem),
              S.IsHistoryDensities 𝔇 𝒮 K.refCoeff (S.cubeSystem.size / 2)
                (P.historyStepBeta (w.PC.tubeThreshold S.tube S.K)) (w.βc S.K S.tube.gbar) x D ∧
              (S.historyDensity 𝔇 β x n hn).HasTrivialTermValues
                (S.historyMarks 𝔇 β x n hn) 𝔇.c D E b B) := by
  have := hsimple.neZero
  refine (((exists_eventually_isSmallFieldIndex_of_hasDensities G hsimple Λstar L hΛ hOdd hL).and
    (exists_eventually_hasRegularValues_stoppingRuns G hsimple L)).forallFixedNumbersBeyond.and
    ((exists_eventually_hasCoreNumbers_of_hasDensities G hsimple L).and
      (exists_eventually_hasRemainingRegularBound_of_hasDensities G hsimple L))).mono ?_
  rintro P T C eMc O Hc K p _ ⟨⟨hi, hv⟩, ⟨P₀, hP₀, βd, Br, hβ, h𝒮⟩, hr⟩
  obtain ⟨E, b, hE, hb, hv⟩ := hv P₀ hP₀ βd Br hβ
  obtain ⟨B, hB, hr⟩ := hr P₀ hP₀ βd Br hβ
  refine ⟨E, b, B, hE, hb, hB, (((hi.and hv).mono_left fun _ ↦ And.left).and (h𝒮.and hr)).mono
    fun w _ ⟨⟨hi, hv⟩, h𝒮, hr⟩ ↦ ((hi.and hv).and (h𝒮.and hr)).mono ?_⟩
  rintro S 𝔇 β x n hn ⟨⟨⟨i, hi⟩, hv⟩, ⟨𝒮, D, h𝒮, hD⟩, hr⟩
  exact ⟨𝒮, D, hD.isHistoryDensities, i, hi, hv 𝒮 D h𝒮 hD i, hr 𝒮 D h𝒮 hD i hi.label_eq_top⟩

end CoreLean.WilsonLoop
