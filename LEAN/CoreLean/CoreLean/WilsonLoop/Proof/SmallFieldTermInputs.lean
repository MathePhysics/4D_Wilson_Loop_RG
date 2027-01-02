module

public import CoreLean.WilsonLoop.Proof.ConstructionEstimates
public import CoreLean.WilsonLoop.Proof.CoreRunSmallFieldTerm
public import CoreLean.WilsonLoop.Proof.DensityTermRegularPart
public import CoreLean.WilsonLoop.Proof.SmallFieldTermRun
public import CoreLean.WilsonLoop.Proof.StoppingRuns
public import CoreLean.WilsonLoop.Proof.TrivialTermLowerBound
public import CoreLean.WilsonLoop.Proof.TubeSmallness
import CoreLean.WilsonLoop.Proof.CoreRunRegularValues
import CoreLean.WilsonLoop.Proof.RemainingRegularParts

/-!
# The small-field term of a stopping run — [WL] `prop:large-field-weight`

The lower bound of the mass of `ℓ₀` (`Proof/TrivialTermLowerBound.lean`,
`Proof/LargeFieldMass.lean`) reads three facts about the density `ϱ_{K'}` of a stopping run: a term
with the trivial index, the label `top` and the weight one where its test passes (Core
`lem:numbers-form`), and the two halves of Core `eq:theorem-two` on it, the first family and the
rest. Core `eq:theorem-two` is a statement about the densities of Core `thm:inductive`, so the three
are stated for every Core run of a stopping run (`ZeroCouplingSetting.WLConstruction.IsCoreRun`).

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
* `exists_eventually_isSmallFieldIndex_of_hasDensities`: that term at the stopping step, for the
  construction's own run.
* `ParameterConstants.TubeSetting.IsHistoryCoreRun.exists_isSmallFieldIndex` and
  `ZeroCouplingSetting.WLConstruction.forallStoppingRuns_exists_isSmallFieldIndex`: a Core run has a
  term of small fields, from its joint laws with the history.
* `ParameterConstants.TubeSetting.IsHistoryCoreRun.hasCoreNumbers`: the spaces of a Core run are
  those of the Core with the numbers fixed before `γ`.
* `exists_eventually_hasRegularValues_stoppingRuns`: the first family of Core `eq:theorem-two` on
  every term of `ϱ_{K'}`; from
  `exists_eventually_hasRegularValues_and_firstRegularCost_of_isHistoryCoreRun`.
* `exists_eventually_hasRemainingRegularBound_of_hasDensities`: the rest of Core `eq:theorem-two` on
  the terms with the label `top`, summed over the scales.  Not proved.
* `exists_eventually_hasTrivialTermValues_of_hasDensities`: the three together.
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

namespace ParameterConstants.TubeSetting.IsHistoryCoreRun

variable {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ} {PC : ParameterConstants L}
  {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G} {K : DensityConstructionConstants}
  {F : CoreRunNumbers G L} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {R : S.HistoryRun G}

/-- **The spaces of a Core run are those of the Core with the numbers `F`** and the block size of
the run data (Core `def:density`, `def:pair-space`; [WL] `thm:densities`(ii)).  With
`IsHistoryCoreRun.isDensity`, every density of the run is a density with these spaces. -/
theorem hasCoreNumbers (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) :
    R.Φ.Sp.HasCoreNumbers S.ref F.P₀ F.βd F.Br 𝔇.c.eMc :=
  ⟨R.Φ.Pd, R.Φ.Sp.derivedOver, R.Φ.Sp.relicFamilies, h.hasNumbers, h.spaces_eq⟩

/-- Half the coupling is at most the threshold of the tests of a Core run ([WL]
`lem:tube-couplings`(i)): the run has the tests of the run data, whose thresholds are those of the
tube. -/
theorem half_coupling_le (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) (hR : S.IsRunData 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) (hA : 1 ≤ PC.A₀) {n : ℕ} (hn : n ≤ S.k) :
    ENNReal.ofReal ((S.parameterSystem x).coupling n / 2) ≤ R.Φ.c.ε n := by
  have he : R.Φ.c.ε = 𝔇.c.ε := congrArg (fun H ↦ H.ε) h.hasNumbersOf.historyNumbers_eq
  rw [he, hR.ε_eq]
  exact ENNReal.ofReal_le_ofReal (half_coupling_le_ε hx hA hn)

/-- **A Core run has a term of small fields at every order** (Core `lem:numbers-form`; [WL] the
proof of `prop:large-field-weight`): the term of the trivial index comes from the joint laws
(`HasJointLaws.hasTrivialTopTerm`), and the terms of the Core have the weight one. -/
theorem exists_isSmallFieldIndex [ConnectedSpace G.carrier]
    (h : S.IsHistoryCoreRun 𝔇 K F β₁ βc x R) (hR : S.IsRunData 𝔇) (hop : S.IsOperationNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j) :
    ∃ i, Density.TermMarks.IsSmallFieldIndex (R.density n hn).index R.Φ.c i :=
  (h.hasJointLaws.hasTrivialTopTerm hR hop hx hn hnum).exists_isSmallFieldIndex
    (R.isConstructed n hn).isStepDensity.weight_one _

end ParameterConstants.TubeSetting.IsHistoryCoreRun

/-- **Every Core run of a stopping run has a term of small fields** ([WL] `thm:densities`, the proof
of `prop:large-field-weight`; Core `lem:numbers-form`), for every construction. -/
theorem ZeroCouplingSetting.WLConstruction.forallStoppingRuns_exists_isSmallFieldIndex
    {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] [ConnectedSpace G.carrier] {L : ℕ}
    [NeZero L] {P : ZeroCouplingSetting G L} {T : TermConstants} (w : P.WLConstruction T)
    (K : DensityConstructionConstants) (F : CoreRunNumbers G L) :
    w.ForallStoppingRuns fun S _ _ x n hn ↦ ∀ R : S.HistoryRun G, w.IsCoreRun K F S x R →
      ∃ i, Density.TermMarks.IsSmallFieldIndex (R.density n hn).index R.Φ.c i := by
  intro mT q hmq g hg hle _ _ K' hK' R hR
  have hk : K' - w.rg.stoppingIndex g q + w.rg.stoppingIndex g q ≤ K' := by omega
  exact ParameterConstants.TubeSetting.IsHistoryCoreRun.exists_isSmallFieldIndex hR
    (w.runFamily.isRunData _) (isOperationNumbers_levelTubeSetting hk hmq)
    (isHistory_levelTubeSetting hk) le_rfl (isStepNumbers_levelTubeSetting hk)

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
every choice of the constants: the hypotheses `HasDensities K F`, `2 ≤ Λ_*`, `L` odd and
`L ≥ L₀(Λ_*)` are not used (nor is the connectedness of the group).  For the Core runs, which have
the values of `eq:theorem-two`, it is
`ZeroCouplingSetting.WLConstruction.forallStoppingRuns_exists_isSmallFieldIndex`. -/
theorem exists_eventually_isSmallFieldIndex_of_hasDensities (_hΛ : 2 ≤ Λstar) (_hOdd : Odd L)
    (_hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      P.ForallWLConstructionsBelow T C eMc O Hc (fun w ↦ ∃ F, w.HasDensities K F) fun w ↦
        w.ForallStoppingRuns fun S 𝔇 β x n hn ↦
          ∃ i, (S.historyMarks 𝔇 β x n hn).IsSmallFieldIndex 𝔇.c i := by
  have := hsimple.neZero
  refine ForallWLConstantsBeyond.of_forall fun P T C eMc O Hc K _ ↦
    ZeroCouplingSetting.ForallWLConstructionsBelow.of_forall fun w _ ↦ ?_
  intro mT q _ g hg hle _ _ K' hK'
  exact (w.stoppingTubeSetting hg hle mT q K' hK'.le).exists_isSmallFieldIndex_historyDensity
    (w.runFamily.isRunData _) _ _ le_rfl
    (ZeroCouplingSetting.WLConstruction.isStepNumbers_levelTubeSetting _) _

/-- **The first family of Core `eq:theorem-two` at the stopping step** (Core `thm:inductive`(iii);
[WL] `thm:densities`(iii), `eq:balaban-theorem-two`).

Beyond a threshold of the constants, for all good constants `P₀` of the derived configurations and
numbers `β_d ≤ β_b`, `B_r`, there are `E ≥ 0` and `b > 0`, uniform in `q`, `K`, the ensemble and the
history, such that for all numbers `F` of the Core runs with these `P₀`, `β_d`, `B_r` every term of
the density `ϱ_{K'}` of every Core run of a stopping run has the bound `CoreTerm.HasRegularValues`
with `E₁(b) = E`.  This is
`exists_eventually_hasRegularValues_and_firstRegularCost_of_isHistoryCoreRun` at the stopping runs,
with `b = β_d` and `E = E₁(β_d)`. -/
theorem exists_eventually_hasRegularValues_stoppingRuns :
    haveI := hsimple.neZero
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      ∀ P₀ : DerivedConstants G.lieInput_of_compactSpace L, P₀.Good → ∀ βd Br : ℝ, βd ≤ P₀.βb →
        ∃ E b : ℝ, 0 ≤ E ∧ 0 < b ∧
          ∀ F : CoreRunNumbers G L, F.P₀ = P₀ → F.βd = βd → F.Br = Br →
          ∀ Q, P.ForallWLConstructionsBelow T C eMc O Hc Q fun w ↦
            w.ForallStoppingRuns fun S _ _ x n hn ↦
              ∀ R : S.HistoryRun G, w.IsCoreRun K F S x R →
                ∀ i, ((R.density n hn).density.term i).HasRegularValues R.Φ.c
                  (R.density n hn).density.couplings E b := by
  have := hsimple.neZero
  refine (exists_eventually_hasRegularValues_and_firstRegularCost_of_isHistoryCoreRun G hsimple
    L).mono ?_
  intro P T C eMc O Hc K _ h P₀ hP₀ βd Br hβ
  rcases lt_or_ge 0 βd with hβd | hβd
  · obtain ⟨_, E₁, _, hE₁, hw⟩ := h P₀ hP₀ βd Br hβ
    refine ⟨E₁ βd, βd, zero_le_one.trans (hE₁ βd), hβd, fun F h₁ h₂ h₃ Q ↦
      (hw F h₁ h₂ h₃ Q).mono fun w _ hreg ↦ ?_⟩
    intro mT q hmq g hg hle _ _ K' hK' R hR i
    have hk : K' - w.rg.stoppingIndex g q + w.rg.stoppingIndex g q ≤ K' := by omega
    exact (hreg _ (ParameterConstants.admits_levelTubeSetting (w.stoppingIndex_eq ▸ hk) hmq) hR _ _
      i βd ⟨hβd, h₂.ge⟩).2.1
  · refine ⟨0, 1, le_rfl, one_pos, fun F _ h₂ _ Q ↦ .of_forall fun w _ ↦ .of_forall ?_⟩
    intro S _ _ x n hn R hR
    exact absurd (hR.hasNumbers.βd_eq ▸ R.Φ.Pd.βd_pos) (h₂.trans_le hβd).not_gt

/-- **The rest of Core `eq:theorem-two` on the term of small fields, summed over the scales**
(Core `thm:inductive`(iii), the second and third clauses of `eq:theorem-two`; [WL]
`thm:densities`(ii)–(iii), the proof of `prop:large-field-weight`, `C_𝓔 = E₁(½β_d) C_𝖤`).
Not proved.

Beyond a threshold of the constants there is `B ≥ 0`, uniform in `q`, `K`, the ensemble and the
history, such that for every Core run of a stopping run with the numbers `p.core` every term of
`ϱ_{K'}` with the label `top` has `CoreTerm.HasRemainingRegularBound` with `B`, for the constants of
the run's frame and the couplings of its density.  This bounds the norm of the sum of the second
family with its counterterm and the `𝐑`-part by `B N⁴` on the full torus.

*The expected proof.*  The run has its frame `R.Φ`, whose pairs have the numbers `p.core`
(`IsHistoryCoreRun.hasCoreNumbers`).  The missing step is the regularity and the memberships in the
spaces of pairs at the backgrounds of the terms (upstream #95 and #96).  At `Y = univ`, use
`StepFrame.exists_norm_secondPartIn_le` and `StepFrame.exists_norm_rPartIn_le` in
`CoreTerm.hasRemainingRegularBound_of_layer_sums`.  Only the last layer contributes on a top label.
The counterterm costs at most `3 (a₀v)² ∑ j, |βᶜ_j|` per last-layer site by
`CoreTerm.norm_remainingRegularParts_le`.  The construction assumes `|βᶜ_{k+1}| ≤ C₉ C_δ Eᶜ_{k+1}`
on the tube histories in `ConstructionConstants.IsCollectedCoeff.abs_le` ([WL] proof of
`prop:coefficients`(i)); `IsHistoryCoreRun.density_β_succ` and
`IsHistoryCoreRun.density_couplings_eqUpTo` identify the coefficients at every lower scale.  For
`κ₀ > 8`, `StepFrame.IsFor.cell_le` bounds the scale sum `∑_{j=1}^n ĝ_j⁻² (E^c_j + ϱ_j)` by
`cellConst` uniformly in `n`.

*The cut-offs.*  Core `cor:totals` applies `thm:inductive`(iii) with the cut-off `φ_j` of the term
restricted to `(Λ_j^{∼-1})^∼`, and pays the rest of the counterterm by the cells of the layer `j`.
The bound is asked here of the sums as the terms have them.

The run data are assumed to have the numbers `K_m`, beyond a bound, and `a_⋆`, `s`, `M₀ > 0`
(`ZeroCouplingSetting.WLConstruction.HasFixedNumbers`; Core `def:step-regions`(vi), `eq:a-star`,
`sec:constants`), in the order of `ForallFixedNumbersBeyond`.  The numbers of the spaces do not
depend on them, but the range of `γ` does: the frame has the bound `4 C_W / K_m ≤ 1` of
`lem:mean-admissible`, and its couplings are small in terms of `K_m`. -/
theorem exists_eventually_hasRemainingRegularBound_of_hasDensities :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ B : ℝ, 0 ≤ B ∧
        P.ForallWLConstructionsBelow T C eMc O Hc
          (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p) fun w ↦
          w.ForallStoppingRuns fun S _ _ x n hn ↦
            ∀ R : S.HistoryRun G, w.IsCoreRun K p.core S x R →
              ∀ i, ((R.density n hn).density.term i).label = Label.top S.cubeSystem n hn →
                ((R.density n hn).density.term i).HasRemainingRegularBound R.Φ.c
                  (R.density n hn).density.couplings B := by
  have _ := @ParameterConstants.TubeSetting.IsHistoryCoreRun.hasCoreNumbers
  have _ := @ParameterConstants.TubeSetting.IsHistoryCoreRun.density_couplings_eqUpTo
  have _ := @TermAction.rPartIn_univ.{0}
  have _ := @TermAction.secondRegularPart_eq_secondPartIn_univ_sub.{0}
  have _ := @CoreTerm.norm_remainingRegularParts_le
  have _ := @CoreTerm.hasRemainingRegularBound_of_layer_sums
  sorry

/-- **The trivial index and the values of its regular terms at the stopping step** ([WL]
`thm:densities`, proof of `prop:large-field-weight`, Core `lem:numbers-form`,
`eq:theorem-two`). Beyond a threshold of the constants there are `E ≥ 0`, `b > 0` and `B ≥ 0`,
uniform in `q`, `K`, the ensemble and the history, such that the density `ϱ_{K'}` of every Core run
of a stopping run has a term of small fields with the two bounds of `eq:theorem-two`.

The term is that of `ZeroCouplingSetting.WLConstruction.forallStoppingRuns_exists_isSmallFieldIndex`
and the bounds are `exists_eventually_hasRegularValues_stoppingRuns` and
`exists_eventually_hasRemainingRegularBound_of_hasDensities`, the last of which is not proved.
The numbers `K_m`, `a_⋆`, `s` and `M₀` of the run data are assumed as there.  The conditions on
`Λ_*` and `L` are not used. -/
theorem exists_eventually_hasTrivialTermValues_of_hasDensities (_hΛ : 2 ≤ Λstar) (_hOdd : Odd L)
    (_hL : blockingThreshold Λstar ≤ L) :
    haveI := hsimple.neZero
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      ∃ E b B : ℝ, 0 ≤ E ∧ 0 < b ∧ 0 ≤ B ∧
        P.ForallWLConstructionsBelow T C eMc O Hc
          (fun w ↦ w.HasDensities K p.core ∧ w.HasFixedNumbers p) fun w ↦
          w.ForallStoppingRuns fun S _ _ x n hn ↦
            ∀ R : S.HistoryRun G, w.IsCoreRun K p.core S x R →
              (R.density n hn).density.HasTrivialTermValues (R.density n hn).index R.Φ.c
                (R.density n hn).density.couplings E b B := by
  have := hsimple.neZero
  refine ((exists_eventually_hasRegularValues_stoppingRuns G hsimple L).forallFixedNumbersBeyond.and
    (exists_eventually_hasRemainingRegularBound_of_hasDensities G hsimple L)).mono ?_
  rintro P T C eMc O Hc K p _ ⟨hv, B, hB, hr⟩
  obtain ⟨E, b, hE, hb, hv⟩ := hv p.core.P₀ p.core.good p.core.βd p.core.Br p.core.βd_le
  refine ⟨E, b, B, hE, hb, hB, ((hv p.core rfl rfl rfl _).and hr).mono fun w _ ⟨hv, hr⟩ ↦
    ((w.forallStoppingRuns_exists_isSmallFieldIndex K p.core).and (hv.and hr)).mono ?_⟩
  rintro S 𝔇 β x n hn ⟨hi, hv, hr⟩ R hR
  obtain ⟨i, hi⟩ := hi R hR
  exact ⟨i, hi, hv R hR i, hr R hR i hi.label_eq_top⟩

end CoreLean.WilsonLoop
