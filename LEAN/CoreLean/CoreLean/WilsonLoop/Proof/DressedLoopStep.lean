module

public import CoreLean.WilsonLoop.Proof.DressedLoopStepInputs
public import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsGroups
public import CoreLean.WilsonLoop.Proof.DressedLoopStepInputsTwoRuns
import CoreLean.WilsonLoop.Core.ChangeOfBaseCurrent

public import CoreLean.WilsonLoop.Proof.InductiveStepData
public import CoreLean.WilsonLoop.Proof.EndpointInduction
public import CoreLean.WilsonLoop.Proof.SizedInductiveStep
import CoreLean.WilsonLoop.Proof.InductiveStepNumbers
import CoreLean.WilsonLoop.Core.GaugeFixingDefect
import CoreLean.WilsonLoop.Core.ThreeKernelShell
import CoreLean.WilsonLoop.Proof.MarkedRootedSum

/-!
# The inductive step of the dressed loops — [WL] `thm:inductive-step`, `cor:dressed-every-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:inductive-class`)
carries the dressed loops of an ensemble from the step `n` to the step `n + 1` of the run
(`thm:inductive-step`), and by induction from the step `0` to every step
(`cor:dressed-every-step`).  The proof reads, at the step `n`, more than the clauses of
`def:dressed-loop` at that step (the production clauses of every earlier step, the holomorphy on
the domains of the production), and builds the dressed loop of a new term from those of the old
terms; the induction is therefore made in the strong class (`Proof/FullyDressedRun.lean`), one new
term at a time (`ChainRunSetting.InductiveStepData`), and the class of [WL] at every step follows by
forgetting.

The setting and the data of the step are in `Proof/InductiveStepData.lean`.

## Main statements

* `ParameterConstants.TubeSetting.exists_isFullyDressedLoop_newLoop_beyond` gives the step
  at the densities of the construction. The numerical choices are proved in
  `exists_inductiveStepNumbers`. The open step is `exists_sizedEndpointRegrouping`.
* `ParameterConstants.TubeSetting.exists_isEnsembleFullyDressedAt_of_step` constructs fully
  dressed forms at every step. Forgetting gives `exists_isEnsembleDressedAt_of_step`
  ([WL] `cor:dressed-every-step`).

## Implementation notes

* The inputs to `exists_sizedEndpointRegrouping` are grouped by source label in
  `Proof/DressedLoopStepInputs.lean`, `Proof/DressedLoopStepInputsGroups.lean` and
  `Proof/DressedLoopStepInputsTwoRuns.lean`. Add new `have _ := @…` lines to those groups.

* **The normalisation crosses the operation.**  The step factor `κ_{n+1}(C, χ)` of the
  construction has a part of the step and a part of the `𝐑`-operation of the step `n + 1`
  ([WL] `def:step-factor`, `prop:r-flat-part`; `StepCoefficients.stepMass`), while the factor which
  the operation carries is a mean of the factor of the step (`Density.rCoreMeanFactorOn`), so that
  it carries scalars through.  The dressed loops of `F_{n+1} T ϱ^h_n` before the operation have the
  normalisation of the step alone, which the step factors of a general RG construction do not
  determine; the bounds before the operation are
  `ParameterConstants.TubeSetting.runBoundsBeforeOperation`.
* **The normalisation is recovered.**  The inductive step is stated with the step factors
  recovered from the words of the run, for RG constructions whose step factors are those; see the
  docstring of `ParameterConstants.TubeSetting.exists_isFullyDressedLoop_newLoop`.

## References

* [WL] `thm:inductive-step`, `cor:dressed-every-step`, `eq:carried-step`, `def:step-factor`,
  `eq:recover-step`, `sec:normalisation`, `prop:r-flat-part`, `sec:large-field-step`,
  `sec:assembly`.
* Supplement `S-prop:ensemble-operation`, `S-prop:operation-groups`.
-/

@[expose] public section

open Finset Filter

open scoped NNReal Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.TubeSetting

variable {L : ℕ}

/-- Unrestricted endpoint step preserving the size comparison of [WL] `def:dressed-loop`(vii)
on terms without large-field regions. Stage zero alone goes beyond `thm:inductive-step`.
Neither densities nor numbers of the run are prescribed. This construction remains open
off the main path. -/
theorem exists_sizedEndpointOutput [NeZero L] [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀, MonotoneOn c (Set.Ici 0) ∧
      InductiveStepAt C P eMc O Hc Λstar (fun _ ↦ False) (fun _ ↦ False) c fun D ↦
        D.HasEndpointInputs ∧ D.ControlsOldSizes → D.HasSizedEndpointOutput := by
  sorry

/-- The unrestricted version of [WL] `thm:inductive-step` for the endpoint construction.
The block is arbitrary subject to stage zero, beyond the scope of `sec:assembly`. This
off-path assertion follows from the open `exists_sizedEndpointOutput` by constructing
old forms that control their production sizes on flat terms. -/
theorem exists_endpointOutput [NeZero L] [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (n : ℕ)
        (h : n + 1 ≤ Z.k) (D : Z.InductiveStepData Λstar γs (c E.repConst) q E n h),
        D.HasEndpointInputs → D.HasEndpointOutput := by
  obtain ⟨c, hmono, γs, hs⟩ := exists_sizedEndpointOutput C hC P eMc O Hc Λstar hΛ hL
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hs] with γ hs hγ Z q E n h D _
  exact D.hasEndpointOutput_of_sizedStep
    (hs hγ Z (fun _ hf ↦ hf.elim) q E)

/-- **The unrestricted step.** Stage zero alone goes beyond [WL] `thm:inductive-step`.
For example, `m = 2` gives no chain run. Stage 3 of `app:conditions` chooses the block after
the word rate. The proof uses `InductiveStepData.exists_newForm_of_endpoint` to reduce the
unrestricted step to `exists_endpointOutput`. `boundAndLimit` uses
`exists_isFullyDressedLoop_newLoop_beyond` and no longer depends on this assertion.

Here the block is arbitrary. For the constants `C` chosen before `γ` whose exponents satisfy
stage 0 of [WL] `app:constants` (`ConstructionExponents.IsStageZero`), and every `Λ_* ≥ 2` with
`L ≥ L₀(Λ_*)`, there are a positive nonincreasing bound `γ_♯(c)` on the coupling `γ_q` of the
stopping scale and constants of the class as a nondecreasing function of `c_𝒞`, such that for all
small `γ`, for every chain run `Z` of the constants `C` at `γ`, every level `q`, every ensemble `𝒞`
on `𝕋_q`, every step `n + 1 ≤ k` and all data of the inductive step at a new term
(`ChainRunSetting.InductiveStepData`: an RG construction in the setting of the inductive step whose
step factors are those recovered from the run, and forms of the step `n` in the strong class with
the carried loop as their values, whose regular groups are groups of such forms on terms without
large-field regions), the new term has a form in the strong class whose value is the loop carried
to it (`InductiveStepData.IsNewForm`; the loop is a dressed loop of the step `n + 1` in the strong
class, `IsNewForm.isFullyDressedLoop`), with the bounds of the run at every step and the
normalisation `κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)`: that of the step `n`, times the step factors
`κ_{n+1}(C_i, χ_i)` recovered from the words of the run
(`ParameterConstants.ChainRun.recoveredStepFactor`); and the regular groups of this form are
groups, with the same data, of such a form of the same step at a term without large-field regions
(`InductiveStepData.HasNewFlatRegularPart`, [WL] `prop:old-regions`(ii) at the step `n + 1`).
For the construction `D.rg` this is its normalisation `κ^{(n+1)}` at the step `n + 1`
(`ChainRunSetting.IsInductiveStepSetting.ensembleStepFactor_succ`), and the induction is
`exists_isEnsembleFullyDressedAt`; the class of [WL] at every step follows by forgetting
(`exists_isEnsembleDressedAt`), whose docstring discusses the quantifiers and the hypotheses.
The forms and their flat witnesses allow the whole interval of `def:dressed-loop`(i).

**The proof in [WL]** (`sec:inductive-class`), for a term of `𝐑 F_{n+1} T ϱ^h_n`:
1. the conditions on the constants for small `γ`, `γ_q` (`app:conditions`;
   `eventually_stepConditions_and_layerExpansion`: `eq:count-conditions` and
   `eq:expansion-condition`, the latter with its constant `β = 3/80` of the layer factors
   (`ExpansionConditionAt wlCascadeBeta`) and, in `StepConditions`, also with the Hölder exponent
   `β_d`, for large `κ₁` and then small `γ`; the conditions which read numbers of
   the Core not yet in Lean are listed in `Proof/InductiveStepConditions.lean`);
2. the step identity (`prop:step-identity`: the new factor is `⟨F⟩`) and its dependence on the
   outer variables through `σ_n` (`lem:outer-conditional`);
3. the expansion of the words (`lem:word-expansion`) and of the marked polymers
   (`prop:marked-polymers`), `eq:pre-grouping`;
4. the regrouping (`def:groups-of-step`, `prop:regrouping`), convergent by `thm:size-bound` on the
   term without large-field regions, by `prop:collar-size`, `prop:collar-count` at a new region,
   and by `prop:old-regions`(i) at the earlier regions;
5. the bound of the old sum `𝖤_n` (`lem:cross-wrapping`(iii)); it reads
   `‖Y_W‖_{(n)} ≤ ‖Y_W‖_{(j)} ≤ S_W`, a supremum over the whole space of the step, while the
   strong class bounds `S_W` by the supremum over `𝒟_W` only
   (`FullDressedLoopForm.IsFullyDressed.productionSup_add_le`). The internal family carries
   this extra bound on flat terms via `ControlsOldSizes`. Its preservation is assumed here,
   expected from `def:dressed-loop`(vii) and `lem:space-inclusion`(ii);
6. the split at the reference data and the resummation of the hard core into `Q_{n+1}`, `𝓔_{n+1}`
   and the step factor ([WL] §6: the exact factorisation, `thm:flat-part`): the new form;
7. the clauses of `def:dressed-loop` at the step `n + 1`, and those of the strong class: (i) from
   `lem:group-covering`, `lem:coarse-cubes`, `lem:root-bound`; (ii) from `prop:carried-real`,
   `prop:new-deviation`, `lem:cross-wrapping`, `prop:region-attached`, `prop:collar-groups`,
   `prop:old-regions`; (iii) from `lem:new-insertions`, `lem:space-inclusion`; (vii) from
   `lem:group-covering`, `cor:production-bound`, `prop:carried-sup`;
8. on a term with large-field regions the regular groups are groups of the term without them
   (`prop:interior-groups`, `prop:old-regions`(ii)).  [WL] proves `prop:old-regions`(ii) by
   induction on the step, reading it at the step `n`: the hypothesis gives each old form a flat
   witness, a fully dressed form on a term without large-field regions which contains its regular
   groups with the same insertions, flat values, coefficients `b_W` and sizes `S_W`
   (`InductiveStepData.hasEnsembleFlatRegularParts_oldForm`), and the conclusion asks the same of
   the new form at the step `n + 1`, the witness being a new form of the same step at a flat term
   (`InductiveStepData.withNewIndex`, which exists by `InductiveStepData.exists_noLargeFields`):
   the new form at the flat child of the old witness, by the steps 2–7 on that term;
9. at an `𝐑`-step the operation (Supplement `S-lem:letter-pieces`, `S-prop:ensemble-operation`,
   `S-lem:marked-seeds`, `S-prop:operation-groups`);
10. the normalisation: the step factor of 6 is the recovered one
   (`LoopFunctional.IsFlatFactorisation.recoveredStepFactor_eq`).

**The outer variables.**  The real configurations carry the outer variables of the term, and the
decrease of the real configurations of the new form (on the term without large-field regions) asks
the real points of the new term among those of the old forms.  On flat terms the recorded fields
vanish (`RunData.fluct_run_eq_zero_of_label_eq_top`), so this reduces to the decrease of the
backgrounds (`lem:background-averages`). On other terms the record may be nonzero. The
independence of regular insertions from outer fields ([WL] `prop:old-regions`(iii)) still
needs to be included in the strong class with the attached masses.

**The hypotheses against [WL].**  [WL] assumes the ensemble dressed at the step `n`; its proof reads
the production clauses of every step `j ≤ n` (`prop:carried-sup`, `prop:old-regions`,
`lem:cross-wrapping`(ii)), the holomorphy of the insertions on the domains `𝒟_W` of their
production and the vanishing of the deviation species at the reference data, which are the strong
class (`FullDressedLoopForm.IsFullyDressed`), and `prop:old-regions`(ii) at the step `n`, which is
the flat clause of step 8 (`TubeSetting.HasEnsembleFlatRegularParts`).
For the construction we use the endpoint `θ(W) = ν σ(W)/16` of `sec:assembly` on an internally
constructed family (`IsInductiveStepSetting.exists_sizedEndpointFamily`).

**The normalisation** ([WL] `def:step-factor`, `eq:recover-step`, `sec:normalisation`).
`def:step-factor` defines `κ_{n+1}(C, χ) = exp(Σ_v N_v(C) m_v + Σ_c z_{v_c,w_c})` with coefficients
per traversal and per corner which depend on neither the loop, the term nor the torus
(`StepCoefficients`), and the paragraph before `eq:recover-step` reads it off the words of the run
(`thm:flat-part`, `prop:r-flat-part`: the ratios of the words factorise with these coefficients,
`LoopFunctional.IsFlatFactorisation.recoveredStepFactor_eq`).  The statement names the recovered
factor, a number which the run determines, and quantifies no coefficients; it is no weaker for
that.  The recovered factor is a limit (`limUnder`, through `LoopFunctional.recoveredStepFactor`),
so a proof includes [WL]'s recovery claim: the limit converges, to the step factor of
`def:step-factor` (were the limit not to exist the statement would no longer be [WL]'s, not that it
would be false).  The step factors of `D.rg` are the recovered ones at every step
(`hasRunRecoveredStepFactorsAt`), which the step `n` reads: for a foreign normalisation `E_const`
would absorb the logarithm of a ratio which no hypothesis bounds within the budget of the step.

**The order of `C_𝐑` and `C^𝐑_cr`.** [WL] `app:constants` chooses the production constant
`C_𝐑` first, then `C^𝐑_cr ≥ 2 C_𝐑` for the cross groups in `eq:cross-bound`
(`lem:cross-wrapping`(i), `DressedRunConstants.CRcr`), then the remainder constants
`C^R_E`, `c^R_E`, `C^{𝐑×}_E`. Supplement `S-prop:operation-groups`(iv) makes `C_𝐑` depend
only on the construction, `Λ_*` and the input bounds of the class.

**Scope.** This outline requires the simultaneous choice below. Extending it to an arbitrary
block would require an independent estimate. -/
theorem exists_isFullyDressedLoop_newLoop [NeZero L] [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (n : ℕ)
        (h : n + 1 ≤ Z.k) (D : Z.InductiveStepData Λstar γs (c E.repConst) q E n h),
        ∃ F, D.IsNewForm F ∧ D.HasNewFlatRegularPart F := by
  obtain ⟨γs, c, hmono, hs⟩ := exists_endpointOutput C hC P eMc O Hc Λstar hΛ hL
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hs] with γ hs hγ Z q E n h D
  exact D.exists_newForm_of_endpoint (hs hγ Z q E)

/-- The remaining claim of [WL] `thm:inductive-step`, `sec:assembly`. At the reserve of
`app:constants`(b), choose one family with positive `C_ρ` at zero and one stopping bound
for regrouping, at all steps with the prescribed densities and numbers `K_m`, `a_⋆`, `s`, `M₀` of
the run (`RunData.HasFixedNumbers`), for `K_m` large. The threshold may depend on `K_m`, and the
family on all the fixed numbers (`ForallFixedNumbersBeyond`), including those of Core
`thm:inductive`. The construction keeps the endpoint choice on the
forms and their flat witnesses. Only on terms without large-field regions do we require the size
comparison of `def:dressed-loop`(vii), both for the selected old forms and for the new endpoint
form. Its persistence is expected from `lem:space-inclusion`(ii), as in `lem:cross-wrapping`(ii). On
a flat term the new form can be its own flat witness.

The two conclusions may use different forms. This asks for a form of the carried loop
on each raw term of the density, that is for each history. After an operation the source has
the form for the summed term, with the quotient `Ξ^𝒞 / Ξ` of
Supplement `S-prop:ensemble-operation`(ii) as its loop; the loop of a single history is not shown to
have one. The statement for the summed loops is `exists_summedLoopFor`. -/
theorem exists_sizedEndpointRegrouping [NeZero L] [ConnectedSpace G.carrier]
    (Λ : ℝ) (hΛ : 2 ≤ Λ) (hL : blockingThreshold Λ ≤ L) :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      ∃ T : InductiveThresholds Λ (1 / (1.2 * 10 ^ 6 * Λ)), 0 < T.amplitudeAt .rho 0 ∧
        InductiveStepAt C P e O H Λ (· = K) (· = p) (inductiveFamily C T)
          (fun D ↦ D.HasEndpointInputs ∧ D.ControlsOldSizes →
            D.HasEndpointRegrouping ∧ D.HasSizedEndpointOutput) := by
  -- The dressed loop at a new term — [WL] `thm:inductive-step`.
  have _ := @dressedLoopStepInputs_runs
  have _ := @dressedLoopStepInputs_groups
  have _ := @dressedLoopStepInputs_two_runs
  -- Supplement `prop:form-defect`, the gauge-fixing sources and the projection defect.
  have _ := @GaugeFixing.pairing_sub_pairing_eq_add.{0, 0, 0, 0}
  have _ := @GaugeFixing.lift_sub_eq_lift_sub_sub.{0, 0, 0}
  have _ := @GaugeFixing.residual_sub_map_residual_eq.{0, 0, 0, 0, 0}
  have _ := @GaugeFixing.data_sub_fst_eq.{0, 0, 0, 0, 0, 0}
  -- [WL] `prop:rooted-sums`(v). After summing the decorations, root the connected
  -- set at a component containing Δ₀ and mark a member meeting the polymer.
  have _ := @Cubes.rootedSumLE_component_member.{0}
  have _ := @StepGroup.nonempty_of_mem_groups.{0}
  have _ := @StepGroup.exists_insertionGroup.{0}
  -- In `def:groups-of-step` the head comes from a factor or an old occurrence.
  -- Each member interval or linked component piece covering that head starts there.
  have _ := @StepGroup.head_mem_pieceStarts.{0}
  have _ := @StepGroup.head_eq_of_mem_factor.{0}
  have _ := @StepGroup.exists_piece_head.{0}
  -- Compare the two runs at shared scales (Supplement `S-lem:matched-terms`).
  have _ := @Label.AgreeShifted.largeCubes_succ_of_one_le
  -- For [WL] `lem:infinite-volume`, use the frame's minimiser constants on the chain,
  -- then restrict the block bounds to the choices of `app:constants`.
  have _ := @ZeroCouplingSetting.eventually_ofFrame
  have _ := @ZeroCouplingSetting.exists_stepBeta_eq
  have _ := @ZeroCouplingSetting.exists_levelNormalisationStep
  have _ := @ZeroCouplingSetting.eventually_levelFluctuationStep_of_stepTheorem
  have _ := @ZeroCouplingSetting.blockRegime_neBot
  have _ := @ZeroCouplingSetting.wlRegime_eq_wlBlockRegime
  -- For all four cases in [WL] `sec:assembly`, take κ₁, C_𝐇 = LP.fieldConst κ₁ and M ≥ M_*(κ₁).
  obtain ⟨f, hf⟩ := exists_inductiveStepNumbers (G := G) Λ hΛ hL
  sorry

/-- The endpoint regrouping of [WL] `sec:assembly` on arbitrary endpoint inputs follows by
constructing a family satisfying the size comparison on flat terms at the same thresholds. -/
theorem exists_endpointRegrouping [NeZero L] [ConnectedSpace G.carrier]
    (Λ : ℝ) (hΛ : 2 ≤ Λ) (hL : blockingThreshold Λ ≤ L) :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      ∃ T : InductiveThresholds Λ (1 / (1.2 * 10 ^ 6 * Λ)), 0 < T.amplitudeAt .rho 0 ∧
        InductiveStepAt C P e O H Λ (· = K) (· = p) (inductiveFamily C T)
          (fun D ↦ D.HasEndpointInputs → D.HasEndpointRegrouping) := by
  refine (exists_sizedEndpointRegrouping (G := G) Λ hΛ hL).mono ?_
  rintro P _ C e O H K p - ⟨T, hT, hs⟩
  exact ⟨T, hT, hs.endpointRegrouping_of_sizedStep⟩

/-- The four cases of [WL] `sec:assembly` for arbitrary old witnesses, by induction with
the endpoint choice at the same thresholds. -/
theorem exists_regroupingCases [NeZero L] [ConnectedSpace G.carrier]
    (Λ : ℝ) (hΛ : 2 ≤ Λ) (hL : blockingThreshold Λ ≤ L) :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      ∃ T : InductiveThresholds Λ (1 / (1.2 * 10 ^ 6 * Λ)), 0 < T.amplitudeAt .rho 0 ∧
        InductiveStepAt C P e O H Λ (· = K) (· = p) (inductiveFamily C T)
          (RegroupingCases C P e O H Λ) := by
  refine (exists_endpointRegrouping (G := G) Λ hΛ hL).mono ?_
  rintro P _ C e O H K p - ⟨T, hT, hs⟩
  exact ⟨T, hT, hs.regroupingCases_of_endpoint⟩

/-- [WL] `thm:inductive-step`, `app:conditions`. The numerical choices for
`eq:count-conditions` and Core `def:block-size` are proved in `exists_inductiveStepNumbers`.
The common family and the four cases remain open in `exists_sizedEndpointRegrouping`.
The supremum of the two construction thresholds enforces both choices together. The proof of
the four regrouping cases does not yet use the chosen word rate. -/
theorem hasInductiveStepChoices [NeZero L] [ConnectedSpace G.carrier]
    (Λstar : ℝ) (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    HasInductiveStepChoices G Λstar (1 / (1.2 * 10 ^ 6 * Λstar)) L := by
  obtain ⟨f, hf⟩ := exists_inductiveStepNumbers (G := G) Λstar hΛ hL
  obtain ⟨K₀, h⟩ := exists_regroupingCases (G := G) Λstar hΛ hL
  refine ⟨by positivity, le_rfl, f, K₀, fun Km hKm ↦ (hf.and (h Km hKm)).mono ?_⟩
  rintro P T C e O H K - ⟨⟨hC, h₁, h₂, hc, LP, hLP, hb⟩, hcases⟩
  exact ⟨hC, h₁, h₂, hc, LP, hLP.holds, hb, hcases⟩

/-- [WL] `thm:inductive-step` at the densities of the construction and the numbers `K_m`, `a_⋆`,
`s`, `M₀` of its run data, for `K_m` large, with the block chosen after the word rate and a common
family for the four cases. -/
theorem exists_isFullyDressedLoop_newLoop_beyond [NeZero L] [ConnectedSpace G.carrier]
    (Λstar : ℝ) (hΛ : 2 ≤ Λstar) (hL : blockingThreshold Λstar ≤ L) :
    ForallFixedNumbersBeyond G L fun P _ C e O H K p ↦
      C.toConstructionExponents.IsStageZero ∧ NewLoopFor C P e O H Λstar (· = K) (· = p) :=
  newLoopFor_of_choices (hasInductiveStepChoices (G := G) Λstar hΛ hL)

/-- With no requirement on the densities or the numbers of the run, the unrestricted step supplies
`NewLoopFor`. -/
theorem newLoopFor_of_unrestricted [NeZero L] [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    NewLoopFor C P eMc O Hc Λstar (fun _ ↦ False) (fun _ ↦ False) := by
  obtain ⟨γs, c, hmono, hev⟩ := exists_isFullyDressedLoop_newLoop C hC P eMc O Hc Λstar hΛ hL
  exact ⟨c, hmono, γs, hev.mono fun _ h hγ Z _ ↦ h hγ Z⟩

/-- **[WL] `cor:dressed-every-step` in the strong class.** With the family and bound of
`NewLoopFor`, on runs with the required densities and numbers, for small `γ`, every RG construction
in the setting of the inductive step whose step factors are those recovered from the run, and the
Lie input, there are at every step `n ≤ k` forms on the terms of `ϱ^h_n` which are fully dressed
loops of the ensemble (`IsEnsembleFullyDressedAt`), with the bounds of the run and the
normalisation `Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of the construction.

The regular groups of the forms are groups, with the same data, of fully dressed forms on terms
without large-field regions (`HasEnsembleFlatRegularParts`, [WL] `prop:old-regions`(ii)).

The proof is the induction of [WL]: at the step `0` the forms without groups
(`isEnsembleFullyDressedAt_leading`), their own flat witnesses
(`hasEnsembleFlatRegularParts_leading`); at the step `n + 1`, on every new term, a form of
`NewLoopFor` for fully dressed forms of the step `n` with flat witnesses,
with the normalisation of the construction
(`ChainRunSetting.IsInductiveStepSetting.ensembleStepFactor_succ`).  The forms
are chosen at each step and on each term on its own (see the implementation notes of
`Proof/FullyDressedRun.lean`). -/
theorem exists_isEnsembleFullyDressedAt_of_step [NeZero L]
    (C : PreCouplingConstants L)
    (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (hs : NewLoopFor C P eMc O Hc Λstar J I) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
        (_hd : ∀ K, J K → ∀ p, I p → Z.HasDataOnTori K p) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)
        (hZ : Z.IsInductiveStepSetting Λstar γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k), ∃ F, Z.setting.IsEnsembleFullyDressedAt rg
        Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG n hn F ∧
        Z.setting.HasEnsembleFlatRegularParts rg Z.run Z.setting_eq (c E.repConst) q
          hZ.isLevel.le E hG n hn F := by
  obtain ⟨c, hmono, γs, hc⟩ := hs
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ rg Z hd q E hZ hκ hG n hn
  specialize hc hγ Z hd q E
  refine (hZ.exists_dressedFamily (PC := C.toParameterConstants γ hγ) (c := c E.repConst)
    hκ (fun _ ↦ True) (fun _ ↦ trivial) ?_ hG n hn).imp fun _ h ↦ ⟨h.1, h.2.1⟩
  intro j hj D _
  exact (hc j hj D).imp fun _ h ↦ ⟨h.1, h.2, trivial⟩

/-- Induction for arbitrary runs, conditional on the unrestricted inductive step. -/
theorem exists_isEnsembleFullyDressedAt [NeZero L] [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)
        (hZ : Z.IsInductiveStepSetting Λstar γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k), ∃ F, Z.setting.IsEnsembleFullyDressedAt rg
        Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG n hn F ∧
        Z.setting.HasEnsembleFlatRegularParts rg Z.run Z.setting_eq (c E.repConst) q
          hZ.isLevel.le E hG n hn F := by
  have hs := newLoopFor_of_unrestricted C hC P eMc O Hc Λstar hΛ hL
  obtain ⟨γs, c, hmono, hc⟩ := exists_isEnsembleFullyDressedAt_of_step C P eMc O Hc Λstar _ _ hs
  exact ⟨γs, c, hmono, hc.mono fun _ h hγ rg Z ↦
    h hγ rg Z fun _ hf ↦ hf.elim⟩

/-- [WL] `cor:dressed-every-step` for runs carrying the specified densities and numbers, by
forgetting the strong bounds. -/
theorem exists_isEnsembleDressedAt_of_step [NeZero L]
    (C : PreCouplingConstants L)
    (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ)
    (J : DensityConstructionConstants → Prop) (I : FixedNumbers G L → Prop)
    (hs : NewLoopFor C P eMc O Hc Λstar J I) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc)
        (_hd : ∀ K, J K → ∀ p, I p → Z.HasDataOnTori K p) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)
        (hZ : Z.IsInductiveStepSetting Λstar γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k),
        Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG n
          hn := by
  obtain ⟨γs, c, hmono, hc⟩ := exists_isEnsembleFullyDressedAt_of_step C P eMc O Hc Λstar J I hs
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ rg Z hd q E hZ hκ hG n hn
  exact (hc hγ rg Z hd q E hZ hκ hG n hn).choose_spec.1.isEnsembleDressedAt

/-- **Unrestricted version of [WL] `cor:dressed-every-step`.** For the
constants `C` of the construction chosen before `γ` (stage 0 of [WL] `app:constants`) and every
`Λ_* ≥ 2` with `L ≥ L₀(Λ_*)`, there are a positive nonincreasing bound `γ_♯(c)` and constants of the
class as a nondecreasing function of `c_𝒞`, such that for all small `γ`, every RG construction and
every chain run in the setting of the inductive step (`ChainRunSetting.IsInductiveStepSetting`)
whose step factors are those of the construction recovered from the run, the ensemble is dressed at
every step `n ≤ k`, with the normalisation `Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of the step factors of the
construction and the bounds of the run.
The constants depend on `C`, `P`, `M_c`, `O`, `Hc`, `Λ_*` and `c_𝒞` only, and not on `γ`, the RG
construction, the tube, the cutoff, the run, the torus, the level, the number of loops or the
loops.  The proof is [WL]'s induction, made in the strong class
(`exists_isEnsembleFullyDressedAt`, with the inductive step `exists_isFullyDressedLoop_newLoop`),
and forgetting (`IsEnsembleFullyDressedAt.isEnsembleDressedAt`).

**The standing hypotheses of `thm:main`.**  Of the hypotheses `Odd L`, `G.IsSimple`,
`[ConnectedSpace G.carrier]` and `HasDensities` of the main theorem, the statement takes only the
connectedness of `G` separately.  `Odd L` is a field of the setting `P` of the zero coupling
(`ZeroCouplingSetting.odd_L`, Core `def:lattices`).  The simplicity of `𝔤` enters only the
flow of the couplings (`b₀ > 0`), which the statement receives as the history of the tube
(`ChainRunSetting.isHistory`) and the bound on `γ_q`.
The unrestricted step assumes no construction densities. For the main theorem,
`exists_isEnsembleDressedAt_of_step` uses `HasDataOnTori` at the chosen density constants `K` and
fixed numbers `p`: on every torus which the recovery of the step factors reads, the data are those
of a construction and the run has the joint laws of a run of Core `thm:inductive`.
[WL] (`sec:lattice-theory`) and the Core (`sec:group`) take `G` compact and connected
throughout, and the expansion of the words at the configuration of integration attached to the
inductive step (`StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong`,
through `movedPair_memComplexified`) uses it, so the statement assumes
`[ConnectedSpace G.carrier]`, as the statements resting on it do.

**The order of the choices** ([WL] `app:constants`, `sec:cauchy-proof`).  The constants of the class
and `γ_♯` depend on the constants of the construction and on `Λ_*` only (group (b) of the derived
constants; "`γ_♯(c)` … depends only on the constants of the construction and on `Λ_*`"), and the
coupling `γ` is chosen last, "small in terms of everything before it": the requirements of the
first kind, upper bounds on `ḡ`, are met by `ḡ ≤ γ` (`eq:tube-class`, `Tube.gbar_le_gamma`), so
that the threshold `γ₀` of [WL] `thm:main` is the eventuality in `γ`.  The constants of the
construction are here `C` (stages 0 to 6 before `γ`), the setting `P` of the zero coupling, the
block size `M_c = L^{eMc}`, the numbers `O` of `lem:old-tests` and the numbers `Hc` of
`prop:history-regular`(ii) (stage 3 and the numbers of the Core), which the run data of the
construction record (`ZeroCouplingSetting.WLConstruction.hasPreCouplingNumbers`,
`ZeroCouplingSetting.WLConstruction.hasPlaquetteHistories`).

**The chain runs are those of the construction.**  The chain run carries these numbers with the
hypotheses of the Core on them (`ParameterConstants.ChainRunSetting`:
`RunData.HasPreCouplingNumbers`, `TubeSetting.HasRegularHistories`,
`TubeSetting.IsOperationNumbers`, `TubeSetting.HasPlaquetteHistories`), as the run data of the
construction do (`RunFamily.IsWLRun`, `ZeroCouplingSetting.WLConstruction.hasPlaquetteHistories`).
The estimates of the backgrounds which the step uses (the plaquettes, `K_b ≥ B₃`, and the
criticality, `δ̄_n ≤ a^v_1`) depend on these numbers, so a
statement over chain runs with free numbers of `thm:minimiser`, `O` and `Hc` is not available.

**The torus and the stopping index.**  As in [WL], `q` is a level of the torus (`sec:results`:
`m_𝕋 + q ≥ 1`, `TubeSetting.IsLevel`), and the stopping index `j_q` of the construction is that of
[WL] `def:stopping-index` for the tube (for the construction of the target,
`RGConstruction.IsWLConstruction.stoppingIndex_eq`).  The torus of the run admits the step `k`
(`ChainRunSetting.admits`), as [WL] forms the densities on such tori only (`def:construction`);
for the torus of the run of a level `q` and `k ≤ K - j_q` this follows from these two conditions
(`TubeSetting.admits_of_add_stoppingIndex_le`, [WL] `lem:infinite-volume`: "`𝕋` admits the steps
up to `K'`").

**Wiring.**  `ZeroCouplingSetting.ExistsWLConstruction` chooses the constants `C`, the numbers
`M_c`, `O` and `Hc` of the run data and then the bound `γ_♯` of the level threshold before `γ`, as
here, so that the construction can take the bound given here for its level threshold
(`ZeroCouplingSetting.WLConstruction.γsharp`), and this statement applies to its run
(`ZeroCouplingSetting.WLConstruction.exists_isEnsembleDressedAt_levelChainRunSetting`). -/
theorem exists_isEnsembleDressedAt [NeZero L] [ConnectedSpace G.carrier]
    (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (q : ℕ)
        (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G)
        (hZ : Z.IsInductiveStepSetting Λstar γs rg q E),
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k),
        Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG n
          hn := by
  obtain ⟨γs, c, hmono, hc⟩ := exists_isEnsembleFullyDressedAt C hC P eMc O Hc Λstar hΛ hL
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ rg Z q E hZ hκ hG n hn
  exact (hc hγ rg Z q E hZ hκ hG n hn).choose_spec.1.isEnsembleDressedAt

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
