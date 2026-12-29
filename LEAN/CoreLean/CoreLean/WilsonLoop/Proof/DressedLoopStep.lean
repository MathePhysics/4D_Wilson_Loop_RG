module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.RootedConnectedSum
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.MergeClasses
public import CoreLean.WilsonLoop.Proof.OccurrenceVertices
public import CoreLean.WilsonLoop.Proof.OccurrenceRegrouping
public import CoreLean.WilsonLoop.Proof.DressedLoopRun
public import CoreLean.WilsonLoop.Proof.StepLoopsSetting
public import CoreLean.WilsonLoop.Proof.PreGroupingSum

/-!
# The inductive step of the dressed loops — [WL] `thm:inductive-step`, `cor:dressed-every-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:inductive-class`)
carries the dressed loops of an ensemble from the step `n` to the step `n + 1` of the run
(`thm:inductive-step`), and by induction from the step `0` to every step
(`cor:dressed-every-step`).  The ensemble is dressed at the step `n + 1` if the factor which the
step and the `𝐑`-operation carry to every term of `𝐑 F_{n+1} T ϱ^h_n` is a dressed loop
(`ParameterConstants.TubeSetting.isEnsembleDressedAt_succ_iff`), and the statement is first made in
that form.

## Main statements

* `ParameterConstants.ChainRunSetting.IsInductiveStepSetting`: the setting of the inductive step.
* `ParameterConstants.ChainRunSetting.IsInductiveStepSetting.isStepLoops`: the loops of the ensemble
  read at a step `n + 1 ≤ k` (`IsStepLoops`, [WL] `lem:stopping-index`).
* `ParameterConstants.TubeSetting.exists_isEnsembleDressedNext_recoveredStepFactor`: **[WL]
  `thm:inductive-step`**, structural part, on the terms of `𝐑 F_{n+1} T ϱ^h_n`, with the step
  factors recovered from the words of the run (`sorry`).
* `RGConstruction.ensembleStepFactor_succ_of_hasRunRecoveredStepFactorsAt`: the step factors of
  the construction are the recovered ones (`eq:recover-step`).
* `ParameterConstants.TubeSetting.exists_isEnsembleDressedAt_succ`: **[WL] `thm:inductive-step`**,
  structural part, from the two above.
* `ParameterConstants.TubeSetting.exists_isEnsembleDressedAt`: **[WL] `cor:dressed-every-step`**,
  structural part, by induction from `isEnsembleDressedAt_zero`.

## Implementation notes

* **The normalisation crosses the operation.**  The step factor `κ_{n+1}(C, χ)` of the
  construction has a part of the step and a part of the `𝐑`-operation of the step `n + 1`
  ([WL] `def:step-factor`, `prop:r-flat-part`; `StepCoefficients.stepMass`), while the factor which
  the operation carries is a mean of the factor of the step (`Density.rCoreMeanFactorOn`), so that
  it carries scalars through.  The dressed loops of `F_{n+1} T ϱ^h_n` before the operation have the
  normalisation of the step alone, which the step factors of a general RG construction do not
  determine; the bounds before the operation are
  `ParameterConstants.TubeSetting.runBoundsBeforeOperation`.
* **The normalisation is recovered.**  The inductive step is stated with the step factor
  `κ_{n+1}(C, χ)` recovered from the words of the run
  (`ParameterConstants.ChainRun.recoveredStepFactor`, [WL] `eq:recover-step`), a number which the
  run determines, and not with coefficients per traversal and per corner quantified existentially
  ([WL] `def:step-factor`): by `thm:flat-part` and `prop:r-flat-part` the recovered factor is the
  exponential of the flat exponent of those coefficients
  (`LoopFunctional.IsFlatFactorisation.recoveredStepFactor_eq`).  The step factors of an RG
  construction whose factors are recovered from the run are then those of the statement, with no
  further hypothesis (`RGConstruction.HasRunRecoveredStepFactorsAt.stepFactor_eq`).

## References

* [WL] `thm:inductive-step`, `cor:dressed-every-step`, `eq:carried-step`, `def:step-factor`,
  `eq:recover-step`, `sec:normalisation`, `prop:r-flat-part`, `sec:large-field-step`,
  `sec:assembly`.
* Supplement `S-prop:ensemble-operation`, `S-prop:operation-groups`.
-/

@[expose] public section

open Finset Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} [NeZero L] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}

/-- **The setting of the inductive step** ([WL] `thm:inductive-step`, `sec:results`): for the bound
`Λ_*` of the chord–arc constants, a bound `γ_♯` on the coupling of the stopping scale, an RG
construction `rg`, a level `q` and an ensemble `E` of loops on `𝕋_q`, the chain run `Z` is along a
flow, `q` is a level of its torus (`m_𝕋 + q ≥ 1`), the stopping index of `rg` is that of
`def:stopping-index` for the tube, the run reaches no further than the stopping step
(`k ≤ K - j_q`), the loops are admissible, `γ_q ≤ γ_♯(c_𝒞)`, and the loops lie on the tori of the
chain (`RGConstruction.IsChainLoopAt`). -/
structure IsInductiveStepSetting (Z : PC.ChainRunSetting G P eMc O Hc) (Λstar : ℝ)
    (γs : StoppingCouplingBound) (rg : RGConstruction G L) (q : ℕ)
    (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) : Prop where
  /-- The chain run is along a flow. -/
  isFlow : Z.IsFlow
  /-- `q` is a level of the torus of the run. -/
  isLevel : Z.setting.IsLevel q
  /-- The stopping index of the construction is that of `def:stopping-index` for the tube. -/
  stoppingIndex_eq :
    rg.stoppingIndex Z.gbar q = (PC.stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q
  /-- The run reaches no further than the stopping step. -/
  k_le : Z.k ≤ Z.setting.K - rg.stoppingIndex Z.gbar q
  /-- The loops are admissible. -/
  admissible : E.Admissible Λstar
  /-- `γ_q ≤ γ_♯(c_𝒞)`. -/
  coupling_le :
    γs E.repConst ^ (-2 : ℤ) ≤ Z.setting.tube.stoppingCouplingInvSq (rg.stoppingIndex Z.gbar q)
  /-- The loops lie on the tori of the chain. -/
  isChainLoopAt :
    rg.IsChainLoopAt Z.tube Z.K q (Z.setting.cubeSystem.cellNum (Z.setting.K - q))

omit [NeZero L] in
/-- **The normalisation on the torus of a chain run** is that of the tube and the cutoff of its
run (`ChainRunSetting.setting_K`, `ChainRunSetting.setting_tube`). -/
@[simp] theorem ensembleStepFactor_setting (Z : PC.ChainRunSetting G P eMc O Hc)
    (rg : RGConstruction G L) (q : ℕ) {m : ℕ} (E : Ensemble m G) (j : ℕ) :
    rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E j =
      rg.ensembleStepFactor Z.K q Z.tube.gbar E j :=
  congrArg₂ (fun K' g ↦ rg.ensembleStepFactor K' q g E j) Z.setting_K
    (congrArg Tube.gbar Z.setting_tube)

omit [NeZero L] in
/-- At a step `n + 1 ≤ k` of the setting of the inductive step, `n < K - j_q`. -/
theorem IsInductiveStepSetting.lt_sub_stoppingIndex {Z : PC.ChainRunSetting G P eMc O Hc}
    {Λstar : ℝ} {γs : StoppingCouplingBound} {rg : RGConstruction G L} {q : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    (hZ : Z.IsInductiveStepSetting Λstar γs rg q E) {n : ℕ} (h : n + 1 ≤ Z.k) :
    n < Z.K - rg.stoppingIndex Z.tube.gbar q := by
  rw [← Z.setting_K, ← Z.setting_tube]
  exact Nat.lt_of_succ_le (h.trans hZ.k_le)

omit [NeZero L] in
/-- In the setting of the inductive step, the run reaches no further than the lattice `𝕋_q` of the
loops: `k ≤ K - j_q ≤ K - q`, since `q ≤ j_q` (`StoppingData.level_le_stoppingIndex`). -/
theorem IsInductiveStepSetting.k_le_sub_level {Z : PC.ChainRunSetting G P eMc O Hc}
    {Λstar : ℝ} {γs : StoppingCouplingBound} {rg : RGConstruction G L} {q : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    (hZ : Z.IsInductiveStepSetting Λstar γs rg q E) : Z.k ≤ Z.setting.K - q := by
  have h := hZ.k_le
  have hq := StoppingData.level_le_stoppingIndex (D := PC.stoppingDataOf Z.setting.tube)
    Z.setting.tube.gbar_pos Z.setting.gbar_lt_one.le q
  rw [hZ.stoppingIndex_eq, ChainRunSetting.gbar] at h
  omega

/-- **The loops at a step of the inductive step** ([WL] `lem:stopping-index`, `eq:lengths-at-step`,
as `sec:count` uses them): in the setting of the inductive step, at a step `n + 1 ≤ k`, the loops
of the ensemble on the fine lattice (`TubeSetting.loopPath`) are the loops refined `L^r` times
(`n + 1 + r = K - q`, for instance `r = K - q - (n + 1)` by `k_le_sub_level`) read on the
lattice of the step `n + 1`, with chord–arc constants at most `Λ_*`, and segments and distances of
at least `L² M` bonds of that lattice
(`TubeSetting.isStepLoops_loopPath_of_add_stoppingIndex_le`: `n + 1 ≤ k ≤ K - j_q`). -/
theorem IsInductiveStepSetting.isStepLoops {Z : PC.ChainRunSetting G P eMc O Hc}
    {Λstar : ℝ} {γs : StoppingCouplingBound} {rg : RGConstruction G L} {q : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    (hZ : Z.IsInductiveStepSetting Λstar γs rg q E) {n r : ℕ} (h : n + 1 ≤ Z.k)
    (hr : n + 1 + r = Z.setting.K - q) :
    IsStepLoops (Z.setting.loopPath hZ.isLevel.le E) (L ^ (n + 1))
      (L ^ r * Z.setting.cubeSystem.cellNum (Z.setting.K - q))
      (Z.setting.pow_mul_pow_mul_cellNum_eq_size hZ.isLevel.le hr)
      (fun c ↦ E.loops[c].1.refine (L ^ r) (pow_pos (NeZero.pos L) r)) Λstar
      (Z.setting.cubeSystem.L ^ 2 * Z.setting.cubeSystem.M) := by
  refine Z.setting.isStepLoops_loopPath_of_add_stoppingIndex_le hZ.isLevel.le hZ.admissible ?_ hr
  have := hZ.k_le
  rw [hZ.stoppingIndex_eq, ChainRunSetting.gbar] at this
  omega

end ParameterConstants.ChainRunSetting

namespace ParameterConstants.TubeSetting

variable {L : ℕ}

/-- **[WL] `thm:inductive-step`, term by term on `𝐑 F_{n+1} T ϱ^h_n`, with the step factors
recovered from the words** (`sorry`): in the setting of the inductive step
(`ChainRunSetting.IsInductiveStepSetting`) and under the hypotheses of
`exists_isEnsembleDressedAt_succ`
(see there for the constants, the order of the choices and the hypotheses) except the recovery of
the step factors of `rg`, on every term `(j, r, ρ)` of the density `𝐑 F_{n+1} T ϱ^h_n` of the run,
the factor which the `𝐑`-operation of the step `n + 1` carries (`Density.rCoreMeanFactorOn`) from
the factor which the step carries (`Density.stepOptFactor`) from the loop of the step `n` is a
dressed loop of the step `n + 1` with the bounds of the run and the normalisation
`κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)`, where `κ_{n+1}(C_i, χ_i)` is the step factor recovered from the
words of the run (`ParameterConstants.ChainRun.recoveredStepFactor`, [WL] `eq:recover-step`):
the ensemble satisfies `IsEnsembleDressedNext` with that normalisation.
The given chain run supplies the terms and its cube system supplies `Odd L`, so this step uses
the run and the Lie input directly, without invoking `HasDensities` or the simplicity and
connectedness assumptions used to construct the run.

**The recovery is part of the claim.**  The recovered factor is a limit (`limUnder`, through
`LoopFunctional.recoveredStepFactor`), and a proof of this statement includes [WL]'s recovery
claim: the limit converges, to the step factor `κ_{n+1}(C, χ)` of `def:step-factor` with the
coefficients of the step and of the operation (`thm:flat-part`, `prop:r-flat-part`,
`LoopFunctional.IsFlatFactorisation.recoveredStepFactor_eq`).  Were the limit not to exist, the
`limUnder` would be a junk value, and the statement would no longer be [WL]'s (not that it would
be provably false); the statement is no weaker for not naming the coefficients.

**The normalisation.**  [WL] `def:step-factor` defines `κ_{n+1}(C, χ) = exp(Σ_v N_v(C) m_v +
Σ_c z_{v_c,w_c})` with coefficients per traversal and per corner which depend on neither the loop,
the term nor the torus (`StepCoefficients`), and the paragraph before `eq:recover-step` reads it off
the words of the run (`thm:flat-part`, `prop:r-flat-part`: the ratios of the words factorise with
these coefficients, `LoopFunctional.IsFlatFactorisation.recoveredStepFactor_eq`).  The recovered
factor is that number, determined by the run, so that no coefficients are quantified here; the
identification with the step factors of an RG construction is
`RGConstruction.HasRunRecoveredStepFactorsAt.stepFactor_eq` (`sec:normalisation`).

[WL] proves it in `sec:inductive-class`, through the step of the Core (`thm:step-identity`,
`thm:step-density`; [WL] `sec:evaluation-point` to `sec:assembly`) and the operation
(`thm:r-operation`; [WL] `sec:large-field-step`, Supplement `S-prop:ensemble-operation`,
`S-prop:attached`, `S-prop:operation-groups`).  The step factor `κ_{n+1}` has a part of the step
and a part of the operation (`def:step-factor`, `prop:r-flat-part`: `StepCoefficients.stepMass`),
and the operation carries scalars through (its factor is a mean), so the step and the operation
are not separate statements about dressed loops with the normalisation of the construction.

**The standing hypotheses of `thm:main`.**  Of the hypotheses `Odd L`, `G.IsSimple`,
`[ConnectedSpace G.carrier]` and `HasDensities` of the main theorem, the statement takes only the
connectedness of `G` separately.  `Odd L` is a field of the setting `P` of the zero coupling
(`ZeroCouplingSetting.odd_L`, Core `def:lattices`).  The simplicity of `𝔤` enters only the
flow of the couplings (`b₀ > 0`), which the statement receives as the history of the tube
(`ChainRunSetting.isHistory`) and the bound on `γ_q`.  The content of `HasDensities` used by
the step (the densities of the run and the hypotheses of Core `prop:history-regular`,
`thm:r-operation` and `thm:minimiser` at the numbers of the run) is in the fields of the
chain-run setting `Z` (`ChainRunSetting`), and the dressing at the step `n` is the hypothesis.
[WL] (`sec:lattice-theory`) and the Core (`sec:group`) take `G` compact and connected
throughout, and the expansion of the words at the configuration of integration attached below
(`StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong`, through
`movedPair_memComplexified`) uses it, so the statement assumes `[ConnectedSpace G.carrier]`, as
the statements resting on it do.

**The order of `C_𝐑` and `C^𝐑_cr`.**  The cross groups which the operation makes are bounded with
the constant `C_𝐑` of Supplement `S-prop:operation-groups`(iv), and `eq:cross-bound` bounds them by
`C^𝐑_cr`, so the proof needs `C^𝐑_cr` chosen after `C_𝐑`, and `C_𝐑` independent of `C^𝐑_cr` and of
the constants `C^R_E`, `C^{𝐑×}_E` of the remainders of the operation.  The Supplement lets `C_𝐑`
depend "on the constants of the construction, of the class, and on `Λ_*`", and [WL]
`app:constants` does not place `C^𝐑_cr` in the order (`DressedRunConstants.CRcr`). -/
theorem exists_isEnsembleDressedNext_recoveredStepFactor [NeZero L] [ConnectedSpace G.carrier]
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
      ∀ (hG : G.LieInput) (n : ℕ) (h : n + 1 ≤ Z.k),
        Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG n
            (Nat.le_of_succ_le h) →
          Z.setting.IsEnsembleDressedNext Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG
            n h (rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E n *
              (E.loops.map fun p ↦ Z.run.recoveredStepFactor q n p.1 p.2).prod) := by
  -- Inputs: the expansion of the words at the step (`lem:word-expansion`) and the factor which a
  -- step and an operation carry.
  have _ :=
    @HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong.{0, 0}
  have _ := @carriedLoop_succ
  -- The marks of the run are taken in the collar of `2(⌊R_n/8⌋ + 1)` layers, which contains
  -- [WL]'s collar of `2𝗊_n` layers (`lem:regions`(iii)).
  have _ := @stepRange_le_cubeRange
  -- Clause (ii), first term: `eq:per-insertion` and `eq:tail-clause` at the step `n + 1` give the
  -- weighted sum of the deviation species (`lem:tail-to-sum`).
  have _ := @DressedLoopForm.IsDressed.tsum_deviationGroups_le.{0}
  -- `prop:carried-real`(ii): a carried group at a traversal `𝔫'` of the step `n + 1` has a
  -- traversal `𝔫 ⊂ 𝔫'` of the step `n` with `t^{(n)}_𝔫(W) ≥ t^{(n+1)}_{𝔫'}(W)`, which carries the
  -- tail clause from a step to the next.
  have _ := @TermGroup.exists_stepReachIndex_le.{0}
  -- Clause (ii): a regular group with one interval is of the deviation or of the wrapping species,
  -- whose weighted sums give the first and the last term of `eq:insertion-bound`.
  have _ := @DressedLoopForm.isDeviationSpecies_or_isWrappingSpecies.{0}
  -- Clause (vii): `eq:sup-clause` bounds the insertions at the backgrounds of the term.
  have _ := @DressedLoopForm.IsDressed.enorm_insertionAt_le_stepNorm.{0}
  -- Clause (vii): `eq:production-clause` and `eq:species-production` bound the groups made at a
  -- step.  [WL] reads them at the step `j ≤ n` at which each carried group was made
  -- (`prop:carried-real`, `lem:cross-wrapping`(ii)); the hypothesis here is the class at the step
  -- `n` alone, which binds only the groups made at `n`, so carrying the production bounds of the
  -- earlier steps to the step `n + 1` (with the history of the run) is a debt.
  have _ := @DressedLoopForm.IsDressed.tsum_stepNorm_made_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_stepNorm_cross_made_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_stepNorm_wrapping_made_le.{0}
  -- `lem:space-inclusion`: the supremum over a larger set of pairs bounds `‖Y_W‖_{(k)}`, which
  -- compares `‖Y_W‖_{(n+1)}` with `‖Y_W‖_{(j)}` (`lem:cross-wrapping`(ii)).
  have _ := @DressedLoopForm.stepNorm_mono.{0}
  -- `lem:cross-wrapping`(ii): `x ≥ 2` through `d_k ≥ a_k ≥ 1` in the units of the scale `k`.
  have _ := @Ensemble.one_le_loopDist
  -- Clause (vii): the space of the step contains the sets `𝒮_{n+1}(U)` of `eq:space-of-step`
  -- about the real configurations of the step, on which the estimates of Schwarz of
  -- `prop:new-deviation` and `prop:one-carried` are made; `lem:space-inclusion`(i) puts
  -- `𝒮_{n+1}(U)` in `𝒮_j(U)` (`sec:carried-complex`), with the radii compared through
  -- `eq:tube-two-eight`, for the exponent `q₀ > 0` of stage 0 of `app:constants`.
  have _ := @DressedLoopForm.IsDressed.enorm_insertion_le_stepNorm_of_mem_stepNbhd.{0}
  have _ := @stepNbhd_runBounds_subset
  have _ := hC.q₀_pos
  -- `sec:carried-complex`: the sets `𝒮_n(U)` are gauge covariant, so are the pairs of the space
  -- of the step about the real configurations (`lem:complexified-covariance` starts from it), and
  -- `(b)`: the background with its current is a point of `𝒮_{n+1}(U_{n+1})` for `γ` small, on the
  -- terms without large-field regions.  On the terms with large-field regions the background pair
  -- lies in the space of the step by its definition (Core `prop:chain-membership`(i), [WL]
  -- `sec:old-regions`), not in `𝒮_{n+1}(U_{n+1})`.
  have _ := @smul_stepNbhd
  have _ := @CoreTerm.smul_mem_stepNbhdPoints
  have _ := fun cf cF : ℝ ↦
    ChainRunSetting.exists_ofCurrent_mem_stepNbhd C hC P eMc O Hc (cf := cf) (cF := cF)
  have _ := @CoreTerm.ofCurrent_mem_stepNbhdPoints
  -- The bounds of the dressed loops of `F_{n+1} T ϱ^h_n`, before the operation of the step `n + 1`
  -- (`eq:cross-bound`, `prop:r-flat-part`).
  have _ := @runBoundsBeforeOperation
  -- Clause (vii), `eq:production-clause` for the groups made at the step (`cor:production-bound`):
  -- the count of `sec:count` sums over the groups as connected sets of vertices by the tree bound
  -- (`lem:tree-bound`).
  have _ := @SimpleGraph.tsum_prod_erase_le_exp_of_tree_condition.{0}
  have _ := @SimpleGraph.tsum_marked_le_mul_exp_of_tree_condition.{0}
  -- `thm:size-bound`, its count: the rooted sums of the vertices at the cubes give the tree
  -- condition, and bound the sum over the connected vertex sets which meet a cube.
  have _ := @SimpleGraph.tsum_prod_le_of_rootedSumLE.{0, 0}
  -- `def:groups-of-step`, `prop:regrouping`: the groups of the step `n + 1` on a term of
  -- `eq:pre-grouping` are the merge classes of its constituents (ties, arc sets which share a
  -- bond, absorption of a member), and a sum over the pairwise admissible sets of constituents is
  -- a sum over the families of compatible groups (`R` the admissibility of two constituents in
  -- one term, not the compatibility of their domains).  The conditions of validity which are not
  -- pairwise (`T ⊆ 𝔐`, `s(𝒞)`) are local to the groups (`TermConstituent.IsValidTerm`, below);
  -- `thm:size-bound` gives the convergence.
  have _ := @Finset.tsum_pairwise_eq_tsum_isCompatibleMergeFamily.{0, 0}
  have _ := @Finset.summable_pairwise_iff_isCompatibleMergeFamily.{0, 0}
  -- With the factor of a term multiplicative over its groups and its validity local to them, the
  -- sum over the valid pairwise admissible sets is the sum over the families of compatible groups
  -- of the products of the factors of the valid groups (the form of `eq:regrouped`).
  have _ := @Finset.tsum_pairwise_mul_eq_tsum_isCompatibleMergeFamily.{0, 0}
  have _ := @Finset.tsum_pairwise_ite_mul_eq_tsum_isCompatibleMergeFamily.{0, 0}
  -- `lem:coarse-cubes`: the domain of a group made at a step `j ≤ n`, a touch-connected union of
  -- `N` cubes of `π_j`, has a diameter of at most `N M / L` and meets at most `625 (1 + N / L)`
  -- cubes of `π_{n+1}`; this bounds the cube sets of the constituents (`lem:cube-set-sizes`(i)).
  have _ := @CubeSystem.mul_dinf_le_of_isTouchConn
  have _ := @CubeSystem.mul_card_meet_le_of_isTouchConn
  -- `lem:cube-set-sizes`(i): a group `W` of the step `n` has `d(W) ≤ (σ(W) + 1) M / L` and
  -- `s(W) = |K(W)| + n(W)/M ≤ 3000 Λ̄ + 3 · 10⁴ Λ̄ σ(W) / L` (the loops read at the step `n + 1`,
  -- `IsStepLoops`), and its cube set lies near its traversals of the step `n`.
  have _ := @TermGroup.reach_le_size.{0}
  have _ := @TermGroup.cubeSize_le.{0}
  have _ := @TermGroup.exists_traversal_near_of_mem_cubeSet.{0}
  -- `lem:stopping-index`, `eq:lengths-at-step`: the loops of the ensemble, read at the step
  -- `n + 1`, are loops at a step (`IsStepLoops`), which the counts of `sec:count` use; refined,
  -- they are the loops read at the step `n`.
  have _ := @ChainRunSetting.IsInductiveStepSetting.isStepLoops
  have _ := @IsStepLoops.refine.{0}
  -- `prop:rooted-sums`(i)–(ii): the member vertices at a cube of `π_{n+1}`, from the old sum
  -- `𝖤_n` (`eq:old-sum`) and the production clause.
  have _ := @DressedLoopForm.IsDressed.tsum_stepNorm_cubeSet_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_productionSize_cubeSet_le.{0}
  have _ := @DressedLoopForm.IsDressed.tsum_memberWeight_cubeSet_le.{0}
  -- `prop:rooted-sums`(iii): the occurrence vertices at a cube of `π_{n+1}`, the clusters of the
  -- reference gas of the step `n` with their multiplicities, by the rooted bound of Kotecký and
  -- Preiss and the production clause.  The numbers `φ_n(Γ)` are those of the interactions of the
  -- form (`DressedLoopForm.clusterNumber`), so that (iii) bounds the old occurrences of
  -- `eq:old-occurrences`; it is the bound of the dependent vertices of the tree bound
  -- (`SimpleGraph.tsum_prod_le_of_rootedSumLE`).
  have _ := @DressedLoopForm.IsDressed.rootedSumLE_occurrenceWeight.{0}
  -- `eq:old-occurrences`: on every term of the class, `Q_n(𝔅)` is the absolutely
  -- convergent sum over the multiplicities `μ` of the old clusters (the clusters of the reference
  -- gas incompatible with a member of `𝔅`) of `Π_Γ (-φ_n(Γ))^{μ(Γ)} / μ(Γ)!`, and the norm of a
  -- term is the product of the activities of its occurrence vertices `(Γ, μ(Γ))`, the graph of
  -- `μ`.  Over the graphs, a term is a finite set of occurrence vertices `(Γ, n)` of pairwise
  -- distinct old clusters (`hasSum_interaction_occurrenceVertices`), a pairwise condition, the
  -- input form of `Finset.tsum_pairwise_eq_tsum_isCompatibleMergeFamily`: each old cluster carries
  -- one vertex, which goes whole to one group of the step, in place of the factor `m! / ∏ m_𝒢!`
  -- of the sequences.
  have _ := @DressedLoopForm.IsDressed.hasSum_interaction.{0}
  have _ := @DressedLoopForm.IsDressed.hasSum_interaction_occurrenceVertices.{0}
  have _ := @DressedLoopForm.summable_norm_occurrenceVertices.{0}
  have _ := @DressedLoopForm.summable_norm_oldOccurrence.{0}
  have _ := @DressedLoopForm.norm_oldOccurrence_eq_prod_graph.{0}
  -- The remark after `def:groups-of-step`: the groups of one old occurrence lie in one group of
  -- the step `n + 1` (the incompatibility graph of a cluster is connected and (v) ties its
  -- incompatible groups), and so do the copies of one cluster ((v) ties every copy to the member
  -- the cluster occurs in); this is why a cluster with its multiplicity, an occurrence vertex,
  -- goes whole to one group.
  have _ := @HardCoreGas.IsCluster.mergeSetoid.{0, 0}
  have _ := @HardCoreGas.IsCluster.mergeSetoid_of_copies.{0, 0, 0}
  -- `eq:old-occurrences` inserted into `eq:pre-grouping`: `Σ_𝔅 Q_n(𝔅) g(𝔅)`, `g(𝔅) = Σ_τ h(𝔅, τ)`,
  -- is the sum over the terms `(𝔅, V, τ)` when it converges absolutely (the hypothesis of
  -- `prop:regrouping`); the data `τ = (𝔜, 𝔐, 𝓛, 𝒪)` of the step `n + 1` are still free, as the
  -- link and vacuum expansions (`eq:link-expansion`, `eq:vacuum-occurrences`) and the marked
  -- polymers of a term are not yet formalised.  On the dressed loop itself, the expansion of its
  -- value.
  have _ := @DressedLoopForm.IsDressed.hasSum_sigma_occurrenceFactor_mul.{0, 0}
  have _ := @DressedLoopForm.value_eq_tsum_occurrenceFactor_mul.{0}
  -- `prop:regrouping` on the members and the occurrence vertices: for a merging condition which
  -- ties a vertex to the members with which its cluster is incompatible (`def:groups-of-step`(v)),
  -- the sum over the pairs `(𝔅, V)` is the sum over the families of compatible groups, each with
  -- the factor of its own vertices, valid for its own members.
  have _ := @DressedLoopForm.IsDressed.tsum_interaction_mul_eq_tsum_isCompatibleMergeFamily.{0}
  -- `def:groups-of-step`: the constituents of a term of the step `n + 1` (the members, the
  -- occurrence vertices, and the marked polymers with the links and vacuum occurrences which they
  -- carry), the ties (i)–(v), and the rule: ties, or meeting arc sets (filled within the
  -- traversals); [WL]'s absorption of a member is implied.  The rule ties the occurrence vertices
  -- to the members, so the regrouping above applies to it.  The pieces and the added arcs are
  -- [WL]'s, with the properties which `prop:regrouping` and `lem:group-covering` use: (a) the
  -- pieces of a marked polymer contain the places occupied by its groups, and its arc begins and
  -- ends at such places; (b) an added arc is the gap between arcs of the two constituents; (c) it
  -- is shorter than their distance along the loop.  Still to do: the factorisation of the word
  -- over the groups (`Finset.IsMergeFamily.disjoint_arcSet`), and `lem:group-covering`.
  have _ := @DressedLoopForm.tiesOccurrences_mergeComap_inl_merging.{0}
  have _ := @ArcMergeData.mergeSetoid_of_subset_arcSet.{0, 0}
  have _ := @ArcMergeData.mergeSetoid_of_reachableIn.{0, 0}
  have _ := @ArcMergeData.isMergeClosed_merging.{0, 0}
  have _ := @Finset.IsMergeFamily.disjoint_pieces_arcSet.{0, 0}
  have _ := @MarkedConstituent.occupied_subset_pieces.{0}
  have _ := @MarkedConstituent.start_mem_of_loopArc_eq_some.{0}
  have _ := @MarkedConstituent.pos_pred_len_mem_of_loopArc_eq_some.{0}
  have _ := @MarkedConstituent.len_le_of_loopArc_eq_some.{0}
  have _ := @TermConstituent.exists_mem_arcGap_of_mem_gap.{0}
  have _ := @CyclicArc.arcGap_eq_empty_or.{0}
  have _ := @CyclicArc.pos_len_gapAfter
  have _ := @CyclicArc.card_arcGap_lt.{0}
  -- `prop:regrouping`, the bijection `t ↦ 𝔉`: for groups whose links, vacuum occurrences and old
  -- occurrences are carried validly, [WL]'s compatibility of two groups is the condition between
  -- two members of a family of compatible merge classes (not merged, admissible across), so that
  -- the families of compatible merge classes of the constituents are [WL]'s sets of pairwise
  -- compatible groups.
  have _ := @TermConstituent.groupsCompatible_iff.{0}
  have _ := @TermConstituent.isCompatibleMergeFamily_iff_groupsCompatible.{0}
  -- `prop:regrouping`, the rearrangement: for a validity of the terms local to their groups
  -- (`IsLocalValidity`), `t ↦ 𝔉` is a bijection from the valid terms onto [WL]'s sets of
  -- pairwise compatible groups (`IsGroupFamily`), and a sum over the terms of a factor
  -- multiplicative over the groups times the word is the sum over these sets of the products of
  -- the factors of the groups times the word (`eq:regrouped`).  The validity of a term between
  -- its constituents (carriers, nonempty marked polymers, `T ⊆ 𝔐`, `s(𝒞) ≥ 2`) is local to its
  -- groups (`isLocalValidity_isValidTerm`).
  have _ := @TermConstituent.groupFamilyEquiv.{0}
  have _ := @TermConstituent.isLocalValidity_isValidTerm.{0}
  have _ := @TermConstituent.tsum_eq_tsum_isGroupFamily.{0, 0}
  have _ := @TermConstituent.summable_iff_isGroupFamily.{0, 0}
  have _ := @TermConstituent.tsum_mul_eq_tsum_isGroupFamily.{0, 0}
  -- `prop:regrouping` on the terms of `eq:pre-grouping`: the terms `(𝔅, 𝔜, 𝔐, 𝓛, 𝒪, (Γ_j))` with
  -- the expansions `eq:link-expansion`, `eq:vacuum-occurrences`, `eq:old-occurrences` inserted
  -- (`PreGroupingTerm`), valid in [WL]'s sense with the conditions of `prop:marked-polymers` and
  -- `lem:word-expansion` (`PreGroupingTerm.IsValid`; the clusters of the old occurrences, links
  -- and vacuum occurrences are clusters for the predicates `IsOld`, `IsVac`, to be instantiated
  -- with the clusters of the reference gas of the step `n` and of the vacuum polymers), are the
  -- valid sets of constituents (`constituentsEquiv`), whose validity is local to the groups
  -- through the tie (i) (`isLocalValidity_isTerm`); so `t ↦ 𝔉` is a bijection onto [WL]'s sets
  -- of pairwise compatible groups (`groupsEquiv`), and under the convergence of the sum over the
  -- terms the sum over these sets converges to it (`hasSum_regrouping_of_summable_norm`,
  -- `hasSum_regrouping_mul_of_summable_norm`).  Still to do: the word of a term as the word
  -- `w_{k+1}(𝔉)` of the insertions `Y_𝒢` of its groups (`eq:regrouped`), the word of
  -- `eq:pre-grouping` (below), and the convergence itself (`thm:size-bound`).
  have _ := @TermConstituent.isLocalValidity_isTerm.{0}
  have _ := @PreGroupingTerm.groupsEquiv.{0}
  -- The groups of a marked polymer of a valid term, computed within it, are [WL]'s groups
  -- `G ∈ 𝔊(M)` of `lem:word-expansion`: the classes of the linked graph of the expansion of the
  -- words (`ParamExp.factorGroups`) in the union of the components.
  have _ := @PreGroupingTerm.IsValid.mem_part_groups_marked_iff.{0}
  have _ := @MarkedConstituent.sup_eq_part_componentsIn.{0}
  have _ := @PreGroupingTerm.hasSum_regrouping_of_summable_norm.{0, 0}
  have _ := @PreGroupingTerm.hasSum_regrouping_mul_of_summable_norm.{0, 0}
  -- The numerical factors of a term (`u_λ / #T` of its links, `v_𝒞 / s(𝒞)` of its vacuum
  -- occurrences, `(-φ_n(Γ))ᵐ / m!` of its occurrence vertices; `eq:link-factor`,
  -- `eq:vacuum-occurrences`, `eq:old-occurrences`) are multiplicative over its groups, `s(𝒞)`
  -- being the same in the term as in the group of the carrier (tie (ii)); so the rearrangement
  -- distributes them over the groups, as the insertions `Y_𝒢` of `def:groups-of-step` do.  The
  -- tensors `e^{-Ψ_∘(M)} H̃(M)` and the insertions of the members are the word `h`.
  have _ := @linkFactor.{0, 0}
  have _ := @vacuumOccurrenceFactor.{0}
  have _ := @TermConstituent.termFactor_sup_of_isGroupFamily.{0, 0}
  have _ := @DressedLoopForm.termFactor_clusterNumber.{0}
  have _ := @PreGroupingTerm.IsValid.termFactor_toConstituents.{0, 0}
  have _ := @PreGroupingTerm.hasSum_regrouping_termFactor_mul_of_summable_norm.{0, 0}
  -- The expansions of the soft interaction of the marked polymers (`eq:link-expansion`,
  -- `eq:vacuum-occurrences`), for upstream's `Ψ`, `Q` of the vacuum polymers with
  -- vacuum-bounded activities: `Π_M e^{-Ψ(M)} Q(𝔐) = Π_M e^{-Ψ_∘(M)} Q_∘(𝔐) Σ_𝓛 Π_λ u_λ` and
  -- `Q_∘(𝔐) = Σ_𝒪 Π_𝒞 v_𝒞`, with the weights of the clusters as multisets of unions of cubes
  -- (`Cubes.clusterWeight`, `eq:vacuum-cluster-weight`); the clusters `Cubes.IsCluster P` are the
  -- predicate `IsVac`.
  have _ := @CubeGrid.IsVacuumBounded.hasSum_linkExpansion
  have _ := @CubeGrid.IsVacuumBounded.hasSum_vacuumOccurrences
  have _ := @Cubes.isCluster_map_val_iff
  have _ := @Cubes.clusterWeight_eq_zero_of_not_isCluster
  -- The choices of the carriers of the links and the vacuum occurrences (weights `1 / #T`,
  -- `1 / s(𝒞)` of sum one): the carriers of a valid term are a choice, every choice gives a valid
  -- term, and summing the factors of the terms over the choices gives `Π_λ u_λ Π_𝒞 v_𝒞`.
  have _ := @PreGroupingTerm.IsValid.links_mem_choiceGraphs.{0}
  have _ := @PreGroupingTerm.IsValid.vacuum_mem_choiceGraphs.{0}
  have _ := @PreGroupingTerm.IsValid.withCarriers.{0}
  have _ := @PreGroupingTerm.IsValid.sum_termFactor_withCarriers.{0, 0}
  -- `eq:pre-grouping` with the expansions inserted: a valid term is a valid base `(𝔅, 𝔜, 𝔐)`,
  -- data valid for it (occurrence vertices, links, vacuum occurrences) and a choice of the
  -- carriers (`isValid_iff`, `dataEquiv`); so, if the sum over the terms of the factors times a
  -- contribution `h` of the base converges absolutely, the sum over the bases of `h` times the sums
  -- of the three expansions converges to it (`hasSum_base_of_summable_norm`).  For the reference
  -- gas these sums are `Q_n(𝔅)` (`eq:old-occurrences`, `hasSum_oldData`), and for the vacuum gas
  -- `Π_M e^{-Ψ(M)} Q(𝔐) / (Π_M e^{-Ψ_∘(M)} Q_∘(𝔐))` and `Q_∘(𝔐)` (`hasSum_linkData`,
  -- `hasSum_vacuumData`); with `h = Π_M e^{-Ψ_∘(M)} w`, the sum over the bases is
  -- `Σ Q_n(𝔅) Π_M e^{-Ψ(M)} Q_{n+1}(𝔐) w(𝔅, 𝔜, 𝔐)` (`hasSum_preGrouping_of_summable_norm`, for
  -- any word `w` of the bases).  Still to do: the word `w(𝔅, 𝔜, 𝔐)` of `lem:word-expansion` and
  -- `prop:marked-polymers`, so that this sum is `⟨F⟩`.
  have _ := @PreGroupingTerm.isValid_iff.{0}
  have _ := @PreGroupingTerm.dataEquiv.{0}
  have _ := @PreGroupingTerm.hasSum_base_of_summable_norm.{0, 0}
  have _ := @CubeGrid.IsVacuumBounded.hasSum_linkData
  have _ := @CubeGrid.IsVacuumBounded.hasSum_vacuumData
  have _ := @DressedLoopForm.IsDressed.hasSum_oldData.{0}
  have _ := @DressedLoopForm.IsDressed.hasSum_preGrouping_of_summable_norm.{0}
  -- The clause `summable_clusterNumber` at the step `n + 1`: the condition of Kotecký and Preiss
  -- for the reference gas of the step `n + 1` (as `IsDressed.kp_referenceGas` gives it at the step
  -- `n` on the terms without large-field regions) makes `Σ_Γ |φ_{n+1}(Γ)|` finite.
  have _ := @DressedLoopForm.summable_norm_clusterNumber_of_kp.{0}
  sorry

/-- **[WL] `thm:inductive-step`, the inductive step, structural part**: for the constants
`C` of the construction chosen before `γ` whose exponents satisfy the conditions of stage 0 of [WL]
`app:constants` (`ConstructionExponents.IsStageZero`), and every `Λ_* ≥ 2` with `L ≥ L₀(Λ_*)`,
there are a positive nonincreasing bound `γ_♯(c)` on the coupling `γ_q` of the stopping scale and
constants of the class as a nondecreasing function of `c_𝒞` whose reserve and rates do not depend on
`c_𝒞` (`DressedRunConstants.AmplitudeLE`), such that for all small `γ` (the constants `C` at `γ`,
`C.toParameterConstants γ hγ`), for every RG construction, every chain run along a flow on a tube
setting of these constants, every level `q` of its torus and every ensemble of admissible loops on
`𝕋_q` with `γ_q ≤ γ_♯(c_𝒞)` (`ḡ` and `q` "as in `thm:main`", [WL] `sec:results`;
`ChainRunSetting.IsInductiveStepSetting`) whose step factors are those of the construction
recovered from the run, if the ensemble is dressed at a step
`n < k ≤ K - j_q`, it is dressed at the step `n + 1` with the same constants: the normalisation
gains the step factors `κ_{n+1}(C_i, χ_i)` of the construction, the scalar bound gains
`ε_{n+1}(𝒞, T)`, and the insertion bound is that of the step `n + 1`.

[WL] proves it in `sec:inductive-class`, by carrying the dressed loop through the operations of the
step of the Core (`thm:step-identity`, `thm:step-density`) and of the operation (`thm:r-operation`).
The Lean inputs proved so far are the expansion of the words at the step
(`HistoryTests.StepIdentitySetting.word_oldBackground_fibreStep_eq_sum_of_holomorphicAlong`, [WL]
`lem:word-expansion`) and the carried factor of a step (`carriedLoop_succ`).  The part "and
`eq:numerator-integral` holds at `k + 1`" is `complexIntegral_numeratorDensity`
(`Proof/NumeratorIntegral.lean`).  The class is that of `IsDressedLoop`, without the clauses
which are not yet formalised (see the module docstring for the gate).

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
(`ZeroCouplingSetting.WLConstruction.exists_isEnsembleDressedAt_levelChainRunSetting`).

**The proof** is `exists_isEnsembleDressedNext_recoveredStepFactor`, read through
`isEnsembleDressedAt_succ_iff` with the recovered step factors of `rg`
(`RGConstruction.ensembleStepFactor_succ_of_hasRunRecoveredStepFactorsAt`). -/
theorem exists_isEnsembleDressedAt_succ [NeZero L] [ConnectedSpace G.carrier]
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
      ∀ (hG : G.LieInput) (n : ℕ) (h : n + 1 ≤ Z.k),
        Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG n
            (Nat.le_of_succ_le h) →
          Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG
            (n + 1) h := by
  obtain ⟨γs, c, hmono, hc⟩ :=
    exists_isEnsembleDressedNext_recoveredStepFactor C hC P eMc O Hc Λstar hΛ hL
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ rg Z q E hZ hκ hG n h hn
  have e := Z.ensembleStepFactor_setting rg q E
  have hκ' : rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E (n + 1) =
      rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E n *
        (E.loops.map fun p ↦ Z.run.recoveredStepFactor q n p.1 p.2).prod :=
    (e _).trans ((RGConstruction.ensembleStepFactor_succ_of_hasRunRecoveredStepFactorsAt
      hZ.isChainLoopAt hκ (hZ.lt_sub_stoppingIndex h)).trans (congrArg (· * _) (e n).symm))
  exact Z.setting.isEnsembleDressedAt_succ_iff.2 ((congrArg (Z.setting.IsEnsembleDressedNext Z.run
    Z.setting_eq (c E.repConst) q hZ.isLevel.le E hG n h) hκ').mpr (hc hγ rg Z q E hZ hG n h hn))

/-- **[WL] `cor:dressed-every-step`, dressed loops at every step, structural part**: under the
hypotheses of `exists_isEnsembleDressedAt_succ` (the constants `C` chosen before `γ`, chain runs of
the construction for `P`, `M_c`, `O` and `Hc`, a level `q` of the torus, and the stopping index of
[WL] `def:stopping-index`), with its bound `γ_♯` and its constants `c(c_𝒞)`, for all small `γ` the
ensemble is dressed at every step `n ≤ k`, with the normalisation `Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of
the step factors of the construction and the bounds of the run.
The constants depend on `C`, `P`, `M_c`, `O`, `Hc`, `Λ_*` and `c_𝒞` only, and not on `γ`, the RG
construction, the tube, the cutoff, the run, the torus, the level, the number of loops or the
loops.  The proof is [WL]'s: induction on `n`, from the step `0` (`isEnsembleDressedAt_zero`) with
the inductive step (`exists_isEnsembleDressedAt_succ`). -/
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
  obtain ⟨γs, c, hmono, hc⟩ := exists_isEnsembleDressedAt_succ C hC P eMc O Hc Λstar hΛ hL
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ rg Z q E hZ hκ hG n
  induction n with
  | zero => exact Z.setting.isEnsembleDressedAt_zero rg Z.run Z.setting_eq _ q _ E hG
  | succ n ih => exact fun h ↦ hc hγ rg Z q E hZ hκ hG n h (ih (Nat.le_of_succ_le h))

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
