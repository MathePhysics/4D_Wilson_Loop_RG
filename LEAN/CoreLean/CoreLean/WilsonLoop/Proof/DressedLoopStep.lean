module

public import CoreLean.WilsonLoop.ForMathlib.Combinatorics.SimpleGraph.ConnectedSum
public import CoreLean.WilsonLoop.Proof.DressedLoopRun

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

* `ParameterConstants.TubeSetting.exists_isDressedLoop_nextFactor_recoveredStepFactor`: **[WL]
  `thm:inductive-step`**, structural part, on the terms of `𝐑 F_{n+1} T ϱ^h_n`, with the step
  factors recovered from the words of the run (`sorry`).
* `ParameterConstants.TubeSetting.ensembleStepFactor_succ_eq_recovered`: the step factors of the
  construction are the recovered ones (`eq:recover-step`).
* `ParameterConstants.TubeSetting.exists_isDressedLoop_nextFactor`: the same with the step factors
  of the construction.
* `ParameterConstants.TubeSetting.exists_isEnsembleDressedAt_succ`: **[WL] `thm:inductive-step`**,
  structural part, from the above.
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

namespace ParameterConstants.TubeSetting

variable {L : ℕ}

/-- **The normalisation of the step `n + 1` with the recovered step factors** ([WL]
`eq:recover-step`, `sec:normalisation`): if the step factors of `rg` are those recovered from the
words of the run on the loops of an ensemble on the tori of the chain
(`RGConstruction.HasRunRecoveredStepFactorsAt`), then at a step `n + 1 ≤ K - j_q`,
`κ^{(n+1)} = κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)` with the recovered factors
(`ParameterConstants.ChainRun.recoveredStepFactor`). -/
theorem ensembleStepFactor_succ_eq_recovered {PC : ParameterConstants L} (S : PC.TubeSetting)
    [NeZero L] {tube : Tube PC.toTubeClass} {K : ℕ} (rg : RGConstruction G L)
    (R : PC.ChainRun G tube K) (hS : S.tube = tube ∧ S.K = K) {q : ℕ}
    (E : Ensemble (S.cubeSystem.cellNum (S.K - q)) G)
    (hC : rg.IsChainLoopAt tube K q (S.cubeSystem.cellNum (S.K - q)))
    (hκ : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt R q p.1 p.2) {n : ℕ}
    (hn : n < K - rg.stoppingIndex tube.gbar q) :
    rg.ensembleStepFactor S.K q S.tube.gbar E (n + 1) =
      rg.ensembleStepFactor S.K q S.tube.gbar E n *
        (E.loops.map fun p ↦ R.recoveredStepFactor q n p.1 p.2).prod := by
  obtain ⟨rfl, rfl⟩ := hS
  rw [RGConstruction.ensembleStepFactor_succ]
  congr 2
  exact List.map_congr_left fun p hp ↦ (hκ p hp).stepFactor_eq hC hn

/-- **[WL] `thm:inductive-step`, term by term on `𝐑 F_{n+1} T ϱ^h_n`, with the step factors
recovered from the words** (`sorry`): under the hypotheses of `exists_isEnsembleDressedAt_succ`
(see there for the constants, the order of the choices and the hypotheses) except the recovery of
the step factors of `rg`, on every term `(j, r, ρ)` of the density `𝐑 F_{n+1} T ϱ^h_n` of the run,
the factor which the `𝐑`-operation of the step `n + 1` carries (`Density.rCoreMeanFactorOn`) from
the factor which the step carries (`Density.stepOptFactor`) from the loop of the step `n` is a
dressed loop of the step `n + 1` with the bounds of the run and the normalisation
`κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)`, where `κ_{n+1}(C_i, χ_i)` is the step factor recovered from the
words of the run (`ParameterConstants.ChainRun.recoveredStepFactor`, [WL] `eq:recover-step`).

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

**The order of `C_𝐑` and `C^𝐑_cr`.**  The cross groups which the operation makes are bounded with
the constant `C_𝐑` of Supplement `S-prop:operation-groups`(iv), and `eq:cross-bound` bounds them by
`C^𝐑_cr`, so the proof needs `C^𝐑_cr` chosen after `C_𝐑`, and `C_𝐑` independent of `C^𝐑_cr` and of
the constants `C^R_E`, `C^{𝐑×}_E` of the remainders of the operation.  The Supplement lets `C_𝐑`
depend "on the constants of the construction, of the class, and on `Λ_*`", and [WL]
`app:constants` does not place `C^𝐑_cr` in the order (`DressedRunConstants.CRcr`). -/
theorem exists_isDressedLoop_nextFactor_recoveredStepFactor [NeZero L] (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc), Z.IsFlow →
      ∀ (q : ℕ) (hq : Z.setting.IsLevel q),
      rg.stoppingIndex Z.gbar q =
        ((C.toParameterConstants γ hγ).stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q →
      Z.k ≤ Z.setting.K - rg.stoppingIndex Z.gbar q →
      ∀ E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G, E.Admissible Λstar →
      γs E.repConst ^ (-2 : ℤ) ≤
        Z.setting.tube.stoppingCouplingInvSq (rg.stoppingIndex Z.gbar q) →
      rg.IsChainLoopAt Z.tube Z.K q (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) →
      ∀ (hG : G.LieInput) (n : ℕ) (h : n + 1 ≤ Z.k),
        Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q hq.le E hG n
            (Nat.le_of_succ_le h) →
          ∀ p, IsDressedLoop (((Z.run.runData ⟨Z.setting, Z.setting_eq⟩).next
              (Z.setting.historyForm (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x n
                (Nat.le_of_succ_le h)) h
              (Z.setting.historyMarks (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x n
                (Nat.le_of_succ_le h)) (historyCoeff Z.run.β Z.run.x n)).term p)
            (fun c ↦ E.loops[c].2.toUnitaryRep) (Z.setting.loopPath hq.le E)
            (c E.repConst).toDressedLoopConstants
            (Z.setting.runBounds (c E.repConst) Z.run.x E (n + 1))
            (Z.setting.cubeSystem.toScales.spacing 0 : ℂ) hG
            (rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E n *
              (E.loops.map fun p ↦ Z.run.recoveredStepFactor q n p.1 p.2).prod)
            ((Z.run.runData ⟨Z.setting, Z.setting_eq⟩).nextFactor
              (Z.setting.historyForm (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x n
                (Nat.le_of_succ_le h))
              (Z.setting.carriedLoop (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x
                (Z.setting.ensembleObservable hq.le E)
                (Z.setting.measurable_ensembleObservable hq.le E) n (Nat.le_of_succ_le h)) h
              (Z.setting.historyMarks (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x n
                (Nat.le_of_succ_le h)) (historyCoeff Z.run.β Z.run.x n) p) := by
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
  sorry

/-- **[WL] `thm:inductive-step`, term by term on `𝐑 F_{n+1} T ϱ^h_n`**: the statement of
`exists_isEnsembleDressedAt_succ`, with its conclusion read on the terms of the density
`𝐑 F_{n+1} T ϱ^h_n` of the run (`isEnsembleDressedAt_succ_iff`): on every term `(j, r, ρ)`, the
factor which the `𝐑`-operation of the step `n + 1` carries from the factor which the step carries
from the loop of the step `n` is a dressed loop of the step `n + 1` with the bounds of the run and
the normalisation `κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)` of the step factors of `rg`.  It is
`exists_isDressedLoop_nextFactor_recoveredStepFactor`, whose normalisation is that of the step
factors recovered from the words of the run, which are those of `rg`
(`ensembleStepFactor_succ_eq_recovered`, [WL] `eq:recover-step`). -/
theorem exists_isDressedLoop_nextFactor [NeZero L] (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc), Z.IsFlow →
      ∀ (q : ℕ) (hq : Z.setting.IsLevel q),
      rg.stoppingIndex Z.gbar q =
        ((C.toParameterConstants γ hγ).stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q →
      Z.k ≤ Z.setting.K - rg.stoppingIndex Z.gbar q →
      ∀ E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G, E.Admissible Λstar →
      γs E.repConst ^ (-2 : ℤ) ≤
        Z.setting.tube.stoppingCouplingInvSq (rg.stoppingIndex Z.gbar q) →
      rg.IsChainLoopAt Z.tube Z.K q (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) →
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (h : n + 1 ≤ Z.k),
        Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q hq.le E hG n
            (Nat.le_of_succ_le h) →
          ∀ p, IsDressedLoop (((Z.run.runData ⟨Z.setting, Z.setting_eq⟩).next
              (Z.setting.historyForm (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x n
                (Nat.le_of_succ_le h)) h
              (Z.setting.historyMarks (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x n
                (Nat.le_of_succ_le h)) (historyCoeff Z.run.β Z.run.x n)).term p)
            (fun c ↦ E.loops[c].2.toUnitaryRep) (Z.setting.loopPath hq.le E)
            (c E.repConst).toDressedLoopConstants
            (Z.setting.runBounds (c E.repConst) Z.run.x E (n + 1))
            (Z.setting.cubeSystem.toScales.spacing 0 : ℂ) hG
            (rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E n *
              (E.loops.map fun p ↦ rg.stepFactor Z.setting.K q Z.setting.tube.gbar n p.1 p.2).prod)
            ((Z.run.runData ⟨Z.setting, Z.setting_eq⟩).nextFactor
              (Z.setting.historyForm (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x n
                (Nat.le_of_succ_le h))
              (Z.setting.carriedLoop (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x
                (Z.setting.ensembleObservable hq.le E)
                (Z.setting.measurable_ensembleObservable hq.le E) n (Nat.le_of_succ_le h)) h
              (Z.setting.historyMarks (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x n
                (Nat.le_of_succ_le h)) (historyCoeff Z.run.β Z.run.x n) p) := by
  obtain ⟨γs, c, hmono, hc⟩ :=
    exists_isDressedLoop_nextFactor_recoveredStepFactor C hC P eMc O Hc Λstar hΛ hL
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ rg Z hflow q hq hjq hk E hE hγq hloop hκ hG n h hn
  have hn' : n < Z.K - rg.stoppingIndex Z.tube.gbar q := by
    rw [← Z.setting_K, ← Z.setting_tube]
    exact Nat.lt_of_succ_le (h.trans hk)
  rw [← RGConstruction.ensembleStepFactor_succ,
    Z.setting.ensembleStepFactor_succ_eq_recovered rg Z.run Z.setting_eq E hloop hκ hn']
  exact hc hγ rg Z hflow q hq hjq hk E hE hγq hloop hG n h hn

/-- **[WL] `thm:inductive-step`, the inductive step, structural part** (`sorry`): for the constants
`C` of the construction chosen before `γ` whose exponents satisfy the conditions of stage 0 of [WL]
`app:constants` (`ConstructionExponents.IsStageZero`), and every `Λ_* ≥ 2` with `L ≥ L₀(Λ_*)`,
there are a positive nonincreasing bound `γ_♯(c)` on the coupling `γ_q` of the stopping scale and
constants of the class as a nondecreasing function of `c_𝒞` whose reserve and rates do not depend on
`c_𝒞` (`DressedRunConstants.AmplitudeLE`), such that for all small `γ` (the constants `C` at `γ`,
`C.toParameterConstants γ hγ`), for every RG construction, every chain run along a flow on a tube
setting of these constants, every level `q` of its torus and every ensemble of admissible loops on
`𝕋_q` with `γ_q ≤ γ_♯(c_𝒞)` (`ḡ` and `q` "as in `thm:main`", [WL] `sec:results`) whose step factors
are those of the construction recovered from the run, if the ensemble is dressed at a step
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
(`ZeroCouplingSetting.WLConstruction.exists_isEnsembleDressedAt_levelChainRunSetting`). -/
theorem exists_isEnsembleDressedAt_succ [NeZero L] (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc), Z.IsFlow →
      ∀ (q : ℕ) (hq : Z.setting.IsLevel q),
      rg.stoppingIndex Z.gbar q =
        ((C.toParameterConstants γ hγ).stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q →
      Z.k ≤ Z.setting.K - rg.stoppingIndex Z.gbar q →
      ∀ E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G, E.Admissible Λstar →
      γs E.repConst ^ (-2 : ℤ) ≤
        Z.setting.tube.stoppingCouplingInvSq (rg.stoppingIndex Z.gbar q) →
      rg.IsChainLoopAt Z.tube Z.K q (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) →
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (h : n + 1 ≤ Z.k),
        Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q hq.le E hG n
            (Nat.le_of_succ_le h) →
          Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q hq.le E hG (n + 1)
            h := by
  obtain ⟨γs, c, hmono, hc⟩ := exists_isDressedLoop_nextFactor C hC P eMc O Hc Λstar hΛ hL
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ rg Z hflow q hq hjq hk E hE hγq hloop hκ hG n h hn
  exact (Z.setting.isEnsembleDressedAt_succ_iff rg Z.run Z.setting_eq _ q hq.le E hG n h).2
    (hc hγ rg Z hflow q hq hjq hk E hE hγq hloop hκ hG n h hn)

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
theorem exists_isEnsembleDressedAt [NeZero L] (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) (Λstar : ℝ) (hΛ : 2 ≤ Λstar)
    (hL : blockingThreshold Λstar ≤ L) :
    ∃ (γs : StoppingCouplingBound) (c : ℝ → DressedRunConstants Λstar C.A₁ C.p₀),
      MonotoneOn c (Set.Ici 0) ∧
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (rg : RGConstruction G L)
        (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc), Z.IsFlow →
      ∀ (q : ℕ) (hq : Z.setting.IsLevel q),
      rg.stoppingIndex Z.gbar q =
        ((C.toParameterConstants γ hγ).stoppingDataOf Z.setting.tube).stoppingIndex Z.gbar q →
      Z.k ≤ Z.setting.K - rg.stoppingIndex Z.gbar q →
      ∀ E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G, E.Admissible Λstar →
      γs E.repConst ^ (-2 : ℤ) ≤
        Z.setting.tube.stoppingCouplingInvSq (rg.stoppingIndex Z.gbar q) →
      rg.IsChainLoopAt Z.tube Z.K q (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) →
      (∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) →
      ∀ (hG : G.LieInput) (n : ℕ) (hn : n ≤ Z.k),
        Z.setting.IsEnsembleDressedAt rg Z.run Z.setting_eq (c E.repConst) q hq.le E hG n hn := by
  obtain ⟨γs, c, hmono, hc⟩ := exists_isEnsembleDressedAt_succ C hC P eMc O Hc Λstar hΛ hL
  refine ⟨γs, c, hmono, ?_⟩
  filter_upwards [hc] with γ hc hγ rg Z hflow q hq hjq hk E hE hγq hloop hκ hG n
  induction n with
  | zero => exact Z.setting.isEnsembleDressedAt_zero rg Z.run Z.setting_eq _ q hq.le E hG
  | succ n ih =>
    exact fun h ↦ hc hγ rg Z hflow q hq hjq hk E hE hγq hloop hκ hG n h (ih (Nat.le_of_succ_le h))

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
