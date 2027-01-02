module

public import CoreLean.WilsonLoop.Proof.FullyDressedRun
public import CoreLean.WilsonLoop.Proof.StepLoopsSetting
public import CoreLean.WilsonLoop.Proof.ChainFlatTerm
public import CoreLean.WilsonLoop.Proof.RunFlatTerm
import CoreLean.WilsonLoop.Proof.RecoveryChainTori
import CoreLean.WilsonLoop.Proof.SmallFieldTermRun

/-!
# The data of the inductive step — [WL] `thm:inductive-step`

The setting in which [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`,
`sec:inductive-class`) carries the dressed loops of an ensemble from the step `n` to the step
`n + 1` of the run, and the data of that step at one new term.

## Main definitions

* `ParameterConstants.ChainRunSetting.IsInductiveStepSetting`: the setting of the inductive step.
* `ParameterConstants.ChainRunSetting.InductiveStepData`: the data of the inductive step at one
  new term: the setting, the forms of the step `n` in the strong class with flat witnesses of
  their regular groups, and a term of `𝐑 F_{n+1} T ϱ^h_n`.
* `InductiveStepData.NewForm`: the forms of the dressed loops on the new term.
* `InductiveStepData.IsNewForm`: a form of the new term in the strong class whose value is the
  carried loop; `InductiveStepData.HasNewFlatRegularPart`: its flat clause.
* `InductiveStepData.withNewIndex`: the same step at another new term.

## Main statements

* `ParameterConstants.ChainRunSetting.IsInductiveStepSetting.isStepLoops`: the loops of the ensemble
  read at a step `n + 1 ≤ k` (`IsStepLoops`, [WL] `lem:stopping-index`).
* `ParameterConstants.ChainRunSetting.IsInductiveStepSetting.ensembleStepFactor_succ`: the
  normalisation of the step `n + 1` from that of the step `n`, for step factors recovered from the
  run ([WL] `eq:recover-step`).
* `ParameterConstants.ChainRunSetting.exists_noLargeFields_density`: the run has a term without
  large-field regions at every order at which it has a term.
* `InductiveStepData.exists_trivialMarks_noLargeFields`: the step has a new term with the trivial
  marks and without large-field regions.
* `InductiveStepData.HasNewFlatRegularPart.of_noLargeFields`: on a flat new term a new form is its
  own flat witness.

## References

* [WL] `thm:inductive-step`, `sec:inductive-class`, `sec:results`, `lem:stopping-index`.
-/

@[expose] public section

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
/-- In the setting of the inductive step the loops lie on the tori of the chain at a level
([WL] `def:loop-ensemble`), where the step factors are the recovered ones (`eq:recover-step`). -/
theorem IsInductiveStepSetting.isLevelChainLoopAt {Z : PC.ChainRunSetting G P eMc O Hc}
    {Λstar : ℝ} {γs : StoppingCouplingBound} {rg : RGConstruction G L} {q : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    (hZ : Z.IsInductiveStepSetting Λstar γs rg q E) :
    rg.IsLevelChainLoopAt Z.tube Z.K q (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) :=
  hZ.isChainLoopAt.toLevel
    (Z.setting.isLevelChainLoopAt_cellNum rg hZ.isLevel hZ.stoppingIndex_eq).two_lt

/-- **The normalisation at the step `n + 1`** ([WL] `eq:recover-step`, `sec:normalisation`): in the
setting of the inductive step, if the step factors of `rg` are those recovered from the run, then at
every step `n + 1 ≤ k`, `κ^{(n+1)} = κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)` with the recovered factors
(`RGConstruction.ensembleStepFactor_succ_of_hasRunRecoveredStepFactorsAt`). -/
theorem IsInductiveStepSetting.ensembleStepFactor_succ {Z : PC.ChainRunSetting G P eMc O Hc}
    {Λstar : ℝ} {γs : StoppingCouplingBound} {rg : RGConstruction G L} {q : ℕ}
    {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
    (hZ : Z.IsInductiveStepSetting Λstar γs rg q E)
    (hκ : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2) {n : ℕ}
    (h : n + 1 ≤ Z.k) :
    rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E (n + 1) =
      rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E n *
        (E.loops.map fun p ↦ Z.run.recoveredStepFactor q n p.1 p.2).prod := by
  rw [ensembleStepFactor_setting, ensembleStepFactor_setting]
  exact RGConstruction.ensembleStepFactor_succ_of_hasRunRecoveredStepFactorsAt
    hZ.isLevelChainLoopAt hκ (hZ.lt_sub_stoppingIndex h)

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

namespace ParameterConstants.ChainRunSetting

variable {L : ℕ} [NeZero L] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}

/-! ### The term without large-field regions -/

omit [NeZero L] in
/-- An index at order `n + 1` supplies step data and a parent at order `n` (Core
`thm:r-operation`(i), [WL] `sec:reference-gas`). -/
theorem isSome_stepData_and_nonempty_of_density_succ (Z : PC.ChainRunSetting G P eMc O Hc)
    (n : ℕ) (h : n + 1 ≤ Z.k) (i : (Z.density (n + 1) h).Index) :
    (Z.runData.stepData (Z.setting.historyForm Z.runData Z.run.β Z.run.x n
      (Nat.le_of_succ_le h)) h).isSome ∧ Nonempty (Z.density n (Nat.le_of_succ_le h)).Index := by
  rw [Z.density_succ n h] at i
  exact Z.runData.isSome_stepData_and_nonempty_of_next i

omit [NeZero L] in
/-- **The step on a flat term** ([WL] `prop:interior-groups`, `sec:reference-gas`).
The given index at order `n + 1` ensures that the step has data. The flat parent can be
chosen independently of this index. -/
theorem exists_noLargeFields_density_succ_of_noLargeFields
    (Z : PC.ChainRunSetting G P eMc O Hc) (n : ℕ) (h : n + 1 ≤ Z.k)
    (i : (Z.density (n + 1) h).Index) {i₀ : (Z.density n (Nat.le_of_succ_le h)).Index}
    (h₀ : ((Z.density n (Nat.le_of_succ_le h)).term i₀).label.NoLargeFields) :
    ∃ i₁, ((Z.density (n + 1) h).term i₁).label.NoLargeFields := by
  rw [Z.density_succ n h]
  exact Z.runData.exists_noLargeFields_next
    (Z.isSome_stepData_and_nonempty_of_density_succ n h i).1 h₀

omit [NeZero L] in
/-- **The run has a term without large-field regions at every order at which it has a term**
([WL] `sec:reference-gas`, the term `ℓ₀`). At order zero all terms are flat. At a successor
order, descend to the parent, apply induction and take the step on the resulting flat term. -/
theorem exists_noLargeFields_density (Z : PC.ChainRunSetting G P eMc O Hc) (n : ℕ)
    (hn : n ≤ Z.k) (i : (Z.density n hn).Index) :
    ∃ i₀, ((Z.density n hn).term i₀).label.NoLargeFields := by
  induction n with
  | zero => exact ⟨i, Label.noLargeFields_iff_Z_eq_empty.2 (Label.Z_zero _)⟩
  | succ n ih =>
    obtain ⟨j⟩ := (Z.isSome_stepData_and_nonempty_of_density_succ n hn i).2
    obtain ⟨i₀, h₀⟩ := ih (Nat.le_of_succ_le hn) j
    exact Z.exists_noLargeFields_density_succ_of_noLargeFields n hn i h₀

omit [NeZero L] in
/-- **A flat term at the new order** ([WL] `prop:interior-groups`), by the induction
`exists_noLargeFields_density` applied at `n + 1`. -/
theorem exists_noLargeFields_density_succ (Z : PC.ChainRunSetting G P eMc O Hc) (n : ℕ)
    (h : n + 1 ≤ Z.k) (i : (Z.density (n + 1) h).Index) :
    ∃ i₀, ((Z.density (n + 1) h).term i₀).label.NoLargeFields :=
  Z.exists_noLargeFields_density (n + 1) h i

/-- **The data of the inductive step at one new term** ([WL] `thm:inductive-step`,
`sec:inductive-class`): for the chain run `Z`, the bound `Λ_*` of the chord–arc constants, the
bound `γ_♯`, the constants `c` of the class, the level `q`, the ensemble `𝒞` on `𝕋_q` and a step
`n + 1 ≤ k`: an RG construction in the setting of the inductive step
(`IsInductiveStepSetting`) whose step factors are those recovered from the run, the Lie input, forms
of the dressed loops on the terms of `ϱ^h_n` in the strong class with the loop carried to the terms
as their values and the normalisation `Π_i Π_{j ≤ n} κ_j(C_i, χ_i)` of the construction
(`TubeSetting.IsEnsembleFullyDressedAt`, the induction hypothesis), whose regular groups are
groups of fully dressed forms on terms without large-field regions (`prop:old-regions`(ii) at the
step `n`, `TubeSetting.HasEnsembleFlatRegularParts`), and a term of
`ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n` (`newIndex`).  The loops at the step are
`isInductiveStepSetting.isStepLoops`. The value witnesses on both sides allow the
full interval of [WL] `def:dressed-loop`(i). -/
structure InductiveStepData (Z : PC.ChainRunSetting G P eMc O Hc) (Λstar : ℝ)
    (γs : StoppingCouplingBound) (c : DressedRunConstants Λstar PC.A₁ PC.p₀) (q : ℕ)
    (E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G) (n : ℕ)
    (h : n + 1 ≤ Z.k) where
  /-- The RG construction. -/
  rg : RGConstruction G L
  /-- The setting of the inductive step. -/
  isInductiveStepSetting : Z.IsInductiveStepSetting Λstar γs rg q E
  /-- The step factors of the construction are those recovered from the run. -/
  hasRunRecoveredStepFactorsAt : ∀ p ∈ E.loops, rg.HasRunRecoveredStepFactorsAt Z.run q p.1 p.2
  /-- The Lie input of the gauge group. -/
  lieInput : G.LieInput
  /-- The forms of the dressed loops on the terms of `ϱ^h_n`. -/
  oldForm : ∀ i, FullDressedLoopForm
    ((Z.setting.historyDensity (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x n
      (Nat.le_of_succ_le h)).term i) (Z.setting.loopPath isInductiveStepSetting.isLevel.le E)
    (d := fun c ↦ E.loops[c].2.dim)
  /-- The forms of the step `n` are fully dressed loops of the ensemble. -/
  isEnsembleFullyDressedAt_oldForm : Z.setting.IsEnsembleFullyDressedAt rg Z.run Z.setting_eq c q
    isInductiveStepSetting.isLevel.le E lieInput n (Nat.le_of_succ_le h) oldForm
  /-- The regular groups of the forms of the step `n` are groups of fully dressed forms on terms
  without large-field regions, with the same data ([WL] `prop:old-regions`(ii) at the step `n`). -/
  hasEnsembleFlatRegularParts_oldForm : Z.setting.HasEnsembleFlatRegularParts rg Z.run
    Z.setting_eq c q isInductiveStepSetting.isLevel.le E lieInput n (Nat.le_of_succ_le h) oldForm
  /-- The new term, a term of `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`. -/
  newIndex : (Z.setting.historyDensity (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x
    (n + 1) h).Index

namespace InductiveStepData

variable {Z : PC.ChainRunSetting G P eMc O Hc} {Λstar : ℝ} {γs : StoppingCouplingBound}
  {c : DressedRunConstants Λstar PC.A₁ PC.p₀} {q : ℕ}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G} {n : ℕ} {h : n + 1 ≤ Z.k}
  (D : Z.InductiveStepData Λstar γs c q E n h)

include D in
/-- The level `q` of the loops is a level of the torus of the run. -/
theorem isLevel : Z.setting.IsLevel q :=
  D.isInductiveStepSetting.isLevel

/-- **The new term**, the term `newIndex` of `ϱ^h_{n+1} = 𝐑 F_{n+1} T ϱ^h_n`. -/
abbrev newTerm : CoreTerm Z.setting.cubeSystem G (n + 1) :=
  (Z.setting.historyDensity (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x
    (n + 1) h).term D.newIndex

/-- The forms of the dressed loops of the ensemble on the new term. -/
abbrev NewForm : Type _ :=
  FullDressedLoopForm D.newTerm (Z.setting.loopPath D.isLevel.le E) (d := fun c ↦ E.loops[c].2.dim)

/-- **The loop carried to the new term** ([WL] `eq:carried-step`): the factor which the step and
the operation of the step `n + 1` carry from the loop of the step `n` (`carriedLoop_succ`). -/
abbrev newLoop : D.newTerm.Field → ℂ :=
  Z.setting.carriedLoop (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x
    (Z.setting.ensembleObservable D.isLevel.le E)
    (Z.setting.measurable_ensembleObservable D.isLevel.le E) (n + 1) h D.newIndex

/-- **The normalisation of the new term**, `κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)`: that of the
construction at the step `n` times the step factors recovered from the words of the run
(`ChainRun.recoveredStepFactor`); it is `κ^{(n+1)}`
(`IsInductiveStepSetting.ensembleStepFactor_succ`). -/
abbrev newNormalisation : ℂ :=
  D.rg.ensembleStepFactor Z.setting.K q Z.setting.tube.gbar E n *
    (E.loops.map fun p ↦ Z.run.recoveredStepFactor q n p.1 p.2).prod

/-- **A form of the new term in the strong class** ([WL] `thm:inductive-step`, the conclusion at
one new term): `F` is fully dressed with the bounds of the run at every step, the spacing of the
current and the Lie input, and its value with the normalisation `κ^{(n)} Π_i κ_{n+1}(C_i, χ_i)`
(`newNormalisation`) is the loop carried to the new term at every field of the support
(`FullDressedLoopForm.IsFullyDressedFormOf`). -/
def IsNewForm (F : D.NewForm) : Prop :=
  F.IsFullyDressedFormOf (fun c ↦ E.loops[c].2.toUnitaryRep) c.toDressedLoopConstants
    (Z.setting.runBounds c Z.run.x E) (Z.setting.cubeSystem.toScales.spacing 0 : ℂ) D.lieInput
    D.newNormalisation D.newLoop

/-- **A new form carries a fully dressed loop**: the loop carried to the new term is a dressed loop
of the step `n + 1` in the strong class. -/
theorem IsNewForm.isFullyDressedLoop {F : D.NewForm} (hF : D.IsNewForm F) :
    IsFullyDressedLoop D.newTerm (fun c ↦ E.loops[c].2.toUnitaryRep)
      (Z.setting.loopPath D.isLevel.le E) c.toDressedLoopConstants
      (Z.setting.runBounds c Z.run.x E) (Z.setting.cubeSystem.toScales.spacing 0 : ℂ) D.lieInput
      D.newNormalisation D.newLoop :=
  ⟨F, hF⟩

/-- **The data of the same step at another new term** `p` of `ϱ^h_{n+1}`. -/
def withNewIndex (p : (Z.setting.historyDensity (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β
    Z.run.x (n + 1) h).Index) : Z.InductiveStepData Λstar γs c q E n h :=
  { D with newIndex := p }

@[simp]
theorem withNewIndex_newIndex (p : (Z.setting.historyDensity (Z.run.runData ⟨Z.setting,
    Z.setting_eq⟩) Z.run.β Z.run.x (n + 1) h).Index) : (D.withNewIndex p).newIndex = p :=
  rfl

/-- **A flat new term with the trivial marks of the step and the operation** ([WL]
`prop:interior-groups`, `sec:reference-gas`): the term `ℓ₀` of the order `n + 1`
(`ChainRunSetting.exists_trivialMarks_noLargeFields`), as a new index of the same step. -/
theorem exists_trivialMarks_noLargeFields :
    ∃ p, Z.runData.nextMarks (Z.setting.historyForm Z.runData Z.run.β Z.run.x n
        (Nat.le_of_succ_le h)) h
        (Z.setting.historyMarks Z.runData Z.run.β Z.run.x n (Nat.le_of_succ_le h))
        (TubeSetting.historyCoeff Z.run.β Z.run.x n) p = (fun _ ↦ .trivial) ∧
      (D.withNewIndex p).newTerm.label.NoLargeFields := by
  obtain ⟨p, hm, hp⟩ := Z.exists_trivialMarks_noLargeFields (n + 1) h
  rw [Z.setting.historyMarks_succ] at hm
  exact ⟨p, hm, hp⟩

/-- **A flat new term** ([WL] `prop:interior-groups`): the step has a new term without large-field
regions (`exists_trivialMarks_noLargeFields`, without the marks). -/
theorem exists_noLargeFields :
    ∃ p, (D.withNewIndex p).newTerm.label.NoLargeFields :=
  D.exists_trivialMarks_noLargeFields.imp fun _ hp ↦ hp.2

/-- **The flat clause at the new term** ([WL] `prop:old-regions`(ii) at the step `n + 1`): the
regular groups of the form `F` of the new term are regular groups, with the same data
(`FullDressedLoopForm.RegularPartIn`), of a new form (`IsNewForm`) of the same step at a new term
`p` without large-field regions (`withNewIndex`; the data `D.flat` of the plan of the inductive
step).  Several terms of `ϱ^h_{n+1}` may carry the label of `ℓ₀`, so that the flat term is not a
function of `D`. -/
def HasNewFlatRegularPart (F : D.NewForm) : Prop :=
  ∃ p, (D.withNewIndex p).newTerm.label.NoLargeFields ∧
    ∃ F₀, (D.withNewIndex p).IsNewForm F₀ ∧ F.RegularPartIn F₀

/-- **On a flat new term a new form is its own flat witness**. -/
theorem HasNewFlatRegularPart.of_noLargeFields {F : D.NewForm}
    (hp : D.newTerm.label.NoLargeFields) (hF : D.IsNewForm F) : D.HasNewFlatRegularPart F :=
  ⟨D.newIndex, hp, F, hF, .refl F⟩

/-- **The flat clause at the new term is that of the run at the step `n + 1`**
(`TubeSetting.HasFlatRegularPart`), with the normalisation of the new term. -/
theorem HasNewFlatRegularPart.hasFlatRegularPart {F : D.NewForm} (hF : D.HasNewFlatRegularPart F) :
    Z.setting.HasFlatRegularPart (Z.run.runData ⟨Z.setting, Z.setting_eq⟩) Z.run.β Z.run.x
      (Z.setting.ensembleObservable D.isLevel.le E)
      (Z.setting.measurable_ensembleObservable D.isLevel.le E)
      (fun c ↦ E.loops[c].2.toUnitaryRep) (Z.setting.loopPath D.isLevel.le E)
      c.toDressedLoopConstants (Z.setting.runBounds c Z.run.x E)
      (Z.setting.cubeSystem.toScales.spacing 0 : ℂ) D.lieInput D.newNormalisation (n + 1) h
      D.newIndex F :=
  let ⟨p, hp, F₀, hF₀, hreg⟩ := hF
  ⟨p, F₀, hp, hF₀, hreg⟩

end InductiveStepData

end ParameterConstants.ChainRunSetting

end WilsonLoop

end CoreLean
