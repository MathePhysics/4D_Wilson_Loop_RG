module

public import CoreLean.WilsonLoop.Proof.ConstantThresholds
public import CoreLean.WilsonLoop.Proof.HistoryCoreRun
public import CoreLean.WilsonLoop.Proof.RunDensities
public import CoreLean.WilsonLoop.Proof.SharedParameters

/-!
# Estimates of every construction of [WL] beyond a threshold of the constants

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`) proves its estimates along
the run of the construction for constants chosen in the order of `app:constants`: each estimate
imposes lower bounds on the constants which are chosen large, in terms of the earlier stages, an
upper bound `γ_♯` on the coupling of the stopping scale (`sec:cauchy-proof`), and smallness of `γ`,
which is chosen last.  The statements of the estimates of §5–§11 for every construction of [WL]
with the densities of the Core (`Proof/RGInduction.lean`) therefore share one prefix of
quantifiers: there is a threshold `Θ` of the constants (`WLThresholds`), a function of the numbers
of `thm:minimiser`, such that at the settings `P` of the construction, for all constants with the
conditions of `app:conditions` beyond `Θ`, there is a bound `γ_♯¹` such that for every small `γ`
every construction of [WL] with these constants at `γ`, a bound `γ_♯ ≤ γ_♯¹` and the densities of
the Core has the estimate.

This file names the two halves of that prefix, so that each estimate is stated once and the
estimates combine by one lemma each.

## Main definitions

* `ZeroCouplingSetting.ForallWLConstructionsBelow P T C eMc O Hc R Q`: there is a bound `γ_♯¹`
  such that for every small `γ` every construction of [WL] at `P` with the constants `C` at `γ`,
  the numbers `M_c`, `O`, `Hc`, a bound `γ_♯ ≤ γ_♯¹` and the property `R` has `Q`; the estimates
  take for `R` the densities of the Core at the constants `K` and the numbers `F` of its runs
  (`WLConstruction.HasDensities K F`, with `F = p.core` at fixed numbers `p`).
* `ForallWLConstantsBeyond G L R`: there is a threshold `Θ` such that at the settings of the
  construction every choice of the constants with the stage 0 inequalities and the conditions of
  `app:conditions` beyond `Θ` has the property `R`.

* `FixedNumbers`, `RunData.HasFixedNumbers`, `ZeroCouplingSetting.WLConstruction.HasFixedNumbers`:
  the numbers chosen before `γ`, including `CoreRunNumbers G L`. The scalar conditions on the run
  data specify `K_m`, `a_⋆`, `M₀` and `s` on every tube setting.
* `FixedNumbers.runNumbers`, `ParameterConstants.TubeSetting.HasFixedRadii`: the choice of run
  numbers at the reference couplings and the resulting radii on the run data.
* `ZeroCouplingSetting.WLConstruction.HasFixedRunNumbers`: both conditions on every tube setting.
* `ForallFixedNumbersBeyond G L R`: for every large `K_m` there is a threshold such that every
  choice of the constants beyond it has the property `R` at all fixed numbers with this `K_m`.

## Main statements

* `ParameterConstants.TubeSetting.HasFixedRadii.collectionRadii_eq`: the three radii of the
  collection agree at shared scales; `HasFixedRadii.collectionRadii_succ_eq_of_isShift` is the
  form for the runs at two cutoffs, and `HasFixedRadii.rotationRadii_succ_eq_of_isShift` is that
  for the radii of the rotations and of the boundary fields.
* `ZeroCouplingSetting.ForallWLConstructionsBelow.and`: two properties of every construction
  below two bounds hold together below the least of them.
* `ZeroCouplingSetting.ExistsWLConstructionBelow.and_of_forall`: a property of every construction
  with given constants and a small bound `γ_♯` holds for the constructions which exist for every
  small bound.
* `ForallWLConstantsBeyond.and`: two properties of the constants beyond two thresholds hold
  together beyond their supremum (`WLThresholds.admits_sup`).
* `ForallFixedNumbersBeyond.and`: the same for two properties at the fixed numbers.

## Implementation notes

* The property `R` of the constants sees all of them and the setting, so that a statement may
  choose numbers after the constants and before the bound `γ_♯` (for instance the coefficient
  `B_h` of [WL] `prop:large-field-weight`, which `γ_q` is small in terms of).
* The premise `R` of `ForallWLConstructionsBelow` is, for the estimates of [WL] after §4, the
  densities of the Core (`ZeroCouplingSetting.WLConstruction.HasDensities`) at the constants `K` of
  the densities, which these estimates use through `thm:densities`; for the existence
  (`ExistsWLConstructionBelow.and_of_forall`) it is the property which the existence provides.

## References

* [WL] `app:constants`, `app:conditions`, `sec:cauchy-proof`, `thm:densities`,
  `lem:shared-parameters`.
* Core `sec:constants`, `def:step-regions`(vi), `eq:a-star`, `prop:free-data`, `lem:central-bond`,
  `lem:box-cutoffs`.
-/

@[expose] public section

open Filter

open scoped NNReal Topology

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [NeZero N] [CompactSpace G.carrier] {L : ℕ}

/-! ### The numbers fixed before the coupling -/

/-- **The numbers of the run data fixed once for all runs of a construction**: the factor `K_m` of
the second threshold (Core `def:step-regions`(vi)), the constant `a_⋆` of the operations
(`eq:a-star`), the smallness `s` of the box measures and the scale `M₀` of the cut-offs of the
operations, with `K_m ≥ 1` and the other three positive. The factors `f_R`, `f` and `c` of the radii
(Core `def:density`, `lem:collection-depth`) and the numbers for the Core run (`thm:inductive`)
are chosen with them before `γ` ([WL] `app:constants`, Core `sec:labels`).

In the Core `s = c₉ M^{-10}` (`lem:central-bond`, `prop:free-data`) and
`M₀ = max {4 C₁₄ M⁷, 4.4 · 10⁸ √𝗇 B₈ M⁹}` (the remark after `lem:box-cutoffs`), where `c₉`, `B₈` and
`C₁₄` depend on `L` and `G` only (`sec:constants`).  These formulas are not part of the structure:
`RunData.HasCoreNumbers` says them of the run data, for some numbers of the box
(`MinimiserConstants.BoxConstants`), which it alone would allow to change with the tube setting. -/
structure FixedNumbers (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) where
  /-- The factor `K_m` of the second threshold `ϑ_n / K_m`. -/
  Km : ℝ≥0
  one_le_Km : 1 ≤ Km
  /-- The constant `a_⋆` of the operations. -/
  aStar : ℝ
  aStar_pos : 0 < aStar
  /-- The smallness `s` of the critical sets of the box measures. -/
  s : ℝ
  s_pos : 0 < s
  /-- The scale `M₀` of the cut-offs of the operations. -/
  M₀ : ℝ
  M₀_pos : 0 < M₀
  /-- The numbers for Core `thm:inductive`, shared by all tube settings and histories. -/
  core : CoreRunNumbers G L
  /-- Factor for the spaces of the terms a step creates (Core `def:density`). -/
  fR : ℝ
  fR_pos : 0 < fR
  /-- Divisor of the two analytic radii in Core `lem:collection-depth`. -/
  f : ℝ
  f_pos : 0 < f
  /-- Ratio of the third collection radius to the first (Core `lem:collection-depth`). -/
  cρ : ℝ
  cρ_pos : 0 < cρ

/-- **The run data have the numbers `K_m`, `a_⋆`, `s` and `M₀`, the last of the operations at every
order** (Core `def:step-regions`(vi), `eq:a-star`, `lem:central-bond`, `prop:free-data`, the remark
after `lem:box-cutoffs`).  The constants of the estimates may depend on them. -/
structure RunData.HasFixedNumbers {C : CubeSystem} (𝔇 : RunData C G)
    (p : FixedNumbers G L) : Prop where
  /-- The factor of the second threshold is `K_m`. -/
  Km_eq : 𝔇.Km = p.Km
  /-- The constant of the operation of every order is `a_⋆`. -/
  aStar_eq : ∀ j, (𝔇.op j).aStar = p.aStar
  /-- The smallness of the box measures is `s`. -/
  s_eq : 𝔇.s = p.s
  /-- The scale of the cut-offs of the operation of every order is `M₀`. -/
  M₀_eq : ∀ j, (𝔇.op j).M₀ = p.M₀

/-- Run data with prescribed numbers of the run, of the operations and of the box have the fixed
numbers.  `PreCouplingConstants.eventually_exists_isWLRun` gives such run data on all tube settings,
with `s = b.smallness M` and `M₀ = b.cutoffScale N M` for one choice `b` of the numbers of the
box. -/
theorem RunData.HasRunNumbers.hasFixedNumbers {C : CubeSystem} {𝔇 : RunData C G} {R : RunNumbers}
    {p : FixedNumbers G L} (h : 𝔇.HasRunNumbers R) (hR : R.Km = p.Km)
    (hop : 𝔇.c.HasOperationNumbers p.M₀ p.aStar) (hs : 𝔇.s = p.s) : 𝔇.HasFixedNumbers p where
  Km_eq := h.Km_eq.trans hR
  aStar_eq j := (hop j).2
  s_eq := hs
  M₀_eq j := (hop j).1

variable {PC : ParameterConstants L}

/-- Step numbers of the upper history, whose coupling is `ĝ` at every scale
([WL] `eq:tube-couplings`, `def:tube-parameters`, `prop:construction-admissible`). -/
noncomputable def ParameterConstants.TubeSetting.referenceStepNumbers (S : PC.TubeSetting) :
    StepNumbers :=
  (S.parameterSystem fun j ↦ S.tube.upper (S.K - j)).stepNumbers S.ref

/-- The choice of `RunNumbers` for `PreCouplingConstants.eventually_exists_isWLRun`.
Use the radii of Core `lem:collection-depth` and `thm:step-density` at the reference couplings,
continued above `k` as in the Core frame. The conditions on the constants supply the signs
and the range of `θ` required by Core `def:collection`. -/
noncomputable def FixedNumbers.runNumbers (p : FixedNumbers G L)
    {T : TermConstants} {C : PreCouplingConstants L} {eMc : ℕ} {O : OldTestsConstants}
    {K : DensityConstructionConstants} (hK : WLConstantConditions T C eMc O K)
    (S : PC.TubeSetting) : RunNumbers where
  κ := K.κ
  Km := p.Km
  one_le_Km := by exact_mod_cast p.one_le_Km
  fR := p.fR
  rotationRadius := S.referenceStepNumbers.turnRadius S.k K.cθ
  boundaryFieldRadius := S.referenceStepNumbers.bdFieldRadius S.k K.ch
  collection :=
    { ρ₀ := fun i ↦ S.referenceStepNumbers.α₀ (min i S.k) / p.f
      ρ₁ := fun i ↦ S.referenceStepNumbers.α₁ (min i S.k) / p.f
      ρ₂ := fun i ↦ p.cρ * (S.referenceStepNumbers.α₀ (min i S.k) / p.f)
      θ := K.θ
      ρbar₀ := K.ρbar.1
      ρbar₁ := K.ρbar.2.1
      ρbar₂ := K.ρbar.2.2
      ρ₀_pos := fun i ↦ div_pos (S.couplingThreshold_ref_pos PC.Cα₀_pos PC.q₀ _) p.f_pos
      ρ₁_pos := fun i ↦ div_pos (S.couplingThreshold_ref_pos PC.Cα₁_pos PC.q₁ _) p.f_pos
      ρ₂_pos := fun i ↦ mul_pos p.cρ_pos
        (div_pos (S.couplingThreshold_ref_pos PC.Cα₀_pos PC.q₀ _) p.f_pos)
      θ_mem := hK.θ_mem
      ρbar₀_pos := hK.ρbar₀_pos
      ρbar₁_pos := hK.ρbar₁_pos
      ρbar₂_pos := hK.ρbar₂_pos }

/-- Radii on the run data of one tube setting ([WL] `lem:shared-parameters`, Core
`lem:collection-depth`, `thm:step-density`). Only the run data use the upper history for rotation
and boundary radii. The frame of a history uses its own couplings (`StepFrame.IsFor`). -/
structure ParameterConstants.TubeSetting.HasFixedRadii (S : PC.TubeSetting)
    (𝔇 : RunData S.cubeSystem G) (K : DensityConstructionConstants) (p : FixedNumbers G L) :
    Prop where
  /-- The factor `f_R` of the radii `f_R α_{0,n+1}`, `f_R α_{1,n+1}` of the terms which a step
  creates (Core `thm:step-density`(iii)) is the fixed number `p.fR`. -/
  fR_eq : 𝔇.c.fR = p.fR
  /-- The first collection radius is `ρ_{0,i} = α_{0,i} / f` at the reference couplings (Core
  `lem:collection-depth`), continued by its value at `k` above `k`. -/
  ρ₀_eq : ∀ i, 𝔇.c.collection.ρ₀ i = S.referenceStepNumbers.α₀ (min i S.k) / p.f
  /-- The second collection radius is `ρ_{1,i} = α_{1,i} / f` at the reference couplings (Core
  `lem:collection-depth`), continued by its value at `k` above `k`. -/
  ρ₁_eq : ∀ i, 𝔇.c.collection.ρ₁ i = S.referenceStepNumbers.α₁ (min i S.k) / p.f
  /-- The third collection radius is `ρ_{2,i} = c ρ_{0,i}` (Core `lem:collection-depth`), with the
  fixed ratio `c = p.cρ`. -/
  ρ₂_eq : ∀ i, 𝔇.c.collection.ρ₂ i = p.cρ * 𝔇.c.collection.ρ₀ i
  /-- The radii of rotation are `c_θ ĝ_{i-1} / ε_{i-1}` (`StepNumbers.turnRadius`; Core
  `thm:step-density`) at the reference couplings, so they depend on the scale but not on the
  history ([WL] `lem:shared-parameters`(i)). -/
  rotationRadius_eq : 𝔇.c.rotationRadius = S.referenceStepNumbers.turnRadius S.k K.cθ
  /-- The radii of the boundary fields are `c_h ĝ_{i-1}² / ε_{i-1}` (`StepNumbers.bdFieldRadius`;
  Core `thm:step-density`) at the reference couplings ([WL] `lem:shared-parameters`(i)). -/
  boundaryFieldRadius_eq : 𝔇.c.boundaryFieldRadius = S.referenceStepNumbers.bdFieldRadius S.k K.ch

/-- The prescribed numbers give all the reference radii of the run data
([WL] `lem:shared-parameters`, Core `lem:collection-depth`, `thm:step-density`). -/
theorem RunData.HasRunNumbers.hasFixedRadii {S : PC.TubeSetting} {𝔇 : RunData S.cubeSystem G}
    {T : TermConstants} {C : PreCouplingConstants L} {eMc : ℕ} {O : OldTestsConstants}
    {K : DensityConstructionConstants} {hK : WLConstantConditions T C eMc O K}
    {p : FixedNumbers G L} (h : 𝔇.HasRunNumbers (p.runNumbers hK S)) :
    S.HasFixedRadii 𝔇 K p := by
  refine
    { fR_eq := h.fR_eq
      rotationRadius_eq := h.rotationRadius_eq
      boundaryFieldRadius_eq := h.boundaryFieldRadius_eq
      ρ₀_eq := ?_, ρ₁_eq := ?_, ρ₂_eq := ?_ } <;>
    rw [h.collection_eq] <;> exact fun _ ↦ rfl

/-- At shared scales the run data have the same `f_R` and the same three collection radii
([WL] `lem:shared-parameters`(i), Core `lem:collection-depth`). The reference couplings are
assumed equal here. No relation between history-dependent radii is needed. -/
theorem ParameterConstants.TubeSetting.HasFixedRadii.collectionRadii_eq {S T : PC.TubeSetting}
    {d : RunData S.cubeSystem G} {e : RunData T.cubeSystem G}
    {p : FixedNumbers G L} {K : DensityConstructionConstants}
    (hs : S.HasFixedRadii d K p) (ht : T.HasFixedRadii e K p)
    {i j : ℕ} (hi : i ≤ S.k) (hj : j ≤ T.k) (he : S.ref i = T.ref j) :
    d.c.fR = e.c.fR ∧ d.c.collection.ρ₀ i = e.c.collection.ρ₀ j ∧
      d.c.collection.ρ₁ i = e.c.collection.ρ₁ j ∧ d.c.collection.ρ₂ i = e.c.collection.ρ₂ j := by
  rw [hs.fR_eq, ht.fR_eq, hs.ρ₂_eq, ht.ρ₂_eq, hs.ρ₀_eq, ht.ρ₀_eq, hs.ρ₁_eq, ht.ρ₁_eq,
    min_eq_left hi, min_eq_left hj]
  simp only [ParameterConstants.TubeSetting.referenceStepNumbers, ParameterSystem.stepNumbers,
    ParameterConstants.TubeSetting.parameterSystem_α₀,
    ParameterConstants.TubeSetting.parameterSystem_α₁, he, and_self]

/-- **The radii of two runs at a shared scale** ([WL] `lem:shared-parameters`(i), Core
`lem:collection-depth`): `f_R` and the three collection radii of run A at `j ≤ k` are those of
run B at `j + 1`. -/
theorem ParameterConstants.TubeSetting.HasFixedRadii.collectionRadii_succ_eq_of_isShift
    {S S' : PC.TubeSetting} {d : RunData S.cubeSystem G} {e : RunData S'.cubeSystem G}
    {p : FixedNumbers G L} {K : DensityConstructionConstants}
    (hs : S.HasFixedRadii d K p) (ht : S'.HasFixedRadii e K p) (h : S.IsShift S')
    {j : ℕ} (hj : j ≤ S.k) :
    d.c.fR = e.c.fR ∧ d.c.collection.ρ₀ j = e.c.collection.ρ₀ (j + 1) ∧
      d.c.collection.ρ₁ j = e.c.collection.ρ₁ (j + 1) ∧
        d.c.collection.ρ₂ j = e.c.collection.ρ₂ (j + 1) :=
  hs.collectionRadii_eq ht hj (by rw [h.k_eq]; omega) (h.ref_succ j).symm

/-- **The rotation and boundary radii of two runs at a shared scale** ([WL]
`lem:shared-parameters`(i), Core `thm:step-density`): the radius of the rotations and the radius of
the boundary fields of run A at `i ≥ 1` are those of run B at `i + 1`. They are
`c_θ ĝ_{i-1} / ε_{i-1}` and `c_h ĝ_{i-1}² / ε_{i-1}`, so the first order is `i = 1`; above `k + 1`
both runs continue them by their last value. -/
theorem ParameterConstants.TubeSetting.HasFixedRadii.rotationRadii_succ_eq_of_isShift
    {S S' : PC.TubeSetting} {d : RunData S.cubeSystem G} {e : RunData S'.cubeSystem G}
    {p : FixedNumbers G L} {K : DensityConstructionConstants}
    (hs : S.HasFixedRadii d K p) (ht : S'.HasFixedRadii e K p) (h : S.IsShift S')
    {i : ℕ} (hi : 1 ≤ i) :
    d.c.rotationRadius i = e.c.rotationRadius (i + 1) ∧
      d.c.boundaryFieldRadius i = e.c.boundaryFieldRadius (i + 1) := by
  have hmin : min (i + 1 - 1) S'.k = min (i - 1) S.k + 1 := by rw [h.k_eq]; omega
  rw [hs.rotationRadius_eq, ht.rotationRadius_eq, hs.boundaryFieldRadius_eq,
    ht.boundaryFieldRadius_eq]
  simp only [StepNumbers.turnRadius, StepNumbers.bdFieldRadius, hmin,
    ParameterConstants.TubeSetting.referenceStepNumbers, ParameterSystem.stepNumbers,
    ParameterConstants.TubeSetting.parameterSystem_coupling,
    ParameterConstants.TubeSetting.parameterSystem_ε, h.ref_succ, h.tube_eq, h.K_eq,
    Nat.add_sub_add_right, and_self]

namespace ZeroCouplingSetting

variable [NeZero L]

/-- **The run data of the construction have the numbers `K_m`, `a_⋆`, `s` and `M₀` on every tube
setting** ([WL] `app:constants`, `lem:shared-parameters`; Core `sec:constants`).  In particular the
runs at two cutoffs have the same ones.  `RunFamily.IsWLRun` does not say this: it has numbers of
the box on each tube setting. -/
def WLConstruction.HasFixedNumbers {P : ZeroCouplingSetting G L} {T : TermConstants}
    (w : P.WLConstruction T) (p : FixedNumbers G L) : Prop :=
  ∀ S, (w.runFamily.runData S).HasFixedNumbers p

/-- The construction has both the scalar numbers and the reference radii on every tube setting
([WL] `app:constants`, `lem:shared-parameters`, Core `lem:collection-depth`, `thm:step-density`).
An estimate which compares the runs at two cutoffs assumes both parts: by the second, the radii of
the two runs agree at the shared scales (`HasFixedRadii.collectionRadii_succ_eq_of_isShift`,
`HasFixedRadii.rotationRadii_succ_eq_of_isShift`). The scalar part alone suffices for the estimates
of one run (`WLConstruction.HasFixedNumbers`). -/
structure WLConstruction.HasFixedRunNumbers {P : ZeroCouplingSetting G L} {T : TermConstants}
    (w : P.WLConstruction T) (K : DensityConstructionConstants) (p : FixedNumbers G L) :
    Prop where
  /-- The numbers `K_m`, `a_⋆`, `s` and `M₀` of the run data are those of `p`. -/
  hasFixedNumbers : w.HasFixedNumbers p
  /-- `f_R` and the collection, rotation and boundary radii of the run data are those of `p` and `K`
  at the reference couplings of each tube setting. -/
  hasFixedRadii : ∀ S : w.PC.TubeSetting, S.HasFixedRadii (w.runFamily.runData S) K p

/-- **Every construction of [WL] with given constants, a small bound `γ_♯` and the property `R`
has the property `Q`** ([WL] `app:constants`, `sec:cauchy-proof`): there is a bound `γ_♯¹` on the
coupling of the stopping scale such that for every small `γ > 0` every construction of [WL] at `P`
(`ZeroCouplingSetting.WLConstruction`) with the constants `C` at `γ` and the numbers `M_c`, `O`,
`Hc` (`WLConstruction.HasConstants`), a bound `γ_♯ ≤ γ_♯¹` and the property `R` has `Q`.  The
estimates of [WL] after §4 take for `R` the densities of the Core at the constants `K` and the
numbers `F` of its runs (`WLConstruction.HasDensities K F`).  The order is that of [WL]: `γ_♯` is
chosen after the constants and before `γ` (`ExistsWLConstructionBelow` is the existence in the same
order). -/
def ForallWLConstructionsBelow (P : ZeroCouplingSetting G L) (T : TermConstants)
    (C : PreCouplingConstants L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) (R Q : P.WLConstruction T → Prop) : Prop :=
  ∃ γs : StoppingCouplingBound, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ w : P.WLConstruction T,
    w.HasConstants C eMc O Hc γ → w.γsharp ≤ γs → R w → Q w

namespace ForallWLConstructionsBelow

variable {P : ZeroCouplingSetting G L} {T : TermConstants} {C : PreCouplingConstants L}
  {eMc : ℕ} {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {R R' Q Q' : P.WLConstruction T → Prop}

/-- A property which every construction with the property `R` has holds below every bound. -/
theorem of_forall (h : ∀ w : P.WLConstruction T, R w → Q w) :
    P.ForallWLConstructionsBelow T C eMc O Hc R Q :=
  ⟨.const 1 one_pos, .of_forall fun _ w _ _ hw ↦ h w hw⟩

/-- A property which follows from `Q` for the constructions with the property `R`. -/
theorem mono (h : P.ForallWLConstructionsBelow T C eMc O Hc R Q)
    (hQ : ∀ w : P.WLConstruction T, R w → Q w → Q' w) :
    P.ForallWLConstructionsBelow T C eMc O Hc R Q' :=
  let ⟨γs, hγs⟩ := h
  ⟨γs, hγs.mono fun _ h w hw hγ hR ↦ hQ w hR (h w hw hγ hR)⟩

/-- A property of the constructions with the property `R` holds for those with a property `R'`
which implies `R`. -/
theorem mono_left (h : P.ForallWLConstructionsBelow T C eMc O Hc R Q)
    (hR : ∀ w : P.WLConstruction T, R' w → R w) :
    P.ForallWLConstructionsBelow T C eMc O Hc R' Q :=
  let ⟨γs, hγs⟩ := h
  ⟨γs, hγs.mono fun _ h w hw hγ hR' ↦ h w hw hγ (hR w hR')⟩

/-- **Two properties of every construction below two bounds hold together below the least of
them** ([WL] `sec:cauchy-proof`: `γ_♯(c)` is the least of the requirements). -/
theorem and (h : P.ForallWLConstructionsBelow T C eMc O Hc R Q)
    (h' : P.ForallWLConstructionsBelow T C eMc O Hc R Q') :
    P.ForallWLConstructionsBelow T C eMc O Hc R fun w ↦ Q w ∧ Q' w := by
  obtain ⟨γs, hγs⟩ := h
  obtain ⟨γs', hγs'⟩ := h'
  refine ⟨γs ⊓ γs', ?_⟩
  filter_upwards [hγs, hγs'] with γ h h' w hw hγ hR
  exact ⟨h w hw (hγ.trans inf_le_left) hR, h' w hw (hγ.trans inf_le_right) hR⟩

end ForallWLConstructionsBelow

namespace ExistsWLConstructionBelow

variable {P : ZeroCouplingSetting G L} {T : TermConstants} {CW : ℝ}
  {Φ : PreCouplingConstants L → ℕ → OldTestsConstants → HistoryPlaquetteConstants → Prop}
  {Q Q' : P.WLConstruction T → Prop}

/-- **A property of every construction with given constants and a small bound `γ_♯` holds for the
constructions which exist for every small bound.**  If, for all constants `C` with the stage 0
inequalities and all numbers `M_c`, `O`, `Hc` which satisfy `Φ`, every construction of [WL] at `P`
with these constants, a small bound `γ_♯`, a small `γ` and the property `Q` has the property `Q'`
(`ForallWLConstructionsBelow`), then the constructions with `Q` for every small bound have `Q` and
`Q'` for every small bound: below the least of the two bounds.  This is how the existence of the
construction and the estimates of [WL] for every construction combine ([WL] `app:constants`:
`γ_♯` is chosen after the constants and before `γ`). -/
theorem and_of_forall (h : P.ExistsWLConstructionBelow T CW Φ Q)
    (hQ : ∀ C : PreCouplingConstants L, C.toConstructionExponents.IsStageZero →
      ∀ (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants), Φ C eMc O Hc →
      P.ForallWLConstructionsBelow T C eMc O Hc Q Q') :
    P.ExistsWLConstructionBelow T CW Φ fun w ↦ Q w ∧ Q' w := by
  obtain ⟨C, eMc, O, Hc, γs₀, hCW, hstage, hΦ, hC⟩ := h
  obtain ⟨γs₁, hγs₁⟩ := hQ C hstage eMc O Hc hΦ
  refine ⟨C, eMc, O, Hc, γs₀ ⊓ γs₁, hCW, hstage, hΦ, fun γs hγs ↦ ?_⟩
  refine (hC γs (hγs.trans inf_le_left)).and_of_eventually ?_
  filter_upwards [hγs₁] with γ h₁ w hw hwγs hQw
  exact h₁ w hw (hwγs.trans_le (hγs.trans inf_le_right)) hQw

end ExistsWLConstructionBelow

end ZeroCouplingSetting

variable (G L) in
/-- **Every choice of the constants of the construction beyond a threshold has the property `R`**
([WL] `app:constants`, `app:conditions`): there is a threshold `Θ` on the constants
(`WLThresholds`), a function of the log radius and the numbers of `thm:minimiser`, such that at the
settings `P` of the construction (`ZeroCouplingSetting.wlRegime`), for all constants `T` of the
terms, `C` with the stage 0 inequalities, `M_c`, `O`, `Hc` and `K` of the construction which
satisfy the conditions of [WL] `app:conditions` (`WLConstantConditions`) and are beyond the
threshold of `P` (`WLThresholds.Admits`), the property `R` holds.

The thresholds are chosen before the setting `P`: the exponent of the block size of the constants
of a construction is the number `e` of `P`, so a threshold of the block size chosen after `P` could
exceed it at every rate (`Proof/RGInduction.lean`, module docstring).  The estimates of [WL] are
`R = fun P T C eMc O Hc K ↦ P.ForallWLConstructionsBelow T C eMc O Hc R' Q` with
`R' = fun w ↦ ∃ F, w.HasDensities K F`, and with numbers chosen in between where the source chooses
them after the constants and before `γ_♯`; those which depend on the numbers `F` of the Core runs
are stated with `ForallFixedNumbersBeyond` and `F = p.core`. -/
def ForallWLConstantsBeyond
    (R : ZeroCouplingSetting G L → TermConstants → PreCouplingConstants L → ℕ →
      OldTestsConstants → HistoryPlaquetteConstants → DensityConstructionConstants → Prop) :
    Prop :=
  ∃ Θ : (Σ r, MinimiserConstants G r L) → WLThresholds,
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∀ (T : TermConstants) (C : PreCouplingConstants L),
      C.toConstructionExponents.IsStageZero → ∀ (eMc : ℕ) (O : OldTestsConstants)
        (Hc : HistoryPlaquetteConstants) (K : DensityConstructionConstants),
        WLConstantConditions T C eMc O K → (Θ ⟨P.r, P.K⟩).Admits C eMc O K →
          R P T C eMc O Hc K

namespace ForallWLConstantsBeyond

variable {R R' : ZeroCouplingSetting G L → TermConstants → PreCouplingConstants L → ℕ →
  OldTestsConstants → HistoryPlaquetteConstants → DensityConstructionConstants → Prop}

/-- A property of all constants with the conditions of [WL] holds beyond a threshold: any
threshold serves, and the proof takes the default one. -/
theorem of_forall (h : ∀ P T C eMc O Hc K, WLConstantConditions T C eMc O K → R P T C eMc O Hc K) :
    ForallWLConstantsBeyond G L R :=
  ⟨default, Filter.Eventually.of_forall fun P T C _ eMc O Hc K hc _ ↦ h P T C eMc O Hc K hc⟩

/-- A property which follows from `R` for the constants with the conditions of [WL]. -/
theorem mono (h : ForallWLConstantsBeyond G L R)
    (hR : ∀ P T C eMc O Hc K, WLConstantConditions T C eMc O K →
      R P T C eMc O Hc K → R' P T C eMc O Hc K) :
    ForallWLConstantsBeyond G L R' :=
  let ⟨Θ, hΘ⟩ := h
  ⟨Θ, hΘ.mono fun P h T C hC eMc O Hc K hc hΘ ↦ hR P T C eMc O Hc K hc (h T C hC eMc O Hc K hc hΘ)⟩

/-- **Two properties of the constants beyond two thresholds hold together beyond their supremum**
(`WLThresholds.admits_sup`): the conditions of two estimates of [WL] on the constants are met
together. -/
theorem and (h : ForallWLConstantsBeyond G L R) (h' : ForallWLConstantsBeyond G L R') :
    ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
      R P T C eMc O Hc K ∧ R' P T C eMc O Hc K := by
  obtain ⟨Θ, hΘ⟩ := h
  obtain ⟨Θ', hΘ'⟩ := h'
  refine ⟨fun σ ↦ Θ σ ⊔ Θ' σ, ?_⟩
  filter_upwards [hΘ, hΘ'] with P h h' T C hC eMc O Hc K hc hadm
  exact ⟨h T C hC eMc O Hc K hc hadm.of_sup_left, h' T C hC eMc O Hc K hc hadm.of_sup_right⟩

end ForallWLConstantsBeyond

/-- **All constants beyond a threshold, and all fixed numbers with `K_m` large** ([WL]
`app:constants`; Core `def:step-regions`(vi), `eq:a-star`, `sec:constants`): there is a bound `K₀`
such that for every `K_m ≥ K₀` there is a threshold of the constants (`ForallWLConstantsBeyond`,
which may depend on `K_m`) beyond which the property `R` holds at all `p : FixedNumbers G L`
with this `K_m`, including every choice of the numbers of Core `thm:inductive`.

The Core takes `K_m = max {1, 8 √N B₇² N_δ², 8 C_W}`, and its estimates use this lower bound
(`lem:inner-mean`, `lem:mean-admissible`); its numbers depend on `L` and `G` only, and so may `K₀`.
Here the remaining numbers, including `p.core`, come after the constants and before the bound
`γ_♯` which `R` chooses, so `γ_♯` may depend on them and the threshold may not. The sources
fix `a_⋆` before `κ₀`, `E₀`, `A₀`, `A₁`, `C^α_0`, and `s` and `M₀` with the block size `M`. -/
def ForallFixedNumbersBeyond (G : GaugeGroup N) [CompactSpace G.carrier] (L : ℕ) [NeZero L]
    (R : ZeroCouplingSetting G L → TermConstants → PreCouplingConstants L → ℕ →
      OldTestsConstants → HistoryPlaquetteConstants → DensityConstructionConstants →
      FixedNumbers G L → Prop) : Prop :=
  ∃ K₀ : ℝ≥0, ∀ Km : ℝ≥0, K₀ ≤ Km → ForallWLConstantsBeyond G L fun P T C eMc O Hc K ↦
    ∀ p : FixedNumbers G L, p.Km = Km → R P T C eMc O Hc K p

/-- A property of the constants beyond a threshold holds at all fixed numbers. -/
theorem ForallWLConstantsBeyond.forallFixedNumbersBeyond [NeZero L]
    {R : ZeroCouplingSetting G L → TermConstants → PreCouplingConstants L → ℕ →
      OldTestsConstants → HistoryPlaquetteConstants → DensityConstructionConstants → Prop}
    (h : ForallWLConstantsBeyond G L R) :
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K _ ↦ R P T C eMc O Hc K :=
  ⟨0, fun _ _ ↦ h.mono fun _ _ _ _ _ _ _ _ h _ _ ↦ h⟩

namespace ForallFixedNumbersBeyond

variable [NeZero L]
  {R R' : ZeroCouplingSetting G L → TermConstants → PreCouplingConstants L → ℕ →
    OldTestsConstants → HistoryPlaquetteConstants → DensityConstructionConstants →
    FixedNumbers G L → Prop}

/-- Pass the stage-zero conditions of [WL] `app:constants` to the implication as well
as the conditions on the later constants. -/
theorem mono_of_isStageZero (h : ForallFixedNumbersBeyond G L R)
    (hR : ∀ P T (C : PreCouplingConstants L) eMc O Hc K p, C.toConstructionExponents.IsStageZero →
      WLConstantConditions T C eMc O K → R P T C eMc O Hc K p → R' P T C eMc O Hc K p) :
    ForallFixedNumbersBeyond G L R' := by
  obtain ⟨K₀, h⟩ := h
  refine ⟨K₀, fun Km hKm ↦ ?_⟩
  obtain ⟨Θ, hΘ⟩ := h Km hKm
  refine ⟨Θ, hΘ.mono fun P h T C hC eMc O Hc K hc hadm p hp ↦ ?_⟩
  exact hR P T C eMc O Hc K p hC hc (h T C hC eMc O Hc K hc hadm p hp)

/-- A property which follows from `R` for the constants with the conditions of [WL]. -/
theorem mono (h : ForallFixedNumbersBeyond G L R)
    (hR : ∀ P T C eMc O Hc K p, WLConstantConditions T C eMc O K →
      R P T C eMc O Hc K p → R' P T C eMc O Hc K p) :
    ForallFixedNumbersBeyond G L R' :=
  h.mono_of_isStageZero fun P T C eMc O Hc K p _ ↦ hR P T C eMc O Hc K p

/-- Two properties hold together for `K_m` beyond the larger of their bounds. -/
theorem and (h : ForallFixedNumbersBeyond G L R) (h' : ForallFixedNumbersBeyond G L R') :
    ForallFixedNumbersBeyond G L fun P T C eMc O Hc K p ↦
      R P T C eMc O Hc K p ∧ R' P T C eMc O Hc K p := by
  obtain ⟨K₀, h⟩ := h
  obtain ⟨K₀', h'⟩ := h'
  refine ⟨K₀ ⊔ K₀', fun Km hKm ↦
    ((h Km (le_sup_left.trans hKm)).and (h' Km (le_sup_right.trans hKm))).mono ?_⟩
  exact fun _ _ _ _ _ _ _ _ h p hp ↦ ⟨h.1 p hp, h.2 p hp⟩

end ForallFixedNumbersBeyond

end WilsonLoop

end CoreLean
