module

public import CoreLean.WilsonLoop.Core.TrivialTerm
public import CoreLean.WilsonLoop.Proof.HistoryDensity
public import CoreLean.WilsonLoop.Proof.OperationData
public import CoreLean.WilsonLoop.Proof.Observable
public import CoreLean.WilsonLoop.Proof.RecoveredStepFactor
public import CoreLean.WilsonLoop.Proof.TubeSettingCover
public import CoreLean.WilsonLoop.Proof.ContinuousFlatSum

/-!
# The conditional words of the run and the recovered step factors — [WL] `eq:recover-step`

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, the paragraph "Recovery of
the step factor" before `eq:recover-step`) reads the step factor `κ_j(C, χ)` off the ratio
`D(C, T)` "of consecutive conditional words on the flat trivial label before division by the loop
factors", with the squares of side `m d`, `d = L⁴ M R_{j-1}` in traversals of the order `j - 1`.
The word of the order `j` is the flat value of the dressed loop (`lem:flat-values`,
`eq:flat-value-ratio`),

`Ŵ_j(C, χ; T) = N_j[W_χ(C)](1; ℓ₀) / N_j[1](1; ℓ₀)`,

with `N_j[F](1; ℓ₀)` "the density, with respect to the Haar measure of `V_j`, of the part of it
which carries the label `ℓ₀`, at `V_j = 1`" (Supplement `S-prop:flat-values`), `N_j[F]` the density
formed from `F ϱ₀` by the operations of the first `j` steps on `T`.  This file defines these words
for the run of a tube on the tori of the chain `𝔗_∞` and pins the ratios and the units of
`RGConstruction.HasRecoveredStepFactorsAt` to them.

## Main definitions

* `Loop.cast`: a loop along an equality of the sizes of the lattice.
* `ParameterConstants.TubeSetting.loopObservable`: `W_χ(C) = χ(U(C))` of one loop of the lattice of
  the order `j`, read on the fine lattice.
* `ParameterConstants.TubeSetting.conditionalWord`: `N_n[W](1; ℓ₀) / N_n[1](1; ℓ₀)` for the run of a
  history (`Density.labelValue` of `numeratorDensity` and `historyDensity` at the label
  `Label.top` of `ℓ₀`).
* `ParameterConstants.IsStepSetting`, `ParameterConstants.IsChainTorus`: the tube settings and the
  tori of the chain whose grids fit through order `j + 1`, read on their lattice of the order `j`.
* `ParameterConstants.ChainRun`: the run of the construction for a tube and a cutoff on every torus
  of the chain, with run data of the tube.
* `ChainRun.words`, `ChainRun.wordRatio`: the words of the run on the loops of the lattice of the
  order `j` of these tori, and the ratio `D` of those of the orders `j + 1`
  and `j`.
* `ParameterConstants.squareUnit`: `d = L⁴ M R_{j-1}`.
* `ChainRun.IsFlatAtStep`: the grid and dilation tests on the word ratio for one step.
* `RGConstruction.IsChainLoopAt`: the loops whose torus is a torus of the chain at every step.
* `RGConstruction.IsLevelChainLoopAt`: those of them on the lattice of a level, which has more than
  two sites per side.
* `RGConstruction.HasRunRecoveredStepFactorsAt`: on the loops of the chain at a level,
  `HasRecoveredStepFactorsAt` with the ratios and the units of the run.
* `ParameterConstants.ChainRun.recoveredStepFactor`: the step factor recovered from the words of
  the run (`eq:recover-step`), which the predicate makes the step factor of the construction
  (`RGConstruction.HasRunRecoveredStepFactorsAt.stepFactor_eq`).

## Main statements

* `TubeSetting.conditionalWord_eq_carriedLoop`, `TubeSetting.conditionalWord_eq_divIntegrand`: when
  a single term carries the label of `ℓ₀` and has no integrations, the word is its carried loop
  `N_n / ϱ_n` at the field over `V_n = 1`.
* `ChainRun.exists_eq`: runs exist with any coefficients and history, given run data of the tube.
* `IsStepSetting.cover`, `IsChainTorus.pow_mul`: the covers of a torus of the chain are tori of the
  chain.
* `ChainRun.words_cellNum`: the words on the torus of a tube setting are its conditional words.
* `FlowData.hasRunRecoveredStepFactorsAt_rgConstructionOfSteps`: the predicate holds for the step
  coefficients with which the ratios of the run factorise (non-vacuity).

## Implementation notes

* **Before division by the loop factors.**  The conditional word of [WL] is the flat value `Ŵ_j`,
  which is `κ^{(j)}(C, χ) e^{E_{const,j}}` (`eq:flat-value`).  The ratio of the orders `j` and
  `j - 1` is `κ_j(C, χ) e^{E_{const,j} - E_{const,j-1}}`: the loop factors `κ^{(j)}` and
  `κ^{(j-1)}` do not cancel, they differ by the step factor `κ_j` which the recovery reads.
  Dividing by them first would leave only the constants of the scalar exponents.
* **The trivial part, not one term.**  The word reads the part of the densities with the label of
  `ℓ₀`, which may be carried by several terms of the Lean densities (`Density.labelPart`); then it
  is the quotient of the sums, not the carried loop of one term.  With a single such term without
  integrations it is that term's carried loop at the reference field
  (`conditionalWord_eq_carriedLoop`), which is [WL]'s reading ("on the trivial term the operation
  `𝐓_j` holds no integrations").  The operation gives the label of `ℓ₀` also to terms with large
  fields all of whose components it treats (`Proof/TrivialTermValue.lean`), so the hypothesis of
  uniqueness fails at the orders at which the operation is active.
* **The denominator.**  `N_n[1](1; ℓ₀)` exists and is positive if the density of the part has a
  representative continuous at `V_n = 1` (`HasContinuousFlatSum.exists_hasLabelValue_pos`).
* **The tori.**  The tori of the chain are those of the tube settings: their lattice of the order
  `j` has `2 L^{m_𝕋 + k - j}` sites per side.  The words of the step `j + 1` are read on the tube
  settings of the order `k = j + 1` (the grids fit), both orders on the same
  setting; on the other sizes the functional is `0`, and `HasRunRecoveredStepFactorsAt` speaks
  only of the loops on the tori of the chain at a level (`IsLevelChainLoopAt`).
* **What is still free.**  The coefficients `β` and the history `x` of the run are fields of
  `ChainRun`; the construction pins them (`β = historyStepBeta + β^c`, `x` the flow with
  `g_K = ḡ`, [WL] `def:construction`) with the running coupling of the RG construction.

## References

* [WL] the paragraph before `eq:recover-step`, `lem:flat-values`, `eq:flat-value`,
  `eq:flat-value-ratio`, `def:construction`, `sec:flow-coefficients`, `def:dressed-loop`.
* Supplement `S-prop:flat-values`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-! ### Loops along an equality of sizes -/

namespace Loop

variable {n n' : ℕ}

/-- A loop of the lattice with `n` sites per side as a loop of the lattice with `n' = n` sites per
side. -/
def cast (h : n = n') (C : Loop n) : Loop n' := h ▸ C

@[simp]
theorem cast_rfl (C : Loop n) : C.cast rfl = C := rfl

end Loop

/-! ### The conditional words of a run -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) {G : GaugeGroup N}
  [CompactSpace G.carrier] [NeZero N]

/-- The fine lattice is `L^j` times finer than the lattice of the order `j ≤ m_𝕋 + k`. -/
theorem cellNum_zero_eq_pow_mul {j : ℕ} (hj : j ≤ S.mT + S.k) :
    S.cubeSystem.cellNum 0 = L ^ j * S.cubeSystem.cellNum j :=
  S.cubeSystem.cellNum_zero.trans (S.cubeSystem.L_pow_mul_cellNum hj).symm

/-- **The observable of one loop read at the order `j`** ([WL] `eq:ensemble-observable` for a single
loop): `W_χ(C)(V₀) = χ(U(C))`, the loop `C` of the lattice of the order `j` read on the fine
lattice, `L^j` times finer (`Loop.hol`). -/
def loopObservable (π : Irrep G) {j : ℕ} (hj : j ≤ S.mT + S.k) (C : Loop (S.cubeSystem.cellNum j))
    (V : GField G (S.cubeSystem.cellNum 0)) : ℂ :=
  π.character (C.hol (L ^ j) (V.cast (S.cellNum_zero_eq_pow_mul hj)))

omit [CompactSpace G.carrier] [NeZero N] in
theorem continuous_loopObservable (π : Irrep G) {j : ℕ} (hj : j ≤ S.mT + S.k)
    (C : Loop (S.cubeSystem.cellNum j)) : Continuous (S.loopObservable π hj C) :=
  (C.continuous_character_hol π (L ^ j)).comp (GField.continuous_cast _)

omit [CompactSpace G.carrier] [NeZero N] in
theorem measurable_loopObservable (π : Irrep G) {j : ℕ} (hj : j ≤ S.mT + S.k)
    (C : Loop (S.cubeSystem.cellNum j)) : Measurable (S.loopObservable π hj C) :=
  (S.continuous_loopObservable π hj C).measurable

omit [CompactSpace G.carrier] [NeZero N] in
/-- The observable of a loop has modulus at most one. -/
theorem norm_loopObservable_le_one (π : Irrep G) {j : ℕ} (hj : j ≤ S.mT + S.k)
    (C : Loop (S.cubeSystem.cellNum j)) (V : GField G (S.cubeSystem.cellNum 0)) :
    ‖S.loopObservable π hj C V‖ ≤ 1 :=
  π.norm_character_le_one _

variable (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
  (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W)

/-- **The conditional word of the order `n`** of an observable `W` ([WL] `lem:flat-values`,
`eq:flat-value-ratio`; the paragraph before `eq:recover-step`): `N_n[W](1; ℓ₀) / N_n[1](1; ℓ₀)`,
the values at `V_n = 1` of the parts with the label of `ℓ₀` (`Label.top`) of the numerator
`N_n = numeratorDensity` and of the density `ϱ^h_n = historyDensity` of the run
(`Density.labelValue`). -/
def conditionalWord (n : ℕ) (hn : n ≤ S.k) : ℂ :=
  (S.numeratorDensity 𝔇 β x W hW n hn).labelValue (Label.top S.cubeSystem n hn) 1 /
    (S.historyDensity 𝔇 β x n hn).labelValue (Label.top S.cubeSystem n hn) 1

variable {S 𝔇 β x W hW} {n : ℕ} {hn : n ≤ S.k} {i₀ : (S.historyDensity 𝔇 β x n hn).Index}
  (e : ((S.historyDensity 𝔇 β x n hn).term i₀).Field ≃ᵐ GField G (S.cubeSystem.cellNum n))

/-- **The conditional word is the carried loop of the trivial term at the reference field** ([WL]
`eq:flat-value-ratio`, the proof of `lem:flat-values`: "on the trivial term the operation `𝐓_j`
holds no integrations"): if one term `i₀` of `ϱ^h_n` carries the label of `ℓ₀` and its block field
is a measure-preserving coordinate `e` of its fields, and its integrand and that of `N_n` are
integrable and continuous at `V_n = 1`, with a nonzero integrand there, the word is the carried
loop of `i₀` at the field over `V_n = 1`. -/
theorem conditionalWord_eq_carriedLoop
    (h : ∀ i, ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn ↔ i = i₀)
    (he : ∀ y, ((S.historyDensity 𝔇 β x n hn).term i₀).toBlock y = e y)
    (hμ : MeasurePreserving e ((S.historyDensity 𝔇 β x n hn).term i₀).measure
      (haarField G (S.cubeSystem.cellNum n)))
    (hF : Integrable ((S.historyDensity 𝔇 β x n hn).term i₀).integrand
      ((S.historyDensity 𝔇 β x n hn).term i₀).measure)
    (hFW : Integrable ((S.numeratorDensity 𝔇 β x W hW n hn).term i₀).integrand
      ((S.historyDensity 𝔇 β x n hn).term i₀).measure)
    (hc : ContinuousAt (fun V ↦ ((S.historyDensity 𝔇 β x n hn).term i₀).integrand (e.symm V)) 1)
    (hcW : ContinuousAt
      (fun V ↦ ((S.numeratorDensity 𝔇 β x W hW n hn).term i₀).integrand (e.symm V)) 1)
    (h0 : ((S.historyDensity 𝔇 β x n hn).term i₀).integrand (e.symm 1) ≠ 0) :
    S.conditionalWord 𝔇 β x W hW n hn = S.carriedLoop 𝔇 β x W hW n hn i₀ (e.symm 1) := by
  rw [conditionalWord, Density.labelValue_eq_of_unique _ h e he hμ hF hc,
    Density.labelValue_eq_of_unique (S.numeratorDensity 𝔇 β x W hW n hn) h e he hμ hFW hcW]
  exact (S.carriedLoop_eq_div 𝔇 β x W hW n hn i₀ h0).symm

/-- **The conditional word as the quotient of the integrands of `N_n` and `ϱ^h_n`** on the trivial
term at the reference field (`ExpansionTerm.divIntegrand`), under the hypotheses of
`conditionalWord_eq_carriedLoop`. -/
theorem conditionalWord_eq_divIntegrand
    (h : ∀ i, ((S.historyDensity 𝔇 β x n hn).term i).label = Label.top S.cubeSystem n hn ↔ i = i₀)
    (he : ∀ y, ((S.historyDensity 𝔇 β x n hn).term i₀).toBlock y = e y)
    (hμ : MeasurePreserving e ((S.historyDensity 𝔇 β x n hn).term i₀).measure
      (haarField G (S.cubeSystem.cellNum n)))
    (hF : Integrable ((S.historyDensity 𝔇 β x n hn).term i₀).integrand
      ((S.historyDensity 𝔇 β x n hn).term i₀).measure)
    (hFW : Integrable ((S.numeratorDensity 𝔇 β x W hW n hn).term i₀).integrand
      ((S.historyDensity 𝔇 β x n hn).term i₀).measure)
    (hc : ContinuousAt (fun V ↦ ((S.historyDensity 𝔇 β x n hn).term i₀).integrand (e.symm V)) 1)
    (hcW : ContinuousAt
      (fun V ↦ ((S.numeratorDensity 𝔇 β x W hW n hn).term i₀).integrand (e.symm V)) 1)
    (h0 : ((S.historyDensity 𝔇 β x n hn).term i₀).integrand (e.symm 1) ≠ 0) :
    S.conditionalWord 𝔇 β x W hW n hn =
      ((S.historyDensity 𝔇 β x n hn).term i₀).divIntegrand
        ((S.numeratorDensity 𝔇 β x W hW n hn).term i₀).integrand (e.symm 1) := by
  rw [conditionalWord_eq_carriedLoop e h he hμ hF hFW hc hcW h0,
    S.carriedLoop_eq_div 𝔇 β x W hW n hn i₀ h0]
  rfl

/-- **A tube setting is determined by its tube, cutoff, order and the size of its lattice of an
order `j ≤ k`**: the side `2 L^{m_𝕋 + k - j}` determines `m_𝕋`. -/
theorem eq_of_cellNum_eq {S S' : PC.TubeSetting} (htube : S.tube = S'.tube) (hK : S.K = S'.K)
    (hk : S.k = S'.k) {j : ℕ} (hj : j ≤ S.k)
    (h : S.cubeSystem.cellNum j = S'.cubeSystem.cellNum j) : S = S' := by
  have hL : 2 ≤ L := by have := S.cubeSystem.three_le_L; simp only [cubeSystem_L] at this; omega
  have hm : S.mT = S'.mT := by
    have h' : 2 * L ^ (S.mT + S.k - j) = 2 * L ^ (S'.mT + S'.k - j) := h
    have := Nat.pow_right_injective hL (Nat.eq_of_mul_eq_mul_left (by norm_num) h')
    omega
  cases S
  cases S'
  simp_all

end ParameterConstants.TubeSetting

/-! ### The run on the tori of the chain -/

namespace ParameterConstants

variable {L : ℕ} {PC : ParameterConstants L}

/-- **The tube settings of the step `j + 1` on a torus**: the tube settings of the tube and the
cutoff of the order `j + 1` whose lattice of the order `j` has `p` sites per side. -/
def IsStepSetting (tube : Tube PC.toTubeClass) (K j p : ℕ) (S : PC.TubeSetting) : Prop :=
  S.tube = tube ∧ S.K = K ∧ S.k = j + 1 ∧ S.cubeSystem.cellNum j = p

/-- **The tori of the chain with grids fitting through order `j + 1`** ([WL] `def:construction`,
`sec:flow-coefficients`). A tube setting of that order for the given tube and cutoff has
`p = 2 L^{m_𝕋 + 1}` sites per side at order `j`. The stronger size condition for admission
(`TubeSetting.Admits`) is separate. -/
def IsChainTorus (tube : Tube PC.toTubeClass) (K j p : ℕ) : Prop :=
  ∃ S : PC.TubeSetting, IsStepSetting tube K j p S

variable {tube : Tube PC.toTubeClass} {K : ℕ}

theorem IsStepSetting.le_mT_add_k {j p : ℕ} {S : PC.TubeSetting}
    (h : IsStepSetting tube K j p S) : j ≤ S.mT + S.k := by
  rw [h.2.2.1]
  omega

/-- **The covers of a tube setting of the step are tube settings of the step**: the cover `L^c 𝕋`
(`TubeSetting.cover`) has `L^c` times as many sites per side at the order `j`. -/
theorem IsStepSetting.cover {j p : ℕ} {S : PC.TubeSetting} (h : IsStepSetting tube K j p S)
    (c : ℕ) : IsStepSetting tube K j (L ^ c * p) (S.cover c) :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2 ▸ S.cellNum_cover c h.le_mT_add_k⟩

/-- **The covers of a torus of the chain are tori of the chain**: the torus `L^c T` of the tube
setting with the side `2 L^{m_𝕋 + c}` (`TubeSetting.cover`). -/
theorem IsChainTorus.pow_mul {j p : ℕ} (h : IsChainTorus tube K j p) (c : ℕ) :
    IsChainTorus tube K j (L ^ c * p) :=
  let ⟨S, hS⟩ := h
  ⟨S.cover c, hS.cover c⟩

variable (PC) (G : GaugeGroup N) [CompactSpace G.carrier] [NeZero N]

/-- **The run of the construction for a tube and a cutoff on the tori of the chain** ([WL]
`def:construction`: "the densities of the construction on a torus of `𝔗_∞` are defined up to the
last step which the torus admits"; `sec:flow-coefficients`): the coefficients `β`, the history `x`,
and run data of the tube (`TubeSetting.IsRunData`) on every tube setting of the tube and the
cutoff.  The construction pins `β` and `x` (see the module docstring). -/
structure ChainRun (tube : Tube PC.toTubeClass) (K : ℕ) where
  /-- The coefficients `β j x` of the step `j + 1` of a history `x`. -/
  β : ℕ → (ℕ → ℝ) → ℝ
  /-- The history `x_j = g_j⁻²` of the run. -/
  x : ℕ → ℝ
  /-- The run data on the torus of every tube setting of the tube and the cutoff. -/
  runData : (S : {S : PC.TubeSetting // S.tube = tube ∧ S.K = K}) → RunData S.1.cubeSystem G
  /-- The run data are those of the tube ([WL] `def:tube-parameters`, `def:depth`). -/
  isRunData : ∀ S : {S : PC.TubeSetting // S.tube = tube ∧ S.K = K}, S.1.IsRunData (runData S)

variable {PC G}

namespace ChainRun

/-- **Runs exist** (non-vacuity of `ChainRun`): if every tube setting of the tube and the cutoff
has run data of its tube (`TubeSetting.exists_isRunData`), there is a run with any coefficients
and history. -/
theorem exists_eq (h : ∀ S : PC.TubeSetting, S.tube = tube → S.K = K → ∃ 𝔇, S.IsRunData (G := G) 𝔇)
    (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) : ∃ R : PC.ChainRun G tube K, R.β = β ∧ R.x = x :=
  ⟨⟨β, x, fun S ↦ (h S.1 S.2.1 S.2.2).choose, fun S ↦ (h S.1 S.2.1 S.2.2).choose_spec⟩, rfl, rfl⟩

variable (R : PC.ChainRun G tube K)

/-- **The conditional word of the order `n` of a loop read at the order `j`** on the torus of a
tube setting (`TubeSetting.conditionalWord` of `TubeSetting.loopObservable`). -/
def loopWord (S : PC.TubeSetting) (hS : S.tube = tube ∧ S.K = K) (π : Irrep G) {j : ℕ}
    (hj : j ≤ S.mT + S.k) (C : Loop (S.cubeSystem.cellNum j)) (n : ℕ) (hn : n ≤ S.k) : ℂ :=
  S.conditionalWord (R.runData ⟨S, hS⟩) R.β R.x (S.loopObservable π hj C)
    (S.measurable_loopObservable π hj C) n hn

open scoped Classical in
/-- **The words of the run read at the order `j`** ([WL], the paragraph before `eq:recover-step`):
on the loops `C` of the lattice of the order `j` of a torus with grids fitting through order `j + 1`
(`IsChainTorus`), with `p` sites per side, the conditional word of the order `n ≤ j + 1` on that
torus (`loopWord`); `0` on the other sizes and orders. -/
def words (π : Irrep G) (j : ℕ) : ℕ → LoopFunctional := fun n p C ↦
  if h : IsChainTorus tube K j p then
    if hn : n ≤ j + 1 then
      R.loopWord h.choose ⟨h.choose_spec.1, h.choose_spec.2.1⟩ π h.choose_spec.le_mT_add_k
        (C.cast h.choose_spec.2.2.2.symm) n (h.choose_spec.2.2.1 ▸ hn)
    else 0
  else 0

/-- **The ratio of the words of the run of the orders `j + 1` and `j`** ([WL], `D(C, T)` of the
paragraph before `eq:recover-step`, which serves the step `j + 1`). -/
def wordRatio (π : Irrep G) (j : ℕ) : LoopFunctional :=
  LoopFunctional.consecutive (R.words π j) j

/-- **The words on the torus of a tube setting are its conditional words**: the tube setting of
the run of the order `j + 1` is the only one with its lattice of the order `j`
(`TubeSetting.eq_of_cellNum_eq`). -/
theorem words_cellNum (π : Irrep G) {j : ℕ} {S : PC.TubeSetting}
    (hS : IsStepSetting tube K j (S.cubeSystem.cellNum j) S)
    (C : Loop (S.cubeSystem.cellNum j)) {n : ℕ} (hn : n ≤ j + 1) :
    R.words π j n (S.cubeSystem.cellNum j) C =
      R.loopWord S ⟨hS.1, hS.2.1⟩ π hS.le_mT_add_k C n (hS.2.2.1 ▸ hn) := by
  have hex : IsChainTorus tube K j (S.cubeSystem.cellNum j) := ⟨S, hS⟩
  rw [words, dite_eq_left hex, dite_eq_left hn]
  have key : ∀ S' (hS' : IsStepSetting tube K j (S.cubeSystem.cellNum j) S'),
      R.loopWord S' ⟨hS'.1, hS'.2.1⟩ π hS'.le_mT_add_k (C.cast hS'.2.2.2.symm) n
        (hS'.2.2.1 ▸ hn) = R.loopWord S ⟨hS.1, hS.2.1⟩ π hS.le_mT_add_k C n (hS.2.2.1 ▸ hn) := by
    intro S' hS'
    obtain rfl : S' = S := TubeSetting.eq_of_cellNum_eq (hS'.1.trans hS.1.symm)
      (hS'.2.1.trans hS.2.1.symm) (hS'.2.2.1.trans hS.2.2.1.symm) (by rw [hS'.2.2.1]; omega)
      hS'.2.2.2
    rfl
  exact key _ hex.choose_spec

/-- **The ratio on the torus of a tube setting** is the quotient of its conditional words of the
orders `j + 1` and `j`. -/
theorem wordRatio_cellNum (π : Irrep G) {j : ℕ} {S : PC.TubeSetting}
    (hS : IsStepSetting tube K j (S.cubeSystem.cellNum j) S)
    (C : Loop (S.cubeSystem.cellNum j)) :
    R.wordRatio π j (S.cubeSystem.cellNum j) C =
      R.loopWord S ⟨hS.1, hS.2.1⟩ π hS.le_mT_add_k C (j + 1) (hS.2.2.1 ▸ le_rfl) /
        R.loopWord S ⟨hS.1, hS.2.1⟩ π hS.le_mT_add_k C j (hS.2.2.1 ▸ Nat.le_succ j) := by
  rw [wordRatio, LoopFunctional.consecutive, R.words_cellNum π hS C le_rfl,
    R.words_cellNum π hS C (Nat.le_succ j)]

end ChainRun

variable (PC)

/-- **The unit of the squares of the step `j`** ([WL], the paragraph before `eq:recover-step`:
"in traversals of order `j - 1` put `d = L⁴ M R_{j-1}`"), with the cube size
`R_{j-1} = R^{[K-j+1]}` of the tube and the cutoff (`TubeSetting.cubeSystem_R`).  The steps are
`j ≥ 1`; at `j = 0` the value is junk (`R_{-1}` read as `R^{[K]}`, by the truncated subtraction). -/
def squareUnit (tube : Tube PC.toTubeClass) (K j : ℕ) : ℕ :=
  L ^ 4 * L ^ PC.m * (PC.stoppingDataOf tube).cubeSize tube.gbar (K - (j - 1))

variable {PC}

/-- `d = L⁴ M R_j` for the step `j + 1`, in the cubes of a tube setting of the tube and the
cutoff. -/
theorem squareUnit_succ {S : PC.TubeSetting} (htube : S.tube = tube) (hK : S.K = K) (j : ℕ) :
    PC.squareUnit tube K (j + 1) = L ^ 4 * S.cubeSystem.M * S.cubeSystem.R j := by
  subst htube hK
  rw [squareUnit, TubeSetting.cubeSystem_R, Nat.add_sub_cancel]
  rfl

theorem squareUnit_pos (tube : Tube PC.toTubeClass) (K j : ℕ) : 0 < PC.squareUnit tube K j := by
  have := PC.odd_L.pos
  unfold squareUnit StoppingData.cubeSize
  positivity

end ParameterConstants

namespace ParameterConstants.ChainRun

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ} [NeZero L]
  {PC : ParameterConstants L} {tube : Tube PC.toTubeClass} {K : ℕ}

/-- **The flat tests for step `j + 1` of a run** ([WL] `def:step-factor`, `eq:recover-step`).
Read the level-`q` loop on the lattice of order `j`, finer by `L^(K - q - j)`. The grid test
uses square sides `(m + 1) d` for large `m`, with `d = L⁴ M R_j`. The winding circuits and
the dilations of the refined loop share one remainder `E`. The errors in the square limits
are separate. For the construction these tests are assumed here (expected from
`eq:exact-factorisation`, `thm:flat-part`, `prop:r-flat-part`, `prop:torus-consistency`
and `lem:coefficients`). -/
def IsFlatAtStep {n : ℕ} [NeZero n] (R : PC.ChainRun G tube K) (q j : ℕ) (C : Loop n) (π : Irrep G)
    (c : StepCoefficients (Fin 4 × Bool)) : Prop :=
  ∃ E : LoopFunctional,
    (R.wordRatio π j).IsFlatOnGrid L (PC.squareUnit tube K (j + 1))
      (L ^ (K - q - j) * n) c.stepMass c.stepCorner E ∧
    (R.wordRatio π j).IsFlatOnDilations L (L ^ (K - q - j) * n) c.stepMass c.stepCorner E
      (C.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))

/-- For [WL] `eq:recover-step`, restrict the assumed factorisation on squares of every
positive side to the sampled grid. The circuit and dilation tests keep the same `E`. -/
theorem isFlatAtStep_of_isFlatFactorisation {n : ℕ} [NeZero n]
    (R : PC.ChainRun G tube K) (q j : ℕ)
    (C : Loop n) (π : Irrep G) (c : StepCoefficients (Fin 4 × Bool)) (hL : 2 ≤ L)
    (h : ∃ E : LoopFunctional,
      (R.wordRatio π j).IsFlatFactorisation L (PC.squareUnit tube K (j + 1))
        (L ^ (K - q - j) * n) c.stepMass c.stepCorner E ∧
      (R.wordRatio π j).IsFlatOnDilations L (L ^ (K - q - j) * n) c.stepMass c.stepCorner E
        (C.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))) :
    R.IsFlatAtStep q j C π c := by
  obtain ⟨E, hE, hDil⟩ := h
  exact ⟨E, hE.isFlatOnGrid hL (ParameterConstants.squareUnit_pos _ _ _), hDil⟩

/-- **The step factor recovered from the words of the run** ([WL] `eq:recover-step` and the
paragraph before it): for a loop `C` read at the level `q` and the step `j + 1`, the factor
`e^{A(C)} lim_m D(L^m C, L^m T) (e^{A(C)})^{-L^m}` recovered (`LoopFunctional.recoveredStepFactor`)
from the ratios `D` of the words of the run of the orders `j + 1` and `j` (`wordRatio`), on the
loop read on the lattice of the step `j` (`L^{K-q-j}` times finer than that of the level `q`), with
the squares of the unit `d = L⁴ M R_j` (`ParameterConstants.squareUnit`).  It depends on the loop,
the representation and the run, and not on a torus or a term.  The step factors of an RG
construction are these on the loops of the tori of the chain at a level when
`RGConstruction.HasRunRecoveredStepFactorsAt` holds
(`RGConstruction.HasRunRecoveredStepFactorsAt.stepFactor_eq`). -/
def recoveredStepFactor (R : PC.ChainRun G tube K) (q j : ℕ) {n : ℕ} [NeZero n] (C : Loop n)
    (π : Irrep G) : ℂ :=
  (R.wordRatio π j).recoveredStepFactor L (PC.squareUnit tube K (j + 1)) (L ^ (K - q - j) * n)
    (C.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))

end ParameterConstants.ChainRun

/-! ### The step factors recovered from the words of the run -/

/-- The lattice of a level `m_𝕋 + q = n ≥ 1` has more than two sites per side, `2 L^n > 2`
([WL] `def:loop-ensemble`). -/
theorem two_lt_two_mul_pow {L n : ℕ} (hL : 1 < L) (hn : n ≠ 0) : 2 < 2 * L ^ n := by
  have := Nat.one_lt_pow hn hL
  omega

namespace RGConstruction

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ} [NeZero L]
  {PC : ParameterConstants L} {tube : Tube PC.toTubeClass} {K : ℕ}

/-- **The loops on the tori of the chain at the level `q`**: the loop `C` with `n` sites per side,
read on the lattice of every step `j + 1 ≤ K - j_q` (`L^{K-q-j}` times finer), lies on a torus of
the chain whose grids fit through that step (`ParameterConstants.IsChainTorus`). -/
def IsChainLoopAt (rg : RGConstruction G L) (tube : Tube PC.toTubeClass) (K q n : ℕ) : Prop :=
  ∀ j < K - rg.stoppingIndex tube.gbar q, PC.IsChainTorus tube K j (L ^ (K - q - j) * n)

/-- **The loops of a level on the tori of the chain** ([WL] `def:loop-ensemble`): the loops of the
tori of the chain (`IsChainLoopAt`) whose lattice has more than two sites per side.  The lattice of
`q` on the torus of exponent `m_𝕋` has `2 L^{m_𝕋 + q}` sites per side, so this is the condition
`m_𝕋 + q ≥ 1` under which `q` is a level of the torus (`two_lt_two_mul_pow`): [WL] has no loops at
`m_𝕋 + q = 0`, where the period is two. -/
structure IsLevelChainLoopAt (rg : RGConstruction G L) (tube : Tube PC.toTubeClass) (K q n : ℕ) :
    Prop where
  /-- The loops lie on the tori of the chain. -/
  isChainLoopAt : rg.IsChainLoopAt tube K q n
  /-- The period is not the two sites of `m_𝕋 + q = 0`. -/
  two_lt : 2 < n

omit [CompactSpace G.carrier] [NeZero N] [NeZero L] in
/-- A loop of the tori of the chain with more than two sites per side is one of a level. -/
theorem IsChainLoopAt.toLevel {rg : RGConstruction G L} {q n : ℕ}
    (hC : rg.IsChainLoopAt tube K q n) (hn : 2 < n) : rg.IsLevelChainLoopAt tube K q n :=
  ⟨hC, hn⟩

/-- **The step factors of an RG construction are those recovered from the words of the run**
([WL] `eq:recover-step` and the paragraph before it): on a loop `C` of the tori of the chain at a
level (`IsLevelChainLoopAt`), `HasRecoveredStepFactorsAt` at the cutoff `K` and the coupling
`ḡ` of the tube, with the ratios `D` of the conditional words of the run `R` on the flat trivial
label (`ParameterConstants.ChainRun.wordRatio`) and the units `d = L⁴ M R_{j-1}`
(`ParameterConstants.squareUnit`): for every step `j + 1 ≤ K - j_q`, the step factor of the loop
`C` with the representation `π` at the level `q` is
`e^{A(C)} lim_m D(L^m C, L^m T) (e^{A(C)})^{-L^m}`.

**The tori.**  The words are those of the run on the tori of the chain, `0` elsewhere; the
recovery reads them on the torus of `C` at the step, its covers and its dilations, which are tori
of the chain with it (`ParameterConstants.IsChainTorus.pow_mul`).  So the predicate speaks of the
loops on the tori of the chain at a level, the loops of [WL] `thm:main`, and is true by convention
on the other loops.  Off the chain the recovered factor of the words `0` would be `0`.  On the
lattice with two sites per side (`m_𝕋 + q = 0`) [WL] has no loops (`def:loop-ensemble`: a level has
`m_𝕋 + q ≥ 1`) and claims no recovery; so the condition on the period asks no less than the
source.

The predicate is not vacuous: it holds for the RG construction of the step coefficients with which
the ratios of the run factorise (`FlowData.hasRunRecoveredStepFactorsAt_rgConstructionOfSteps`),
which [WL] asserts for the loops of `thm:main` (`thm:flat-part`, `prop:r-flat-part`,
`lem:coefficients`). -/
def HasRunRecoveredStepFactorsAt (rg : RGConstruction G L) (R : PC.ChainRun G tube K) (q : ℕ)
    {n : ℕ} [NeZero n] (C : Loop n) (π : Irrep G) : Prop :=
  rg.IsLevelChainLoopAt tube K q n →
    rg.HasRecoveredStepFactorsAt (fun _ _ π j ↦ R.wordRatio π j)
      (fun _ _ j ↦ PC.squareUnit tube K j) K q tube.gbar C π

/-- **The step factors are those recovered from the words of the run**
(`ParameterConstants.ChainRun.recoveredStepFactor`) at the steps `j + 1 ≤ K - j_q`, on a loop of
the tori of the chain at a level: `HasRunRecoveredStepFactorsAt` through `recoveredStepFactor`. -/
theorem hasRunRecoveredStepFactorsAt_iff {rg : RGConstruction G L} {R : PC.ChainRun G tube K}
    {q n : ℕ} [NeZero n] {C : Loop n} {π : Irrep G} :
    rg.HasRunRecoveredStepFactorsAt R q C π ↔ (rg.IsLevelChainLoopAt tube K q n →
      ∀ j < K - rg.stoppingIndex tube.gbar q,
        rg.stepFactor K q tube.gbar j C π = R.recoveredStepFactor q j C π) :=
  Iff.rfl

/-- **The step factors are those recovered from the words of the run** at a step
`j + 1 ≤ K - j_q`, on a loop of the tori of the chain at a level. -/
theorem HasRunRecoveredStepFactorsAt.stepFactor_eq {rg : RGConstruction G L}
    {R : PC.ChainRun G tube K} {q n : ℕ} [NeZero n] {C : Loop n} {π : Irrep G}
    (h : rg.HasRunRecoveredStepFactorsAt R q C π) (hC : rg.IsLevelChainLoopAt tube K q n) {j : ℕ}
    (hj : j < K - rg.stoppingIndex tube.gbar q) :
    rg.stepFactor K q tube.gbar j C π = R.recoveredStepFactor q j C π :=
  hasRunRecoveredStepFactorsAt_iff.1 h hC j hj

end RGConstruction

namespace FlowData

variable {c₁ : ℝ} {L : ℕ} [NeZero L] {b : ℕ → ℝ} (F : FlowData c₁ L b) {G : GaugeGroup N}
  [CompactSpace G.carrier] [NeZero N] {PC : ParameterConstants L} {tube : Tube PC.toTubeClass}
  {K : ℕ} (γs : StoppingCouplingBound)

/-- Recover the step factors from the words of the run ([WL] `eq:recover-step`) on a loop
satisfying `IsLevelChainLoopAt`. For any supplied stopping coupling bound `γs`, assume
`q ≤ stoppingIndex tube.gbar q` and, for each
`j < K - stoppingIndex tube.gbar q`, the sampled square limits, logarithm bounds, circuit
and dilation tests of `ChainRun.IsFlatAtStep` (expected from `eq:exact-factorisation`,
`thm:flat-part`, `prop:r-flat-part`, `prop:torus-consistency` and `lem:coefficients`). -/
theorem hasRunRecoveredStepFactorsAt_of_isFlatOnGrid
    (c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool))
    (R : PC.ChainRun G tube K) (hL : 2 ≤ L) {q : ℕ}
    (hq : q ≤ (F.rgConstructionOfSteps G γs c).stoppingIndex tube.gbar q) {n : ℕ} [NeZero n]
    (C : Loop n) (π : Irrep G)
    (hD : (F.rgConstructionOfSteps G γs c).IsLevelChainLoopAt tube K q n →
      ∀ j < K - (F.rgConstructionOfSteps G γs c).stoppingIndex tube.gbar q,
        R.IsFlatAtStep q j C π (c K tube.gbar (j + 1) π.character)) :
    (F.rgConstructionOfSteps G γs c).HasRunRecoveredStepFactorsAt R q C π := fun hC ↦
  F.hasRecoveredStepFactorsAt_of_isFlatOnGrid G γs c _ _ hL
    (fun _ _ _ ↦ ParameterConstants.squareUnit_pos _ _ _) hq C π (hD hC)

/-- Recover the step factors from full factorisation ([WL] `eq:recover-step`).
For any supplied stopping coupling bound `γs`, assume `q ≤ stoppingIndex tube.gbar q`.
For a loop satisfying `IsLevelChainLoopAt` and each
`j < K - stoppingIndex tube.gbar q`, assume full factorisation on squares of every positive
side and the circuit and dilation conditions (expected from `eq:exact-factorisation`,
`thm:flat-part`, `prop:r-flat-part`, `prop:torus-consistency` and `lem:coefficients`). -/
theorem hasRunRecoveredStepFactorsAt_rgConstructionOfSteps
    (c : ℕ → ℝ → ℕ → (G.carrier → ℂ) → StepCoefficients (Fin 4 × Bool))
    (R : PC.ChainRun G tube K) (hL : 2 ≤ L) {q : ℕ}
    (hq : q ≤ (F.rgConstructionOfSteps G γs c).stoppingIndex tube.gbar q) {n : ℕ} [NeZero n]
    (C : Loop n) (π : Irrep G)
    (hD : (F.rgConstructionOfSteps G γs c).IsLevelChainLoopAt tube K q n →
      ∀ j < K - (F.rgConstructionOfSteps G γs c).stoppingIndex tube.gbar q, ∃ E : LoopFunctional,
        (R.wordRatio π j).IsFlatFactorisation L (PC.squareUnit tube K (j + 1))
          (L ^ (K - q - j) * n) (c K tube.gbar (j + 1) π.character).stepMass
          (c K tube.gbar (j + 1) π.character).stepCorner E ∧
        (R.wordRatio π j).IsFlatOnDilations L (L ^ (K - q - j) * n)
          (c K tube.gbar (j + 1) π.character).stepMass
          (c K tube.gbar (j + 1) π.character).stepCorner E
          (C.refine (L ^ (K - q - j)) (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _))) :
    (F.rgConstructionOfSteps G γs c).HasRunRecoveredStepFactorsAt R q C π :=
  F.hasRunRecoveredStepFactorsAt_of_isFlatOnGrid γs c R hL hq C π fun hC j hj ↦
    R.isFlatAtStep_of_isFlatFactorisation q j C π _ hL (hD hC j hj)

end FlowData

end WilsonLoop

end CoreLean
