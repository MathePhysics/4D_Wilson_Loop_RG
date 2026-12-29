module

public import CoreLean.WilsonLoop.Proof.FirstFamilyCoefficients
public import CoreLean.WilsonLoop.Proof.HistoryDensityCongr
public import CoreLean.WilsonLoop.Proof.RunFamily
public import CoreLean.WilsonLoop.Proof.RunLabels
public import CoreLean.WilsonLoop.Proof.StepDensity

/-!
# The densities of a history are densities — Core `thm:inductive`, [WL] `thm:densities`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:inductive`) proves by induction on the
order that the measures `ϱ_n` of an admissible system, `ϱ_{n+1} = 𝐑 F_{n+1} T ϱ_n`, are densities
of the order `n` with the constants of the construction, from `ϱ₀` (a density of the order `0`),
the step (`thm:step-density`) and the operation (`thm:r-operation`), and that there are shared
data, with the families of the steps and coefficients with a reference length, with which they all
are.  [WL] (`thm:densities`) applies it to the densities `ϱ^h_n` of a history `h` of a tube
(`ParameterConstants.TubeSetting.historyDensity`), whose coefficients `β_{j+1}(h)` are those of
[WL] `eq:beta-definition`.  This file composes the two statements, which are propositions on the
constants of the construction (`RunData.StepDensityHolds`, `RunData.ROperationDensityHolds`,
`Proof/StepDensity.lean`).

## Main statements

* `RunData.isDensity_next`: one step `𝐑 F_{n+1} T` of a run on a density is a density, for shared
  data which carry the step (the induction step of Core `thm:inductive`(ii)).
* `ParameterConstants.TubeSetting.IsRunData.isConstructionSetting`,
  `ParameterConstants.RunFamily.HasTermBounds.isConstructionConstants`,
  `Tube.IsHistory.abs_sub_succ_le`: the hypotheses of the statements on the densities, for run data
  of a tube and a history.
* `ParameterConstants.TubeSetting.isConstructionDensity_historyDensity`: `ϱ^h_n` has the
  hypotheses of the step once it is a density.
* `ParameterConstants.TubeSetting.isDensity_historyDensity_of_isStepCouplings`: the induction, for
  given shared data which carry every step up to the order `n`.
* `ParameterConstants.TubeSetting.isStepCouplings_historyForm_congr`: the step of `ϱ^h_j` reads
  the coefficients of the steps before `j` only.
* `ParameterConstants.TubeSetting.IsHistoryStepCouplings`: shared data carry one step of a history
  with the families of the step; `IsHistoryStepCouplings.of_eqUpTo`: so do all shared data which
  agree with them up to the new scale.
* `ParameterConstants.TubeSetting.exists_couplings_isHistoryStepCouplings`: the recursion of Core
  `thm:inductive` on the shared data, one scale at a time (`DensityCouplings.updateScale`).
* `ParameterConstants.TubeSetting.exists_couplings_isStepCouplings`: **the closing statement of
  Core `thm:inductive`**: shared data with the families of the steps, the first coefficients of the
  history and second coefficients read off the second families exist and carry every step.
* `ParameterConstants.TubeSetting.IsHistoryDensities`: the densities `ϱ^h_n`, `n ≤ k`, of a history,
  formed with coefficients `β₁ + β^c`, are densities with given shared data, whose coefficients
  are `β₁(h)`, `β^c(h)` and are coefficients of its families with a reference length; with
  `IsHistoryDensities.isRefCoeff_βc` (Core `eq:collected-coefficient`),
  `IsHistoryDensities.isConstructionDensity` (the hypotheses of the step) and
  `isHistoryDensities_of_k_eq_zero` (the order `0`).
* `ParameterConstants.TubeSetting.isDensity_historyDensity`: **Core `thm:inductive`(ii), [WL]
  `thm:densities`**, from the two statements: the densities of a history are densities, in the
  form `IsHistoryDensities` with the second coefficients read off the second families.

## Implementation notes

* **Conditional on the Core's step.**  The statements take `RunData.StepDensityHolds` (and so,
  through `exists_couplings_isStepCouplings`, `RunData.IsStepCouplings` at every order) as a
  hypothesis.  The present step term `CoreTerm.stepTerm` keeps the action of the old term instead of
  the action `𝒩` of `eq:step-exponent` (ledger #920), so the hypothesis may fail at the orders with
  step data, and `isDensity_historyDensity` may be vacuous for `n ≥ 1`, until the step term is the
  Core's.  Neither hypothesis is to be discharged by `sorry`.
* **The coefficients of the history.**  The history densities are formed with coefficients
  `β₁ + β₂`, `β₁` those of the first family and `β₂` those of the second
  (`ParameterConstants.flowCoeff`: `historyStepBeta + β^c`).  That `β₁` are coefficients with a
  reference length of the first families of the steps is a hypothesis
  (`TubeSetting.HasFirstFamilyCoefficients`, Core `thm:inductive`(i)), which [WL]
  `prop:coefficients` proves
  (`ZeroCouplingSetting.exists_hasFirstFamilyCoefficients_historyStepBeta`,
  `Proof/FirstFamilyCoefficients.lean`); it is a statement on
  the step functionals of the torus, which determine the coefficients of the first families
  (`Density.IsStepFamilies.familyCoeff_eq`).  The second coefficients are an output: the real parts
  of the coefficients of the second families which the steps give.  [WL] defines `β^c_{j+1}(h)`
  as the limit of these coefficients along a chain of tori (`lem:infinite-volume`(i)), which is not
  formalised, and the characterisation of the families of a step does not determine them
  (`Density.IsStepFamilies.add_ofPolymer`); the identification is a debt.
* **No step data.**  Where the run has no step data of the construction (`RunData.stepData` is
  `none`), the next density has no terms, and it is a density as soon as the families of the new
  scale are in their classes (`Density.isDensity_of_isEmpty`).
* **Integrability is not a consequence.**  `Density.IsDensity` does not say that the terms are
  finite measures (their measures are only σ-finite, `DensityTerm.ComponentForm`), and the
  conclusion holds only at the coefficients of the steps, while `integrable_historyDensity`
  (`Proof/NumeratorIntegral.lean`) is stated for every `β`; so it is not derived here.
-/

@[expose] public section

open MeasureTheory Filter

open scoped Topology

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

namespace RunData

variable {𝔇 : RunData C G}

/-- **One step of the run on a density is a density** (Core `thm:inductive`(ii), the induction
step).  In the setting of the construction, for a density `ϱ_n` of a run from `ϱ₀` with the
couplings of the system, with any coefficients `b` of the factors, and with the hypotheses of
`thm:step-density` with the shared data `D`, whose coefficients are coefficients with the reference
length `ℓ_r` up to the scale `n + 1` and which carry the step of `ϱ_n` with the component forms
of the run (`RunData.IsStepCouplings`, the conclusion of `RunData.StepDensityHolds`), the next
density `𝐑 F_{n+1} T ϱ_n` of the run, with the factor of the coefficient `c_{n+1}` of `D`, is with
`D` a density of the order `n + 1` whose boundary terms are countable, if the operation holds
(`RunData.ROperationDensityHolds`, Core `thm:r-operation`).  Where the run has no step data the
next density has no terms.

The hypothesis `IsStepCouplings` may fail for the present step term where the run has step data
(ledger #920; see the module docstring). -/
theorem isDensity_next {K : DensityConstructionConstants} {a : AdmissibleConstants}
    {𝒮 : (ℕ → ℝ) → DensitySpaces N C} (hRop : ROperationDensityHolds C G K a 𝒮)
    {P : ParameterSystem} {ĝ : ℕ → ℝ} (h : 𝔇.IsConstructionSetting K a P ĝ) {ℓr : ℝ}
    (hℓ : 32 * (C.M : ℝ) * C.L ^ C.k ≤ ℓr) (hℓ' : ℓr ≤ C.size) {n : ℕ} {hk : n < C.k}
    {b : ℕ → ℝ} {D : DensityCouplings N C}
    (hϱ : (𝔇.run (Density.initialForm P.coupling) b n hk.le).IsConstructionDensity
      𝔇.c (𝒮 ĝ) K P ℓr D)
    (hD : D.HasReferenceCoefficients 𝔇.c K.refCoeff ℓr (n + 1))
    (hs : 𝔇.IsStepCouplings (𝒮 ĝ) (𝔇.runForm (Density.initialForm P.coupling) b n hk.le) hk D) :
    ((𝔇.next (𝔇.runForm (Density.initialForm P.coupling) b n hk.le) hk
        (𝔇.runMarks (Density.initialForm P.coupling) b n hk.le)
        (D.couplingDefect n)).withCouplings D).IsDensity 𝔇.c (𝒮 ĝ) ∧
      (𝔇.next (𝔇.runForm (Density.initialForm P.coupling) b n hk.le) hk
        (𝔇.runMarks (Density.initialForm P.coupling) b n hk.le)
        (D.couplingDefect n)).HasCountableBoundaryTerms := by
  cases hσ : 𝔇.stepData (𝔇.runForm (Density.initialForm P.coupling) b n hk.le) hk with
  | none =>
    have : IsEmpty (𝔇.fresh (𝔇.runForm (Density.initialForm P.coupling) b n hk.le) hk
        (D.couplingDefect n)).Index := by
      rw [fresh, hσ]
      infer_instance
    have : IsEmpty (𝔇.next (𝔇.runForm (Density.initialForm P.coupling) b n hk.le) hk
        (𝔇.runMarks (Density.initialForm P.coupling) b n hk.le) (D.couplingDefect n)).Index := by
      unfold next
      infer_instance
    exact ⟨Density.isDensity_of_isEmpty (hs.isRegularUpTo 𝔇), isEmptyElim⟩
  | some σ => exact hRop h hℓ hℓ' hk b hϱ (.refl _) hD hs σ hσ

end RunData

/-! ### The hypotheses for the run of a tube -/

/-- **Consecutive inverse squares of a history differ by at most `b' + C_W`** ([WL]
`eq:tube-window`): `|x_j − x_{j+1}| ≤ b' + C_W` for `j + 1 ≤ k`. -/
theorem Tube.IsHistory.abs_sub_succ_le {𝔠 : TubeClass} {T : Tube 𝔠} {K k : ℕ} {x : ℕ → ℝ}
    (h : T.IsHistory K k x) {j : ℕ} (hj : j + 1 ≤ k) : |x j - x (j + 1)| ≤ T.b' + T.CW := by
  have h1 := h.le_sub j (j + 1) j.lt_succ_self hj
  have h2 := h.sub_le j (j + 1) j.lt_succ_self hj
  push_cast at h1 h2
  rw [abs_le]
  constructor <;> nlinarith [T.b_pos, T.b'_pos, T.CW_nonneg]

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (x : ℕ → ℝ)

omit [CompactSpace G.carrier] [NeZero N] in
/-- `g_j⁻² = x_j` for the couplings `g_j = x_j^{-1/2}` of the system of parameters of `h`. -/
theorem parameterSystem_coupling_zpow {j : ℕ} (hx : 0 ≤ x j) :
    (S.parameterSystem x).coupling j ^ (-2 : ℤ) = x j := by
  rw [parameterSystem_coupling, inv_sqrt_zpow_neg_two hx]

variable {S 𝔇}

/-- **The constants of run data of a tube are those of the system of parameters of every history**
([WL] `def:tube-parameters`, `def:depth`, `prop:construction-admissible`). -/
theorem IsRunData.isSystemConstants (hR : S.IsRunData 𝔇) :
    𝔇.c.IsSystemConstants (S.parameterSystem x) PC.admissibleConstants S.ref where
  ε_eq j _ := hR.ε_eq j
  ϑ_eq j _ := hR.ϑ_eq j
  α₀_eq j _ := hR.α₀_eq j
  α₁_eq j _ := hR.α₁_eq j
  κs_eq := hR.κs_eq
  depth_eq j := hR.depth_eq j
  δ'_eq j := hR.δ'_eq j

/-- **Run data of a tube are in the setting of the construction at every history** (Core
`thm:step-density`, `thm:r-operation`; [WL] `prop:construction-admissible`): for a simple group,
run data of the tube with the numbers of the operation of `thm:r-operation`
(`TubeSetting.IsOperationNumbers`), whose numbers of `thm:minimiser` have its conclusion, whose
tests use the mean transports and whose constants are those of `K`, and a history `h` of the tube,
with the constants `a` of the construction and the system of parameters of `h`, if the common radii
of the constants are those of `thm:step-density` for the couplings of `h`
(`DensityConstants.HasCouplingRadii`).  The radii are numbers of the constants of the run, one for
the tube, so this last hypothesis is one on the history: the Core's radii
`θ_i = c_θ g_{i-1}/ε_{i-1}`, `𝔡_i = c_h g_{i-1}²/ε_{i-1}` read the couplings of the density, which
differ between the histories of a tube (module docstring of `Core/DensityConstants.lean`). -/
theorem IsRunData.isConstructionSetting {K : DensityConstructionConstants} (hR : S.IsRunData 𝔇)
    {x : ℕ → ℝ} (hx : S.tube.IsHistory S.K S.k x) (hsimple : G.IsSimple)
    (hop : S.IsOperationNumbers 𝔇) (hmin : 𝔇.c.minimiser.IsMinimalOrbit 𝔇.c.hr 𝔇.c.hG)
    (h𝔱 : 𝔇.c.historyTests.UsesMeanTransports) (hK : 𝔇.c.IsConstructionConstants K S.ref)
    (hradii : 𝔇.c.HasCouplingRadii K.cθ K.ch (S.parameterSystem x).coupling) :
    𝔇.IsConstructionSetting K PC.admissibleConstants (S.parameterSystem x) S.ref :=
  have ⟨c₀, hc₀, hst⟩ := hop.exists_isStageConstant
  { isSimple := hsimple
    toCubeSystem_eq := S.parameterSystem_toCubeSystem x
    isAdmissible := S.isAdmissible_parameterSystem hx
    fortyNine_le_L := hop.fortyNine_le_L
    isConstructionTorus := hop.isConstructionTorus
    isSystemConstants := hR.isSystemConstants x
    isConstructionConstants := hK
    hasCouplingRadii := hradii
    isMinimalOrbit := hmin
    isOldTestsConstants := hR.isOldTestsConstants
    usesMeanTransports := h𝔱
    hasCoreNumbers := hop.hasCoreNumbers
    exists_isStageConstant := ⟨c₀, hc₀, hst x hx⟩
    one_le_Km := hR.one_le_Km
    δ_eq := hR.δ_eq }

end ParameterConstants.TubeSetting

/-- **Run data of a family with the bounds of the constants of the terms of `K` have the constants
of the construction `K`** at the reference couplings of every tube setting, if they have its rate
and its numbers `θ`, `ρ̄` of the collection. -/
theorem ParameterConstants.RunFamily.HasTermBounds.isConstructionConstants {L : ℕ}
    {PC : ParameterConstants L} {𝔇 : PC.RunFamily G} {K : DensityConstructionConstants}
    (h : 𝔇.HasTermBounds K.terms) (S : PC.TubeSetting) (hκ : (𝔇.runData S).c.κ = K.κ)
    (hθ : (𝔇.runData S).c.collection.θ = K.θ)
    (hρ : ((𝔇.runData S).c.collection.ρbar₀, (𝔇.runData S).c.collection.ρbar₁,
      (𝔇.runData S).c.collection.ρbar₂) = K.ρbar) :
    (𝔇.runData S).c.IsConstructionConstants K S.ref where
  κ_eq := hκ
  E₀_eq := h.E₀_eq S
  ᾱ₀_eq := h.ᾱ₀_eq S
  ᾱ₁_eq := h.ᾱ₁_eq S
  B₀_eq := h.B₀_eq S
  ϱ_eq j _ := h.ϱ_eq S j
  Ec_eq j _ := h.Ec_eq S j
  θ_eq := hθ
  ρbar_eq := hρ

/-! ### The densities of a history -/

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)

omit [NeZero N] in
/-- **The coefficient of the factor of a step of a history is `c_{n+1}`** (Core
`eq:coupling-defect`, [WL] `eq:history-factor`): for shared data with the couplings
`g_j = x_j^{-1/2}`, `x_n, x_{n+1} ≥ 0`, whose coefficients at the scale `n + 1` sum to
`β_{n+1}(h) + β^c_{n+1}(h)`. -/
theorem historyCoeff_eq_couplingDefect {β : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ}
    {D : DensityCouplings N S.cubeSystem} (hD : D.coupling = (S.parameterSystem x).coupling)
    {n : ℕ} (hx : 0 ≤ x n) (hx' : 0 ≤ x (n + 1)) (hβ : β n x = D.β (n + 1) + D.βc (n + 1)) :
    historyCoeff β x n = D.couplingDefect n := by
  rw [historyCoeff, DensityCouplings.couplingDefect, hD, S.parameterSystem_coupling_zpow x hx,
    S.parameterSystem_coupling_zpow x hx', hβ]
  ring

variable {S 𝔇}

/-- **`ϱ^h_n` has the hypotheses of `thm:step-density`** (Core `thm:inductive`(ii), the induction
step): if `ϱ^h_n` with the shared data `D` is a density whose boundary terms are countable, the
couplings of `D` are those `g_j = x_j^{-1/2}` of the history, its coefficients are coefficients with
the reference length `ℓ_r` up to the scale `n`, and the couplings change by at most `b̄`
(`b' + C_W ≤ b̄`), then `ϱ^h_n` has the hypotheses of the step with `D`
(`Density.IsConstructionDensity`): its labels have confined relic regions, and its couplings are
those of the history. -/
theorem isConstructionDensity_historyDensity {K : DensityConstructionConstants}
    {𝒮 : DensitySpaces N S.cubeSystem} (β : ℕ → (ℕ → ℝ) → ℝ) {x : ℕ → ℝ}
    (hx : S.tube.IsHistory S.K S.k x) (hb : S.tube.b' + S.tube.CW ≤ K.bBar) {ℓr : ℝ}
    {D : DensityCouplings N S.cubeSystem} (hD : D.coupling = (S.parameterSystem x).coupling)
    {n : ℕ} (hn : n ≤ S.k) (hDr : D.HasReferenceCoefficients 𝔇.c K.refCoeff ℓr n)
    (hϱ : ((S.historyDensity 𝔇 β x n hn).withCouplings D).IsDensity 𝔇.c 𝒮)
    (hB : (S.historyDensity 𝔇 β x n hn).HasCountableBoundaryTerms) :
    (S.historyDensity 𝔇 β x n hn).IsConstructionDensity 𝔇.c 𝒮 K (S.parameterSystem x) ℓr D where
  isDensity := hϱ
  hasReferenceCoefficients := hDr
  hasCountableBoundaryTerms := hB
  confinedRelics i := (S.isSpaced_label_historyDensity 𝔇 β x n hn i).confinedRelics
  couplings_coupling_eq := S.coupling_historyDensity 𝔇 β x n hn
  coupling_eq := hD
  abs_sub_le j hj1 hjn := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Nat.add_sub_cancel, S.parameterSystem_coupling_zpow x (hx.pos (by omega)).le,
      S.parameterSystem_coupling_zpow x (hx.pos (by omega)).le]
    exact (hx.abs_sub_succ_le (by omega)).trans hb

/-- **The induction of Core `thm:inductive`(ii), for given shared data** ([WL] `thm:densities`).
Let the operation hold at the constants of the construction `K`, the constants of `PC` and the
spaces `𝒮` (`RunData.ROperationDensityHolds`, Core `thm:r-operation`), let the run data be in the
setting of the construction at the history `h = (x₀, …, x_k)` of the tube
(`IsRunData.isConstructionSetting`), whose couplings change by at most `b̄` (`b' + C_W ≤ b̄`).  Let
`D` be shared data with the couplings `g_j = x_j^{-1/2}` of `h`, whose coefficients are coefficients
with a reference length `32 M a_k ≤ ℓ_r ≤ ℓ_𝕋` up to the scale `n`, which carry the step of `ϱ^h_j`
with the component forms `historyForm` of its terms (`RunData.IsStepCouplings`) and whose
coefficients at the scale `j + 1` sum to `β_{j+1}(h) + β^c_{j+1}(h)`, for every `j < n`.  Then
`ϱ^h_n` with `D` is a density of the order `n` with the constants of the run and the spaces `𝒮 ĝ`,
and its boundary terms are countable.

The hypothesis `IsStepCouplings` may fail for the present step term at the orders with step data
(ledger #920), so the statement may be vacuous for `n ≥ 1` until the step is the Core's. -/
theorem isDensity_historyDensity_of_isStepCouplings {K : DensityConstructionConstants}
    {𝒮 : (ℕ → ℝ) → DensitySpaces N S.cubeSystem}
    (hRop : RunData.ROperationDensityHolds S.cubeSystem G K PC.admissibleConstants 𝒮)
    (β : ℕ → (ℕ → ℝ) → ℝ) {x : ℕ → ℝ}
    (hset : 𝔇.IsConstructionSetting K PC.admissibleConstants (S.parameterSystem x) S.ref)
    (hx : S.tube.IsHistory S.K S.k x) (hb : S.tube.b' + S.tube.CW ≤ K.bBar) {ℓr : ℝ}
    (hℓ : 32 * (S.cubeSystem.M : ℝ) * S.cubeSystem.L ^ S.cubeSystem.k ≤ ℓr)
    (hℓ' : ℓr ≤ S.cubeSystem.size) {D : DensityCouplings N S.cubeSystem}
    (hD : D.coupling = (S.parameterSystem x).coupling) :
    ∀ (n : ℕ) (hn : n ≤ S.k), D.HasReferenceCoefficients 𝔇.c K.refCoeff ℓr n →
      (∀ j (hj : j < n), β j x = D.β (j + 1) + D.βc (j + 1) ∧
        𝔇.IsStepCouplings (𝒮 S.ref) (S.historyForm 𝔇 β x j (hj.le.trans hn))
          (hj.trans_le hn) D) →
      ((S.historyDensity 𝔇 β x n hn).withCouplings D).IsDensity 𝔇.c (𝒮 S.ref) ∧
        (S.historyDensity 𝔇 β x n hn).HasCountableBoundaryTerms
  | 0, _, _, _ => ⟨Density.isDensity_initial_withCouplings _ _ _ (congrFun hD 0),
      Density.hasCountableBoundaryTerms_initial _⟩
  | n + 1, hn, hDr, hstep => by
    have hk : n < S.k := hn
    have ih := isDensity_historyDensity_of_isStepCouplings hRop β hset hx hb hℓ hℓ' hD n hk.le
      (hDr.mono n.le_succ) fun j hj ↦ hstep j (hj.trans n.lt_succ_self)
    obtain ⟨hβn, hsc⟩ := hstep n n.lt_succ_self
    rw [historyDensity_succ, historyCoeff_eq_couplingDefect S hD (hx.pos hk.le).le
      (hx.pos hn).le hβn]
    exact RunData.isDensity_next hRop hset hℓ hℓ'
      (isConstructionDensity_historyDensity β hx hb hD hk.le (hDr.mono n.le_succ) ih.1 ih.2) hDr hsc

variable (S 𝔇) in
/-- **The step of `ϱ^h_j` reads the coefficients `β_{i+1}(h)` of the steps `i < j` only**: shared
data carry the step of `ϱ^h_j` formed with `β` iff they carry that formed with `β'`, when the two
agree before `j` (`historyWithForms_congr`). -/
theorem isStepCouplings_historyForm_congr {𝒮 : DensitySpaces N S.cubeSystem}
    {β β' : ℕ → (ℕ → ℝ) → ℝ} (x : ℕ → ℝ) {j : ℕ} (hj : j < S.k)
    {D : DensityCouplings N S.cubeSystem} (h : ∀ i < j, β i x = β' i x) :
    𝔇.IsStepCouplings 𝒮 (S.historyForm 𝔇 β x j hj.le) hj D ↔
      𝔇.IsStepCouplings 𝒮 (S.historyForm 𝔇 β' x j hj.le) hj D :=
  (congrArg (fun p : Σ ϱ : Density S.cubeSystem G j,
      (∀ i, (ϱ.term i).ComponentForm) × ϱ.TermMarks hj.le ↦ 𝔇.IsStepCouplings 𝒮 p.2.1 hj D)
    (S.historyWithForms_congr 𝔇 x hj.le h)).to_iff

variable (S 𝔇) in
/-- **The shared data `D` carry the step `j + 1` of the history `h`** (Core `thm:inductive`, the
induction step with the families of `thm:step-density`; [WL] `thm:densities`), for the coefficients
`β₁` of the first families and the spaces `𝒮`: the first coefficient of `D` at the scale `j + 1` is
`β₁_j(h)`, the second is the real part of the coefficient of the second family of `D`, the families
of `D` at the scale `j + 1` are those of the step of `ϱ^h_j`, and `D` carries this step, where
`ϱ^h_j` is formed with the coefficients `β₁ + β^c` of `D`.  The conclusion of the closing statement
of `thm:inductive` (`exists_couplings_isStepCouplings`) is this at every order `j < k`. -/
structure IsHistoryStepCouplings (𝒮 : DensitySpaces N S.cubeSystem) (β₁ : ℕ → (ℕ → ℝ) → ℝ)
    (x : ℕ → ℝ) (j : ℕ) (hj : j < S.k) (D : DensityCouplings N S.cubeSystem) : Prop where
  /-- The first coefficient of the scale `j + 1` is `β₁_j(h)`. -/
  β_eq : β₁ j x = D.β (j + 1)
  /-- The second coefficient of the scale `j + 1` is the real part of the coefficient of the
  second family. -/
  βc_eq : D.βc (j + 1) = (𝔇.c.familyCoeff hj (D.Ec (j + 1) hj)).re
  /-- The families of the scale `j + 1` are those of the step of `ϱ^h_j`. -/
  isStepFamilies : (S.historyDensity 𝔇 (β₁ + fun i _ ↦ D.βc (i + 1)) x j hj.le).IsStepFamilies
    𝔇.c D hj (D.E (j + 1) hj) (D.Ec (j + 1) hj)
  /-- `D` carries the step of `ϱ^h_j`. -/
  isStepCouplings :
    𝔇.IsStepCouplings 𝒮 (S.historyForm 𝔇 (β₁ + fun i _ ↦ D.βc (i + 1)) x j hj.le) hj D

/-- **Shared data which carry the step `j + 1` of a history carry it with all shared data which
agree with them up to the scale `j + 1`**: the density `ϱ^h_j` reads the coefficients of the
earlier steps only (`historyWithForms_congr`), its families the shared data up to the scale `j`
(`Density.IsStepFamilies.of_eqUpTo`), and its step the shared data up to the scale `j + 1`
(`RunData.IsStepCouplings.of_eqUpTo`). -/
theorem IsHistoryStepCouplings.of_eqUpTo {𝒮 : DensitySpaces N S.cubeSystem}
    {β₁ : ℕ → (ℕ → ℝ) → ℝ} {x : ℕ → ℝ} {j : ℕ} {hj : j < S.k}
    {D D' : DensityCouplings N S.cubeSystem} (h : S.IsHistoryStepCouplings 𝔇 𝒮 β₁ x j hj D)
    (hD : D.EqUpTo D' (j + 1)) : S.IsHistoryStepCouplings 𝔇 𝒮 β₁ x j hj D' := by
  have hβ := (hD.mono j.le_succ).add_βc_succ_eq β₁ x
  have hE := hD.E_eq (j + 1) hj le_rfl
  have hEc := hD.Ec_eq (j + 1) hj le_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hD.β_eq _ le_rfl]
    exact h.β_eq
  · rw [← hD.βc_eq _ le_rfl, ← hEc]
    exact h.βc_eq
  · rw [← S.historyDensity_congr 𝔇 x hj.le hβ, ← hE, ← hEc]
    exact h.isStepFamilies.of_eqUpTo (hD.mono j.le_succ)
  · exact (S.isStepCouplings_historyForm_congr 𝔇 x hj hβ).1 (h.isStepCouplings.of_eqUpTo hD)

/-- **Shared data of a history up to the order `n`** (Core `thm:inductive`, the induction on the
order with the families of `thm:step-density`): in the setting of
`exists_couplings_isStepCouplings`, for every `n ≤ k` there are shared data `D` with the couplings
of `h`, whose coefficients are coefficients with the reference length `ℓ_r` up to the scale `n`,
which carry the steps `j + 1` of the history for `j < n` (`IsHistoryStepCouplings`).

At the order `n + 1`: `ϱ^h_n` with the shared data `D` of the order `n` is a density
(`isDensity_historyDensity_of_isStepCouplings`) with the hypotheses of the step
(`isConstructionDensity_historyDensity`); the step (`StepDensityHolds`) gives its families `E`,
`Ec`, and the shared data of the order `n + 1` are `D` with `E`, `Ec`, `β₁_n(h)` and `Re β(Ec)` at
the scale `n + 1` (`DensityCouplings.updateScale`).  `β₁_n(h)` is a coefficient of `E`
(`HasFirstFamilyCoefficients.isRefCoeff`), `Re β(Ec)` one of `Ec` (Core, the remark after
`def:reference-coefficient`; `Density.IsStepFamilies.isRefCoeff_re_second`, the number
`C_* M⁶ C₉` being nonnegative since it bounds a norm with the bound `E₀ > 0`, and `E^c_{n+1} ≥ 0`),
and the steps before `n` are carried by the new data as by `D`, with which they agree up to the
scale `n` (`IsHistoryStepCouplings.of_eqUpTo`). -/
theorem exists_couplings_isHistoryStepCouplings {K : DensityConstructionConstants}
    {𝒮 : (ℕ → ℝ) → DensitySpaces N S.cubeSystem}
    (hStep : RunData.StepDensityHolds S.cubeSystem G K PC.admissibleConstants 𝒮)
    (hRop : RunData.ROperationDensityHolds S.cubeSystem G K PC.admissibleConstants 𝒮)
    {x : ℕ → ℝ}
    (hset : 𝔇.IsConstructionSetting K PC.admissibleConstants (S.parameterSystem x) S.ref)
    (hx : S.tube.IsHistory S.K S.k x) (hb : S.tube.b' + S.tube.CW ≤ K.bBar) {ℓr : ℝ}
    (hℓ : 32 * (S.cubeSystem.M : ℝ) * S.cubeSystem.L ^ S.cubeSystem.k ≤ ℓr)
    (hℓ' : ℓr ≤ S.cubeSystem.size) {β₁ : ℕ → (ℕ → ℝ) → ℝ}
    (hβ : S.HasFirstFamilyCoefficients 𝔇 K.refCoeff ℓr β₁ x) :
    ∀ n (hn : n ≤ S.k), ∃ D : DensityCouplings N S.cubeSystem,
      D.coupling = (S.parameterSystem x).coupling ∧
      D.HasReferenceCoefficients 𝔇.c K.refCoeff ℓr n ∧
      ∀ j (hj : j < n), S.IsHistoryStepCouplings 𝔇 (𝒮 S.ref) β₁ x j (hj.trans_le hn) D
  | 0, _ => ⟨.ofCoupling _, rfl, ⟨fun _ _ h ↦ absurd h (by omega), fun _ _ h ↦ absurd h (by omega)⟩,
      fun _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | n + 1, hn => by
    have hn' : n ≤ S.k := Nat.le_of_succ_le hn
    obtain ⟨D, hD, hDr, hDj⟩ :=
      exists_couplings_isHistoryStepCouplings hStep hRop hset hx hb hℓ hℓ' hβ n hn'
    have hDβ : ∀ i < n, D.β (i + 1) = β₁ i x := fun i hi ↦ (hDj i hi).β_eq.symm
    -- `ϱ^h_n` with `D` has the hypotheses of the step, which gives the families `E`, `Ec`
    have hϱ := isDensity_historyDensity_of_isStepCouplings hRop (β₁ + fun i _ ↦ D.βc (i + 1)) hset
      hx hb hℓ hℓ' hD n hn' hDr fun j hj ↦
        ⟨by rw [Pi.add_apply, Pi.add_apply, (hDj j hj).β_eq], (hDj j hj).isStepCouplings⟩
    obtain ⟨E, Ec, hE, hcarry⟩ := hStep hset hℓ hℓ' hn _
      (isConstructionDensity_historyDensity _ hx hb hD hn' hDr hϱ.1 hϱ.2)
    -- the coefficients of the new scale are coefficients with the reference length `ℓ_r`
    have hK₉ : 0 ≤ K.refCoeff := S.cubeSystem.nonneg_of_le_refBound (hβ n hn D.β hDβ)
      (norm_nonneg _) (hset.isConstructionConstants.E₀_eq ▸ K.terms.E₀_pos)
    have hEc : 0 ≤ 𝔇.c.Ec (n + 1) := by
      rw [hset.isConstructionConstants.Ec_eq (n + 1) hn]
      exact K.terms.Ec_nonneg (S.ref_pos _).le
    have hD' := D.eqUpTo_updateScale hn E Ec (β₁ n x) (𝔇.c.familyCoeff hn Ec).re n.lt_succ_self
    refine ⟨D.updateScale hn E Ec (β₁ n x) (𝔇.c.familyCoeff hn Ec).re, hD,
      hDr.updateScale hn (hβ.isRefCoeff hn hD hDβ hE) (hE.isRefCoeff_re_second hK₉ hEc),
      fun j hj ↦ ?_⟩
    obtain hjn | rfl : j < n ∨ j = n := by omega
    · exact (hDj j hjn).of_eqUpTo (hD'.symm.mono hjn)
    -- the new step: `ϱ^h_n` is the same with the new data, which carry its step
    have hβ' := hD'.symm.add_βc_succ_eq β₁ x
    refine ⟨(D.β_updateScale_self hn E Ec _ _).symm,
      by rw [D.βc_updateScale_self hn, D.Ec_updateScale_self hn], ?_, ?_⟩
    · rw [← S.historyDensity_congr 𝔇 x hn' hβ', D.E_updateScale_self hn,
        D.Ec_updateScale_self hn]
      exact hE.of_eqUpTo hD'.symm
    · exact (S.isStepCouplings_historyForm_congr 𝔇 x hn hβ').1
        (hcarry _ hD' (D.E_updateScale_self hn E Ec _ _) (D.Ec_updateScale_self hn E Ec _ _))

/-- **Shared data with the families of the steps carry every step of a history** (the closing
statement of Core `thm:inductive`: "there are shared data, with the families of the steps and
coefficients with the reference length, with which all `ϱ_n` are densities"; [WL]
`thm:densities`).  If the step and the operation hold at the constants `K` (Core `thm:step-density`,
`thm:r-operation`), the run data are in the setting of the construction at the history `h`, whose
couplings change by at most `b̄`, and the coefficients `β₁` of the history are coefficients of the
first families of the steps (`HasFirstFamilyCoefficients`), then there are shared data `D` with the
couplings of `h` and coefficients with the reference length `ℓ_r`, whose families at every scale
`j + 1 ≤ k` are those of the step of `ϱ^h_j`, whose first coefficients are `β₁` and whose second
coefficients `β^c_{j+1}` are the real parts of the coefficients of their second families, and which
carry every step of the history formed with the coefficients `β₁ + β^c`.

The second coefficients are an output, not an input: [WL] (`lem:infinite-volume`(i)) takes for
`β^c_{j+1}(h)` the limit of the coefficients of the second families along a chain of tori, which is
not formalised, and the characterisation of the families of a step does not determine the
coefficient of the second (`Density.IsStepFamilies.add_ofPolymer`).

Proved by recursion on the order (`exists_couplings_isHistoryStepCouplings`), at the order `k`. -/
theorem exists_couplings_isStepCouplings {K : DensityConstructionConstants}
    {𝒮 : (ℕ → ℝ) → DensitySpaces N S.cubeSystem}
    (hStep : RunData.StepDensityHolds S.cubeSystem G K PC.admissibleConstants 𝒮)
    (hRop : RunData.ROperationDensityHolds S.cubeSystem G K PC.admissibleConstants 𝒮)
    {x : ℕ → ℝ}
    (hset : 𝔇.IsConstructionSetting K PC.admissibleConstants (S.parameterSystem x) S.ref)
    (hx : S.tube.IsHistory S.K S.k x) (hb : S.tube.b' + S.tube.CW ≤ K.bBar) {ℓr : ℝ}
    (hℓ : 32 * (S.cubeSystem.M : ℝ) * S.cubeSystem.L ^ S.cubeSystem.k ≤ ℓr)
    (hℓ' : ℓr ≤ S.cubeSystem.size) {β₁ : ℕ → (ℕ → ℝ) → ℝ}
    (hβ : S.HasFirstFamilyCoefficients 𝔇 K.refCoeff ℓr β₁ x) :
    ∃ D : DensityCouplings N S.cubeSystem, D.coupling = (S.parameterSystem x).coupling ∧
      D.HasReferenceCoefficients 𝔇.c K.refCoeff ℓr S.k ∧
      ∀ j (hj : j < S.k), β₁ j x = D.β (j + 1) ∧
        D.βc (j + 1) = (𝔇.c.familyCoeff hj (D.Ec (j + 1) hj)).re ∧
        (S.historyDensity 𝔇 (β₁ + fun i _ ↦ D.βc (i + 1)) x j hj.le).IsStepFamilies 𝔇.c D hj
          (D.E (j + 1) hj) (D.Ec (j + 1) hj) ∧
        𝔇.IsStepCouplings (𝒮 S.ref) (S.historyForm 𝔇 (β₁ + fun i _ ↦ D.βc (i + 1)) x j hj.le)
          hj D := by
  obtain ⟨D, hD, hDr, hDj⟩ :=
    exists_couplings_isHistoryStepCouplings hStep hRop hset hx hb hℓ hℓ' hβ S.k le_rfl
  exact ⟨D, hD, hDr, fun j hj ↦ have h := hDj j hj
    ⟨h.β_eq, h.βc_eq, h.isStepFamilies, h.isStepCouplings⟩⟩

/-! ### The densities of a history, with their shared data -/

variable (S 𝔇) in
/-- **The densities `ϱ^h_n`, `n ≤ k`, of the history `h` are densities with the shared data `D`**
(Core `thm:inductive`(ii) with its closing statement, `thm:step-density`, `thm:collected-step`;
[WL] `thm:densities`(ii), `lem:infinite-volume`(i)), for the spaces `𝒮`, the number
`K₉ = C_* M⁶ C₉` and the reference length `ℓ_r` of Core `def:reference-coefficient`, and the
coefficients `β₁`, `β^c` of the two families as functions of the history: the couplings of `D` are
those `g_j = x_j^{-1/2}` of `h`, its coefficients at the scale `j + 1 ≤ k` are `β₁_j(h)` and
`β^c_j(h)` and they are coefficients of its families with the reference length `ℓ_r` (for the
second family this is Core `eq:collected-coefficient`), its families at the scale `j + 1` are
those of the step of `ϱ^h_j` (`Density.IsStepFamilies`), and every `ϱ^h_n`, formed with the
coefficients `β₁ + β^c` (`historyDensity`), is with `D` a density of the order `n` with the
constants of the run data, whose boundary terms are countable.

`isDensity_historyDensity` gives this with second coefficients read off the second families of the
torus; here they are given, as [WL] defines them in infinite volume before the torus
(`eq:beta-definition`). -/
structure IsHistoryDensities (𝒮 : DensitySpaces N S.cubeSystem) (K₉ ℓr : ℝ)
    (β₁ βc : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) (D : DensityCouplings N S.cubeSystem) : Prop where
  /-- The couplings of the shared data are those of the history. -/
  coupling_eq : D.coupling = (S.parameterSystem x).coupling
  /-- The coefficients of the shared data are coefficients of its families with the reference
  length `ℓ_r` (Core `def:reference-coefficient`, `eq:collected-coefficient`). -/
  hasReferenceCoefficients : D.HasReferenceCoefficients 𝔇.c K₉ ℓr S.k
  /-- The first coefficient of the scale `j + 1` is `β₁_j(h)`. -/
  β_eq : ∀ j < S.k, D.β (j + 1) = β₁ j x
  /-- The second coefficient of the scale `j + 1` is `β^c_j(h)`. -/
  βc_eq : ∀ j < S.k, D.βc (j + 1) = βc j x
  /-- The families of the scale `j + 1` are those of the step of `ϱ^h_j`. -/
  isStepFamilies : ∀ j (hj : j < S.k),
    (S.historyDensity 𝔇 (β₁ + βc) x j hj.le).IsStepFamilies 𝔇.c D hj
      (D.E (j + 1) hj) (D.Ec (j + 1) hj)
  /-- `ϱ^h_n` with the shared data is a density of the order `n`. -/
  isDensity : ∀ n (hn : n ≤ S.k),
    ((S.historyDensity 𝔇 (β₁ + βc) x n hn).withCouplings D).IsDensity 𝔇.c 𝒮
  /-- The boundary terms of `ϱ^h_n` are countable. -/
  hasCountableBoundaryTerms : ∀ n (hn : n ≤ S.k),
    (S.historyDensity 𝔇 (β₁ + βc) x n hn).HasCountableBoundaryTerms

namespace IsHistoryDensities

variable {𝒮 : DensitySpaces N S.cubeSystem} {K₉ ℓr : ℝ} {β₁ βc : ℕ → (ℕ → ℝ) → ℝ}
  {x : ℕ → ℝ} {D : DensityCouplings N S.cubeSystem}

/-- `β₁_j(h)` is a coefficient of the first family of the scale `j + 1` with the reference length
`ℓ_r` (Core `def:reference-coefficient`, `thm:inductive`(i)). -/
theorem isRefCoeff_β (h : S.IsHistoryDensities 𝔇 𝒮 K₉ ℓr β₁ βc x D) {j : ℕ} (hj : j < S.k) :
    𝔇.c.IsRefCoeff K₉ ℓr hj (D.E (j + 1) hj) 𝔇.c.E₀ (β₁ j x) :=
  h.β_eq j hj ▸ h.hasReferenceCoefficients.β_le j hj hj

/-- **`β^c_j(h)` is a coefficient of the second family of the scale `j + 1` with the reference
length `ℓ_r`** (Core `eq:collected-coefficient`:
`|β^c_{j+1} − β(𝐄^{(j+1)}_c)| ≤ C_* M⁶ C₉ E^c_{j+1} e^{−δ₄ ℓ_r/(4 a_{j+1})}`). -/
theorem isRefCoeff_βc (h : S.IsHistoryDensities 𝔇 𝒮 K₉ ℓr β₁ βc x D) {j : ℕ} (hj : j < S.k) :
    𝔇.c.IsRefCoeff K₉ ℓr hj (D.Ec (j + 1) hj) (𝔇.c.Ec (j + 1)) (βc j x) :=
  h.βc_eq j hj ▸ h.hasReferenceCoefficients.βc_le j hj hj

/-- The coefficient of the densities at the step `j + 1` is the sum of those of the shared data. -/
theorem add_apply_eq (h : S.IsHistoryDensities 𝔇 𝒮 K₉ ℓr β₁ βc x D) {j : ℕ} (hj : j < S.k) :
    (β₁ + βc) j x = D.β (j + 1) + D.βc (j + 1) := by
  rw [Pi.add_apply, Pi.add_apply, h.β_eq j hj, h.βc_eq j hj]

/-- **The coefficient of the factor of the step `n + 1` is `c_{n+1}`** of the shared data (Core
`eq:coupling-defect`, [WL] `eq:history-factor`; `historyCoeff_eq_couplingDefect`). -/
theorem historyCoeff_eq_couplingDefect (h : S.IsHistoryDensities 𝔇 𝒮 K₉ ℓr β₁ βc x D)
    (hx : S.tube.IsHistory S.K S.k x) {n : ℕ} (hn : n < S.k) :
    historyCoeff (β₁ + βc) x n = D.couplingDefect n :=
  S.historyCoeff_eq_couplingDefect h.coupling_eq (hx.pos hn.le).le (hx.pos hn).le
    (h.add_apply_eq hn)

/-- **The densities of a history have the hypotheses of the step** (Core `thm:step-density`,
`thm:inductive`(ii); `isConstructionDensity_historyDensity`), for constants of the construction
with the number `K₉` and `b' + C_W ≤ b̄`. -/
theorem isConstructionDensity {K : DensityConstructionConstants}
    (h : S.IsHistoryDensities 𝔇 𝒮 K.refCoeff ℓr β₁ βc x D) (hx : S.tube.IsHistory S.K S.k x)
    (hb : S.tube.b' + S.tube.CW ≤ K.bBar) {n : ℕ} (hn : n ≤ S.k) :
    (S.historyDensity 𝔇 (β₁ + βc) x n hn).IsConstructionDensity 𝔇.c 𝒮 K (S.parameterSystem x) ℓr
      D :=
  isConstructionDensity_historyDensity _ hx hb h.coupling_eq hn
    (h.hasReferenceCoefficients.mono hn) (h.isDensity n hn) (h.hasCountableBoundaryTerms n hn)

/-- **The property reads the coefficients at the steps of the history only**
(`historyDensity_congr`). -/
theorem congr {β₁' βc' : ℕ → (ℕ → ℝ) → ℝ} (h : S.IsHistoryDensities 𝔇 𝒮 K₉ ℓr β₁ βc x D)
    (h₁ : ∀ j < S.k, β₁ j x = β₁' j x) (hc : ∀ j < S.k, βc j x = βc' j x) :
    S.IsHistoryDensities 𝔇 𝒮 K₉ ℓr β₁' βc' x D := by
  have hβ : ∀ {n : ℕ}, n ≤ S.k → ∀ j < n, (β₁ + βc) j x = (β₁' + βc') j x := fun hn j hj ↦ by
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, Pi.add_apply, h₁ j (hj.trans_le hn),
      hc j (hj.trans_le hn)]
  refine ⟨h.coupling_eq, h.hasReferenceCoefficients, fun j hj ↦ (h.β_eq j hj).trans (h₁ j hj),
    fun j hj ↦ (h.βc_eq j hj).trans (hc j hj), fun j hj ↦ ?_, fun n hn ↦ ?_, fun n hn ↦ ?_⟩
  · rw [← S.historyDensity_congr 𝔇 x hj.le (hβ hj.le)]
    exact h.isStepFamilies j hj
  · rw [← S.historyDensity_congr 𝔇 x hn (hβ hn)]
    exact h.isDensity n hn
  · rw [← S.historyDensity_congr 𝔇 x hn (hβ hn)]
    exact h.hasCountableBoundaryTerms n hn

end IsHistoryDensities

/-- **At the order `0` the property holds** (Core `thm:inductive`, the order zero): the density
`ϱ₀ = e^{−x₀ A}` of a history is a density of the order `0` with the shared data of its couplings
alone (`Density.isDensity_initial_withCouplings`), for all spaces, numbers and coefficients; there
is no step. -/
theorem isHistoryDensities_of_k_eq_zero (hk : S.k = 0) (𝒮 : DensitySpaces N S.cubeSystem)
    (K₉ ℓr : ℝ) (β₁ βc : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ) :
    S.IsHistoryDensities 𝔇 𝒮 K₉ ℓr β₁ βc x (.ofCoupling (S.parameterSystem x).coupling) where
  coupling_eq := rfl
  hasReferenceCoefficients :=
    ⟨fun _ _ h ↦ absurd h (by omega), fun _ _ h ↦ absurd h (by omega)⟩
  β_eq _ hj := absurd hj (by omega)
  βc_eq _ hj := absurd hj (by omega)
  isStepFamilies _ hj := absurd hj (by omega)
  isDensity n hn := by
    obtain rfl : n = 0 := by omega
    exact Density.isDensity_initial_withCouplings _ _ _ rfl
  hasCountableBoundaryTerms n hn := by
    obtain rfl : n = 0 := by omega
    exact Density.hasCountableBoundaryTerms_initial _

/-- **The densities `ϱ^h_n` of a history are densities of the order `n`** (Core
`thm:inductive`(ii) with its closing statement; [WL] `thm:densities`).  If the step and the
operation hold at the constants `K` (`RunData.StepDensityHolds`, `RunData.ROperationDensityHolds`,
Core `thm:step-density`, `thm:r-operation`), the run data are in the setting of the construction at
the history `h` of the tube (`IsRunData.isConstructionSetting`), whose couplings change by at most
`b̄`, and the coefficients `β₁` of the history are coefficients of the first families of the steps
with a reference length `32 M a_k ≤ ℓ_r ≤ ℓ_𝕋` (`HasFirstFamilyCoefficients`; [WL]
`prop:coefficients`, `ZeroCouplingSetting.exists_hasFirstFamilyCoefficients_historyStepBeta`, which
gives them with some number `K₉` and `ℓ_r = ℓ_𝕋/2`, so that `K` is to be chosen with
`C_* M⁶ C₉ ≥ K₉`, `HasFirstFamilyCoefficients.mono`), then there are shared data `D` with the
couplings of `h`, with the families of the steps, the first coefficients `β₁` and second
coefficients `β^c_{j+1}` the real parts of the coefficients of the second families, with which
every `ϱ^h_n`, `n ≤ k`, formed with the coefficients `β₁ + β^c`, is a density of the order `n`
with the constants of the run and the spaces `𝒮 ĝ`, whose boundary terms are countable
(`IsHistoryDensities`, with the second coefficients of `D`).

Proved from `exists_couplings_isStepCouplings` and `isDensity_historyDensity_of_isStepCouplings`.
The hypothesis `StepDensityHolds` may fail for the present step term (ledger #920), so the statement
may be vacuous until the step is the Core's. -/
theorem isDensity_historyDensity {K : DensityConstructionConstants}
    {𝒮 : (ℕ → ℝ) → DensitySpaces N S.cubeSystem}
    (hStep : RunData.StepDensityHolds S.cubeSystem G K PC.admissibleConstants 𝒮)
    (hRop : RunData.ROperationDensityHolds S.cubeSystem G K PC.admissibleConstants 𝒮)
    {x : ℕ → ℝ}
    (hset : 𝔇.IsConstructionSetting K PC.admissibleConstants (S.parameterSystem x) S.ref)
    (hx : S.tube.IsHistory S.K S.k x) (hb : S.tube.b' + S.tube.CW ≤ K.bBar) {ℓr : ℝ}
    (hℓ : 32 * (S.cubeSystem.M : ℝ) * S.cubeSystem.L ^ S.cubeSystem.k ≤ ℓr)
    (hℓ' : ℓr ≤ S.cubeSystem.size) {β₁ : ℕ → (ℕ → ℝ) → ℝ}
    (hβ : S.HasFirstFamilyCoefficients 𝔇 K.refCoeff ℓr β₁ x) :
    ∃ D : DensityCouplings N S.cubeSystem,
      S.IsHistoryDensities 𝔇 (𝒮 S.ref) K.refCoeff ℓr β₁ (fun i _ ↦ D.βc (i + 1)) x D ∧
      ∀ j (hj : j < S.k), D.βc (j + 1) = (𝔇.c.familyCoeff hj (D.Ec (j + 1) hj)).re := by
  obtain ⟨D, hD, hDr, hDj⟩ :=
    exists_couplings_isStepCouplings hStep hRop hset hx hb hℓ hℓ' hβ
  have hϱ (n : ℕ) (hn : n ≤ S.k) :=
    isDensity_historyDensity_of_isStepCouplings hRop (β₁ + fun i _ ↦ D.βc (i + 1)) hset hx hb hℓ
      hℓ' hD n hn (hDr.mono hn) fun j hj ↦
        ⟨by rw [Pi.add_apply, Pi.add_apply, (hDj j (hj.trans_le hn)).1],
          (hDj j (hj.trans_le hn)).2.2.2⟩
  exact ⟨D, ⟨hD, hDr, fun j hj ↦ (hDj j hj).1.symm, fun _ _ ↦ rfl, fun j hj ↦ (hDj j hj).2.2.1,
    fun n hn ↦ (hϱ n hn).1, fun n hn ↦ (hϱ n hn).2⟩, fun j hj ↦ (hDj j hj).2.1⟩

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
