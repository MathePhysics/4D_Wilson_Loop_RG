module

public import CoreLean.WilsonLoop.Core.CriticalCurrent
public import CoreLean.WilsonLoop.Core.TermLayerPlaquettes
public import CoreLean.WilsonLoop.Core.TorusProblemBridge
public import CoreLean.WilsonLoop.Proof.ChainRunSetting
public import CoreLean.WilsonLoop.Proof.ParameterConstantsExist
public import CoreLean.WilsonLoop.Proof.RunBackgroundCritical
public import CoreLean.WilsonLoop.Proof.StepNeighbourhood

/-!
# The background of the run with its current lies in `𝒮_n(U_n)` — [WL] `sec:carried-complex`(b)

[WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `sec:carried-complex`(b), its
last sentence) uses that "for `γ` small the pair of `U_{k+1}` and its current `J_{k+1}` is a point
of `𝒮_{k+1}(U_{k+1})`", on the term without large-field regions.  With the sets `𝒮_n(U)` of
`eq:space-of-step` (`stepNbhd`) the pair lies there as soon as the plaquettes of the background are
less than `c_F 𝖺_n L^{-2n}` and its current, multiplied by `a_n³`, is less than `𝖺_n`
(`ofCurrent_mem_stepNbhd`, the case `α = 0`, `K = 0`, `ψ = 0`).  [WL] obtains the two bounds from
the Core: `|U_n(∂p) - 1| ≤ 2 B₃ ε_n L^{-2n}` (Core `lem:old-tests`(ii)) and
`a_n³ |J_n| ≤ C_J K_b ε̄_n` (Core `lem:critical-current`, as in `prop:chain-membership`), and both
are small against the radius `𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})` for small couplings.

This file proves the bound of the plaquettes from Core `prop:history-regular`(ii), states the
criticality of the background along the run of a tube as a named theorem, derives the bound of the
current from them with `lem:critical-current` (`exists_criticalCurrentBound`, upstream's proof read
on our fields), and proves the leaf `exists_ofCurrent_mem_stepNbhd`.  The statements quantify over
a chain run on a tube setting (`ParameterConstants.ChainRunSetting`) and a field of a term of its
density `ϱ^h_n` (`ChainRunSetting.TermField`).

## Main statements

* `ParameterConstants.ChainRunSetting.TermField.plaqDev_le_of_noLargeFields`,
  `ParameterConstants.ChainRunSetting.TermField.plaq_backgroundConfig_le`,
  `ParameterConstants.ChainRunSetting.exists_plaq_backgroundConfig_le`: the plaquettes of the
  backgrounds of the run on the terms without large-field regions are at most `K_b ε̄_n (a₀/a_n)²`
  (Core `prop:history-regular`(ii), `eq:layer-plaquettes-all`).
* `ParameterConstants.ChainRunSetting.exists_isStationary_background`: the backgrounds of the run
  are stationary (Core `thm:minimiser`, `prop:history-regular`(i)), for small `γ`, from the
  criticality of the backgrounds (`ChainRunSetting.TermField.isStationary_background`,
  `Proof/RunBackgroundCritical.lean`).
* `ParameterConstants.ChainRunSetting.exists_current_backgroundConfig_le`: the current of these
  backgrounds satisfies `a_n³ |J_n(b)| ≤ C_b ε̄_n` at every bond (Core `lem:critical-current`).
* `ParameterConstants.ChainRunSetting.exists_ofCurrent_mem_stepNbhd`: **[WL]
  `sec:carried-complex`(b)**, the pair of the background with its current lies in `𝒮_n(U_n)` for
  small `γ`.
* `PreCouplingConstants.eventually_forall_chainRunSetting_ref`: a property of small couplings holds
  at the reference couplings of every chain run of the constants `C` at `γ`, for small `γ`.
* `PreCouplingConstants.p₀_add_cascadeExponent_add_one_lt_q₀`,
  `ParameterConstants.p₀_add_cascadeExponent_add_one_lt_q₀`: [WL]'s `p₀ + 3r < q₀`
  (`app:constants`) gives the Core's `p₀ + r_F + 1 < q₀` (`prop:chain-membership`(i)).

## Implementation notes

* **The bound of the plaquettes** is stated with `ε̄_n = (log ĝ_n⁻²) δ̄_n`
  (`AdmissibleConstants.cascadeBackgroundThreshold`), the bound `K_b ε̄_n` of Core
  `prop:history-regular`(ii) (`eq:layer-plaquettes-all`, on the term without large-field regions
  every plaquette lies in the layer `n`), and not with the smaller `ε_n` of [WL]'s sentence
  (Core `lem:old-tests`(ii)).  The bound with `ε̄_n` follows from either, and also from
  `lem:critical-regular` with the regularity of the data with a history
  (`prop:history-regular`(i), the constant `δ̄_n ≤ ε̄_n`); it is what the leaf needs.
* **The constants** `B` and `C_b` of the two bounds are chosen by the theorems (`∃`), for the
  constants `C` of the construction chosen before `γ`, the setting `P` of the zero coupling, the
  block size `M_c`, the numbers `O` of `lem:old-tests` and the numbers `Hc` of
  `prop:history-regular`(ii), which the chain runs carry (`ParameterConstants.ChainRunSetting`);
  the Core's constants depend on these numbers.  The torus
  of a chain run admits the step `k` (`ChainRunSetting.admits`), as [WL] forms the densities on
  such tori only.  `B` and `C_b` absorb the norms: Lean measures the plaquettes in the
  Hilbert–Schmidt norm and the current in the operator norm, [WL] both in the operator norm, and
  `hs X ≤ √N ‖X‖`.
* **Small couplings, chosen last** ([WL] `app:constants`, stage 6: `γ` is "small in terms of
  everything before it").  The statements are over the constants `C : PreCouplingConstants L` and
  hold for all small `γ` (`∀ᶠ γ in 𝓝[>] 0`), on the chain runs of the constants `C` at `γ`; the
  reference couplings of their tubes are at most `ḡ ≤ γ` (`Tube.ref_le_gamma`,
  `PreCouplingConstants.eventually_forall_chainRunSetting_ref`).  The thresholds read `C`, `P`,
  `M_c`, `O`, `Hc` and the constants of the radius only, and not `γ`: the exponent and the
  coefficient of `ε̄_n` are those of `C` (`PreCouplingConstants.cascadeExponent`,
  `PreCouplingConstants.cascadeCoeff`).
* **The terms with large-field regions.**  [WL] states (b) on the term without large-field regions
  only, and there it is what puts the pair of the background in the space of the step.  On the
  other terms [WL] (`sec:old-regions`, "The points of the constructions") reads the space of the
  step as the pairs of the points of the constructions, the inner attached space formed with the
  sets `𝔈_n(Y; ρ^♯)` of Core `def:evaluation-pairs`, and the background at a point of the support,
  with its current and its outer fields, is such a point by Core `prop:chain-membership`(i): its
  plaquettes in a layer `l < n` are only bounded by `K_b ε̄_l (a₀/a_l)²`, which is not below
  `c_F 𝖺_n (a₀/a_n)²`, so that the pair need not lie in `𝒮_n(U_n)` on the whole torus there.
  The class (`DressedLoopForm.IsDressed.ofCurrent_mem_stepSpace`) asks the pair to lie in the
  space of the step, which is data of the dressed loop; the leaf here serves the terms without
  large-field regions only.
* **Every history.**  The bounds and the leaf hold for every history of the tube with the step
  numbers of the run, not only along a flow, as in the Core: the factor of the flow changes neither
  the support of the integrand nor the backgrounds.

## References

* [WL] `sec:carried-complex`(b), `eq:space-of-step`, `eq:step-radius`, `app:constants`.
* Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `lem:old-tests`(ii), `lem:critical-current`,
  `prop:history-regular`, `prop:chain-membership`(i), `prop:membership-background`,
  `lem:cascade-factor`.
-/

@[expose] public section

open Finset Filter

open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The exponents -/

/-- **[WL]'s exponent condition gives the Core's** for the bound `ε̄_n` of the backgrounds, for the
constants chosen before `γ`: at stage 0 of [WL] `app:constants`, `p₀ + 3r < q₀`
(`ConstructionExponents.IsStageZero`), so that
`p₀ + r_F + 1 < q₀` with `r_F = r log 4 / log L < 2r` for `L ≥ 3`: the condition of the proof of
Core `prop:chain-membership`(i), under which `ε̄_n / α_{0,n} → 0` (`prop:membership-background`). -/
theorem PreCouplingConstants.p₀_add_cascadeExponent_add_one_lt_q₀ {L : ℕ}
    (C : PreCouplingConstants L) (hC : C.toConstructionExponents.IsStageZero) :
    C.p₀ + C.cascadeExponent + 1 < C.q₀ := by
  have hr : (2 : ℝ) ≤ C.r := by exact_mod_cast C.two_le_r
  linarith [hC.p₀_add_three_mul_r_lt, C.cascadeExponent_lt_two_mul]

/-- **[WL]'s exponent condition gives the Core's**, after the choice of `γ`: the exponent `r_F`
of the constants at `γ` is that of the constants before `γ`
(`PreCouplingConstants.admissibleConstants_cascadeExponent`). -/
theorem ParameterConstants.p₀_add_cascadeExponent_add_one_lt_q₀ {L : ℕ}
    (PC : ParameterConstants L) (hPC : PC.toConstructionExponents.IsStageZero) :
    PC.p₀ + PC.admissibleConstants.cascadeExponent L + 1 < PC.q₀ :=
  PC.toPreCouplingConstants.p₀_add_cascadeExponent_add_one_lt_q₀ hPC

namespace PreCouplingConstants

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

/-- **A property of all small couplings holds at the reference couplings of every chain run of the
constants `C` at `γ`, for all small `γ`** (`Tube.eventually_forall_ref`): the reference couplings
`ĝ_n` of a tube of the class of `C` at `γ` lie in `(0, γ]`. -/
theorem eventually_forall_chainRunSetting_ref
    (C : PreCouplingConstants L) (P : ZeroCouplingSetting G L)
    (eMc : ℕ) (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {Q : ℝ → Prop}
    (hQ : ∀ᶠ g in 𝓝[>] (0 : ℝ), Q g) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (n : ℕ),
        Q (Z.setting.ref n) := by
  filter_upwards [Tube.eventually_forall_ref hQ] with γ h hγ Z n
  exact h (𝔠 := (C.toParameterConstants γ hγ).toTubeClass) le_rfl _ _

end PreCouplingConstants

namespace ParameterConstants.ChainRunSetting

variable {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

/-! ### The bounds of the backgrounds of the run -/

namespace TermField

variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ} {O : OldTestsConstants}
  {Hc : HistoryPlaquetteConstants} {Z : PC.ChainRunSetting G P eMc O Hc} (z : Z.TermField)

/-- **The plaquettes of the background of a field of the support in the layers of its label**
(Core `prop:history-regular`(ii), `eq:layer-plaquettes-all`): `A_j(U_n) ≤ K_b ε̄_j` for `j ≤ n`,
with `K_b = 3 B₃ + 5 C₃₄ + 5`.  The run has the hypotheses of the part (ii) with the numbers `Hc`
(`ChainRunSetting.hasPlaquetteHistories`), the data of the term have a history at the field
(`TubeSetting.hasHistories_historyDensity`), at which `χ_n(Ω_n)` does not vanish (`mem_history`),
and the background of the term is that of its label at its data (`hasAxialBackground`). -/
theorem layerPlaquettesLE :
    z.term.label.LayerPlaquettesLE (z.term.backgroundField z.y) fun j ↦
      Hc.Kb Z.runData.c.minimiser.B₃ *
        PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref j :=
  z.term.layerPlaquettesLE_backgroundField
    (Z.runData.stateLocal_runForm _ _ (Density.stateLocal_initialForm _) z.n z.n_le z.i)
    (Z.setting.hasHistories_historyDensity Z.runData Z.run.β Z.run.x z.n_le z.i)
    z.hasAxialBackground (Z.hasPlaquetteHistories.historyLayerPlaquettes Z.isRunData) z.one_le
    z.mem_history.1 z.mem_history.2

/-- **The plaquettes of the background of a field of the support of a term without large-field
regions, in the units of the step** (Core `prop:history-regular`(ii), `eq:layer-plaquettes-all`):
`(a_n/a₀)² |U_n(∂p) - 1| ≤ K_b ε̄_n` at every plaquette, with `K_b = 3 B₃ + 5 C₃₄ + 5` for `B₃` of
`P` and the numbers `Hc` of the run. -/
theorem plaqDev_le_of_noLargeFields (hZ : z.term.label.NoLargeFields)
    (x : Site Z.setting.cubeSystem.size) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    ((Z.setting.cubeSystem.L : ℝ) ^ z.n) ^ 2 * plaqDev (z.term.backgroundField z.y) (x, μ, ν) ≤
      Hc.Kb P.K.B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref z.n :=
  Z.hasPreCouplingNumbers.B₃_eq ▸ z.layerPlaquettesLE.plaqDev_le_of_noLargeFields hZ x hμν

/-- **The plaquettes of the background of a field of the support of a term without large-field
regions** (Core `prop:history-regular`(ii), `eq:layer-plaquettes-all`; [WL]
`sec:carried-complex`(b)): every plaquette lies in the layer `n` (`Label.NoLargeFields.sc_eq`), so

`|U_n(∂p) - 1| ≤ K_b ε̄_n (a₀/a_n)²`,

with `K_b = 3 B₃ + 5 C₃₄ + 5` for `B₃` of `P` and the numbers `Hc` of the run. -/
theorem plaq_backgroundConfig_le (hZ : z.term.label.NoLargeFields)
    (x : Site Z.setting.cubeSystem.size) {μ ν : Fin 4} (hμν : μ ≠ ν) :
    hs (((plaq z.backgroundConfig μ ν x : GLN) : Mat) - 1) ≤
      Hc.Kb P.K.B₃ * PC.admissibleConstants.cascadeBackgroundThreshold L Z.setting.ref z.n *
        (Z.scales.spacing 0 / Z.scales.spacing z.n) ^ 2 := by
  have h := z.plaqDev_le_of_noLargeFields hZ x hμν
  rw [coe_plaqDev] at h
  exact (Z.scales.le_mul_spacing_zero_div_sq_iff' z.n).2 h

end TermField

/-- **The plaquettes of the backgrounds of the run** (Core `prop:history-regular`(ii),
`eq:layer-plaquettes-all`; [WL] `sec:carried-complex`(b)): for the constants `C` of the
construction chosen before `γ`, the setting `P` of the zero coupling, the block size
`M_c = L^{eMc}`, the numbers `O` of `lem:old-tests` and the numbers `Hc` of
`prop:history-regular`(ii), there is a number `B ≥ 0` such that for all small `γ`, on every chain
run of the construction with these numbers on a tube setting of the constants `C` at `γ` (which
admits the step `k`), at every field of the support of a term of `ϱ^h_n`, `1 ≤ n ≤ k`, without
large-field regions, the plaquettes of the background satisfy

`|U_n(∂p) - 1| ≤ B ε̄_n (a₀/a_n)²`,

with `ε̄_n = (log ĝ_n⁻²) δ̄_n` (`AdmissibleConstants.cascadeBackgroundThreshold`).  The Core's bound
is `K_b ε̄_j (a₀/a_j)²` in the layer `j` (`prop:history-regular`(ii); without large-field regions
`Ω_j` is the torus for `j ≤ n`, so every plaquette lies in the layer `n`), and `B` is
`K_b = 3 B₃ + 5 C₃₄ + 5` (`TermField.plaq_backgroundConfig_le`); [WL] quotes the smaller
`2 B₃ ε_n L^{-2n}` of `lem:old-tests`(ii), which bounds the backgrounds of the labels formed by a
step only (`MinimiserConstants.IsMinimalOrbit.stepTopLayer`).

**The quantifiers are those of the Core.**  The part (ii) holds for the numbers `K` of
`thm:minimiser` beyond some thresholds, a rate `δ₂` chosen after `K` and before `M_c` (in the Core,
that of `thm:background-field`), `M_c` large in terms of `K`, numbers `O` of `lem:old-tests` with a
rate at most `δ₂`, and numbers `c_h`, `C₃₄`, `C₃₅` chosen after `M_c` and `O`, under the conditions
`eq:join-room` on the numbers of the run.  The chain runs carry these hypotheses with the numbers
`Hc` (`ChainRunSetting.hasPlaquetteHistories`), and the construction chooses `M_c`, `O` and `Hc`
before `γ` so that its runs have them (`ZeroCouplingSetting.WLConstruction.hasPlaquetteHistories`,
`PreCouplingConstants.eventually_hasPlaquetteHistories`).  `B` reads `B₃` of `P` and `C₃₄` of `Hc`,
and is chosen before `γ`; the coupling `γ` is chosen last ([WL] `app:constants`). -/
theorem exists_plaq_backgroundConfig_le [NeZero L] (C : PreCouplingConstants L)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TermField),
      z.term.label.NoLargeFields → ∀ x μ ν, μ ≠ ν →
        hs (((plaq z.backgroundConfig μ ν x : GLN) : Mat) - 1) ≤
          B * (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
              Z.setting.ref z.n *
            (Z.scales.spacing 0 / Z.scales.spacing z.n) ^ 2 := by
  refine ⟨max (Hc.Kb P.K.B₃) 0, le_max_right _ _,
    .of_forall fun γ hγ Z z hZ x μ ν hμν ↦ (z.plaq_backgroundConfig_le hZ x hμν).trans ?_⟩
  have hε := (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold_pos
    (le_trans (by norm_num) C.three_le_L) (Z.setting.ref_pos z.n) (Z.setting.ref_lt_one z.n)
  gcongr
  exact le_max_left _ _

/-- **The backgrounds of the run are stationary** (Core `def:density`(i), `thm:minimiser`(ii),
`prop:history-regular`(i), as in `prop:chain-membership`(i); [WL] `sec:carried-complex`(b)): for
the constants `C` of the construction chosen before `γ`, the setting `P` of the zero coupling, the
block size `M_c = L^{eMc}` and the numbers `O` of `lem:old-tests`, for all small `γ`, on every chain
run of the construction with these numbers on a tube setting of the constants `C` at `γ` (which
admits the step `k`), at every field of the support of a term of `ϱ^h_n`, `1 ≤ n ≤ k`, the
background `U_n` on `W⁺` is stationary for the sequence of the domains of the label
(`IsStationary`): `⟨δA, J(U_n)⟩ = 0` for every `δA` with values in `𝔤` and `Q(U_n) δA = 0` at the
bonds of the layers.

The proof: the background is critical as soon as `δ̄_n ≤ a^v_1`
(`ChainRunSetting.TermField.isStationary_background`), and `δ̄_n ≤ a^v_1` for `ḡ ≤ γ` small, `a^v_1`
being that of `P` and the exponent and coefficient of `δ̄_n` those of `C`
(`PreCouplingConstants.cascadeExponent`, `PreCouplingConstants.cascadeCoeff`).  At the orders
`n < k` no smallness is needed (`ChainRunSetting.TermField.isStationary_background_of_lt`).

The chain runs carry `P`, `M_c`, `O` and `Hc` (`ParameterConstants.ChainRunSetting`): on a chain
run with free numbers of `thm:minimiser` no bound uniform in them is available.  The torus of the
run admits the step `k` (`ChainRunSetting.admits`): [WL] forms the densities on such tori only, and
the hypotheses of the operation, by which the integrand of a term vanishes off its history set, are
those of the construction there. -/
theorem exists_isStationary_background [NeZero L] (C : PreCouplingConstants L)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TermField)
      (hG : G.LieInput),
        IsStationary z.term.label.toDomainSeq z.term.label.supportPlus hG
          (z.term.background z.y) := by
  filter_upwards [C.eventually_forall_chainRunSetting_ref P eMc O Hc
    ((tendsto_couplingThreshold (C.cascadeCoeff * C.A₀) (C.p₀ + C.cascadeExponent)).eventually
      (gt_mem_nhds P.K.a₁v_pos))] with γ hsmall hγ Z z _
  refine z.isStationary_background ?_
  have h0 := Z.setting.ref_pos z.n
  have h1 := Z.setting.ref_lt_one z.n
  rw [Z.isRunData.δ_eq, AdmissibleConstants.cascadeThreshold_eq_couplingThreshold h0 h1, Z.a₁v_eq]
  exact (hsmall hγ Z z.n).le

/-- **The current of the backgrounds of the run** (Core `lem:critical-current`, as in
`prop:chain-membership`; [WL] `sec:carried-complex`(b)): for the constants `C` of the construction
chosen before `γ`, the setting `P`, the block size `M_c = L^{eMc}` and the numbers `O` of
`lem:old-tests`, there is a number `C_b ≥ 0` such that for all small `γ`, on every chain run of the
construction with these numbers on a tube setting of the constants `C` at `γ` (which admits the
step `k`), at every field of the support of a term of `ϱ^h_n`, `1 ≤ n ≤ k`, without large-field
regions, the current of the background at the fine spacing `a₀` satisfies

`a_n³ |J_n(b)| ≤ C_b ε̄_n`

at every bond `b` of the torus.  [WL] writes `C_J K_b ε̄_n`.

**The proof**: the background is stationary on the torus (`exists_isStationary_background`), its
plaquettes are at most `ε_p (a₀/a_n)²` with `ε_p = B ε̄_n` (`exists_plaq_backgroundConfig_le`),
hence at most `ε_p (a₀/a_j)²` in every layer `j ≤ n` (the other `Ω_j` are empty), and
`ε_p ≤ c_b` for small couplings (`tendsto_couplingThreshold`); `lem:critical-current`
(`exists_criticalCurrentBound`, upstream's `retained_critical_current`) on the torus, which has
upstream's collar (`DomainSeq.supportCollar_univ`), gives `|J(b)| ≤ C_J ε_p a_n^{-3}` at the
layer `n`, which contains every bond. -/
theorem exists_current_backgroundConfig_le [NeZero L] (C : PreCouplingConstants L)
    (P : ZeroCouplingSetting G L) (eMc : ℕ) (O : OldTestsConstants)
    (Hc : HistoryPlaquetteConstants) :
    ∃ Cb : ℝ, 0 ≤ Cb ∧ ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TermField),
      z.term.label.NoLargeFields →
      ∀ (hG : G.LieInput) (b : Fin 4 × Site Z.setting.cubeSystem.size),
        Z.scales.spacing z.n ^ 3 *
            ‖current (Z.scales.spacing 0 : ℂ) hG z.backgroundConfig b.1 b.2‖ ≤
          Cb * (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
            Z.setting.ref z.n := by
  by_cases hG : G.LieInput
  swap
  · exact ⟨0, le_rfl, Eventually.of_forall fun _ _ _ _ _ hG' ↦ absurd hG' hG⟩
  obtain ⟨B, hB, hplaq⟩ := exists_plaq_backgroundConfig_le C P eMc O Hc
  obtain ⟨c, CJ, hc, hCJ, hJ⟩ := exists_criticalCurrentBound hG C.three_le_L
  -- for small couplings `ε_p = B ε̄_n ≤ c_b`
  have hsmall := C.eventually_forall_chainRunSetting_ref P eMc O Hc
    ((((tendsto_couplingThreshold (C.cascadeCoeff * C.A₀)
      (C.p₀ + C.cascadeExponent + 1)).const_mul B).eventually
        (ge_mem_nhds (by rwa [mul_zero]))))
  refine ⟨CJ * B, mul_nonneg hCJ hB, ?_⟩
  filter_upwards [hplaq, exists_isStationary_background C P eMc O Hc, hsmall]
    with γ hplaq hstat hsmall hγ Z z hz hG' b
  set ε := (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
    Z.setting.ref z.n
  have hε : 0 ≤ ε := (AdmissibleConstants.cascadeBackgroundThreshold_pos
    (le_trans (by norm_num) C.three_le_L) (Z.setting.ref_pos z.n)
    (Z.setting.ref_lt_one z.n)).le
  have hεc : B * ε ≤ c := by
    have e : ε = couplingThreshold (C.cascadeCoeff * C.A₀) (C.p₀ + C.cascadeExponent + 1)
        (Z.setting.ref z.n) :=
      AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold (Z.setting.ref_pos z.n)
        (Z.setting.ref_lt_one z.n)
    rw [e]
    exact hsmall hγ Z z.n
  -- the data of the term on the torus
  set t := z.term
  set D := t.label.toDomainSeq
  let Sc := Z.scales
  have hW : t.label.supportPlus = univ := hz.supportPlus_eq_univ
  have hcol : RetainedVariational.SupportCollar D.toSeqDom
      (Site.cast D.size_eq_N0 '' (t.label.supportPlus : Set (Site Sc.size))) := by
    rw [hW]
    exact DomainSeq.supportCollar_univ
  have hRM : 4 * Sc.L ≤ 27 * Sc.L ^ Z.setting.cubeSystem.eM := by
    have hL : Sc.L ≤ Sc.L ^ Z.setting.cubeSystem.eM :=
      Nat.le_self_pow (by have := Z.setting.cubeSystem.eM₂_add_two_le; omega) _
    omega
  -- the background is its continuation by `1`
  have hext : (t.background z.y).extend 1 = t.backgroundField z.y := by
    refine SupportField.extend_congr_background (fun b' hb' ↦ absurd ?_ hb') _
    rw [hW, bondsIn_univ]
    exact mem_univ b'
  have hP : D.PlaqDevLE t.label.supportPlus (B * ε) ((t.background z.y).extend 1) := by
    intro j _ q hq
    rcases le_or_gt j z.n with hjn | hjn
    · rw [hext, coe_plaqDev]
      refine (hplaq hγ Z z hz q.1 q.2.1 q.2.2 (mem_plaquettesIn.1 hq).1.ne).trans
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hB hε))
      exact pow_le_pow_left₀ (div_nonneg (Sc.spacing_pos 0).le (Sc.spacing_pos _).le)
        (div_le_div_of_nonneg_left (Sc.spacing_pos 0).le (Sc.spacing_pos j)
          (Sc.spacing_monotone hjn)) 2
    · have hΩ : D.Ω j = ∅ := t.label.Ω_of_lt j hjn
      rw [hΩ, inter_empty, plaquettesIn_empty] at hq
      exact absurd hq (notMem_empty q)
  have hb : b ∈ innerBondsIn t.label.supportPlus := hW ▸ mem_innerBondsIn_univ b
  have hbn : b ∈ bondsIn (D.Ω z.n) := by
    change b ∈ bondsIn (t.label.Ω z.n)
    rw [hz.Ω_eq_univ le_rfl, bondsIn_univ]
    exact mem_univ b
  have h := hJ D rfl hRM t.label.supportPlus hcol (t.background z.y)
    (hstat hγ Z z hG) (B * ε) (mul_nonneg hB hε) hεc hP z.n z.n_le b hb hbn
  rw [hext, le_div_iff₀ (pow_pos (Scales.spacing_pos _ z.n) 3)] at h
  rw [z.backgroundConfig_eq, mul_comm, mul_assoc]
  exact h

/-! ### The background pair in its own set -/

/-- **The background with its current lies in its own set `𝒮_n(U_n)`** ([WL]
`sec:carried-complex`(b), its last sentence: "for `γ` small the pair of `U_{k+1}` and its current
`J_{k+1}` is a point of `𝒮_{k+1}(U_{k+1})`"): for the constants `C` of the construction chosen
before `γ`, the setting `P`, the block size `M_c = L^{eMc}`, the numbers `O` of `lem:old-tests`, the
constants `c_𝖿, c_F > 0` of the radius `𝖺_n` and of the plaquettes, and every Hölder exponent `β_d`,
for all small `γ`, on every chain run of the construction with these numbers on a tube setting of
the constants `C` at `γ` (which admits the step `k`), at every field of the support of a term of
`ϱ^h_n`, `1 ≤ n ≤ k`, without large-field regions, the pair of the background `U_n` with its
current lies in `𝒮_n(U_n)` on the whole torus, with the radius
`𝖺_n = ½ c_𝖿 min(α_{0,n}, α_{1,n})`.

The current is taken at the fine spacing `a₀` of the scales of the run, the units in which
`stepNbhd` measures the second entry and in which the dressed loops of the run evaluate their
insertions (`IsEnsembleDressedAt`): with `CoreTerm.ofCurrent_mem_stepNbhdPoints` it puts the pair
of the clause `ofCurrent_mem_stepSpace` of `DressedLoopForm.IsDressed` among the pairs of
`stepNbhdPoints`, on the terms without large-field regions.  [WL] works on the term without
large-field regions (`sec:carried-complex`).

The proof: the plaquettes are at most `B ε̄_n (a₀/a_n)²` (`exists_plaq_backgroundConfig_le`) and
`a_n³ |J_n| ≤ C_b ε̄_n` (`exists_current_backgroundConfig_le`), and `ε̄_n` is small against `𝖺_n`
for small couplings (`eventually_couplingThreshold_lt_stepRadius`); then `ofCurrent_mem_stepNbhd`
(with `α = 0`, `K = 0`, `ψ = 0`).  The constants are those of [WL] `app:constants`, with the
conditions of its stage 0 on the exponents (`ConstructionExponents.IsStageZero`).  Among them is
[WL]'s `p₀ + 3r < q₀`, which implies the Core's `q₀ > p₀ + r_F + 1`, `r_F = r log 4 / log L` (the
proof of `prop:chain-membership`(i), applying `prop:membership-background`;
`p₀_add_cascadeExponent_add_one_lt_q₀`), under which `ε̄_n / α_{0,n} → 0`: the bounds are in terms
of `ε̄_n = (log ĝ_n⁻²) δ̄_n`, the threshold `ĝ_n (log ĝ_n⁻²)^{p₀ + r_F + 1}` up to a constant, and
not of `ε_n` only.  The thresholds read `C`, `P`, `M_c`, `O`, `Hc`, `c_𝖿` and `c_F` only, so that
`γ` is chosen after them ([WL] `app:constants`, stage 6). -/
theorem exists_ofCurrent_mem_stepNbhd [NeZero L] (C : PreCouplingConstants L)
    (hC : C.toConstructionExponents.IsStageZero) (P : ZeroCouplingSetting G L) (eMc : ℕ)
    (O : OldTestsConstants) (Hc : HistoryPlaquetteConstants) {cf cF : ℝ} (hcf : 0 < cf)
    (hcF : 0 < cF) (βd : ℝ) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
      (Z : (C.toParameterConstants γ hγ).ChainRunSetting G P eMc O Hc) (z : Z.TermField),
      z.term.label.NoLargeFields → ∀ hG : G.LieInput,
        PairOn.ofCurrent (Z.scales.spacing 0 : ℂ) hG univ z.backgroundConfig ∈
          stepNbhd G Z.scales βd cF z.n
            (stepRadius cf ((Z.setting.parameterSystem Z.run.x).α₀ z.n)
              ((Z.setting.parameterSystem Z.run.x).α₁ z.n))
            z.backgroundConfig univ := by
  obtain ⟨B, -, hplaq⟩ := exists_plaq_backgroundConfig_le C P eMc O Hc
  obtain ⟨Cb, hCb, hcur⟩ := exists_current_backgroundConfig_le C P eMc O Hc
  -- the exponents: `p₀ + r_F + 1 < q₀ ≤ q₁`
  have hq₀ := C.p₀_add_cascadeExponent_add_one_lt_q₀ hC
  have hq₁ := hq₀.trans_le hC.q₀_le_q₁
  -- for small couplings `B ε̄ < c_F 𝖺` and `C_b ε̄ < 𝖺`
  set c := C.cascadeCoeff * C.A₀
  have hsmall := C.eventually_forall_chainRunSetting_ref P eMc O Hc
    ((eventually_couplingThreshold_lt_stepRadius (B * c) (mul_pos hcF hcf) C.Cα₀_pos C.Cα₁_pos
      hq₀ hq₁).and
      (eventually_couplingThreshold_lt_stepRadius (Cb * c) hcf C.Cα₀_pos C.Cα₁_pos hq₀ hq₁))
  filter_upwards [hplaq, hcur, hsmall] with γ hplaq hcur hsmall hγ Z z hz hG
  obtain ⟨hP, hJ⟩ := hsmall hγ Z z.n
  set ε := (C.toParameterConstants γ hγ).admissibleConstants.cascadeBackgroundThreshold L
    Z.setting.ref z.n
  have hεc : ε = couplingThreshold c (C.p₀ + C.cascadeExponent + 1) (Z.setting.ref z.n) :=
    AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold (Z.setting.ref_pos z.n)
      (Z.setting.ref_lt_one z.n)
  rw [← mul_couplingThreshold, ← hεc] at hP hJ
  set Sc := Z.scales
  set α₀ := (Z.setting.parameterSystem Z.run.x).α₀ z.n
  set α₁ := (Z.setting.parameterSystem Z.run.x).α₁ z.n
  change B * ε < stepRadius (cF * cf) α₀ α₁ at hP
  change Cb * ε < stepRadius cf α₀ α₁ at hJ
  rw [← mul_stepRadius] at hP
  have hr : 0 < (Sc.spacing 0 / Sc.spacing z.n) ^ 2 :=
    pow_pos (div_pos (Sc.spacing_pos 0) (Sc.spacing_pos z.n)) 2
  have hε : 0 ≤ ε := (AdmissibleConstants.cascadeBackgroundThreshold_pos
    (le_trans (by norm_num) C.three_le_L) (Z.setting.ref_pos z.n)
    (Z.setting.ref_lt_one z.n)).le
  refine ofCurrent_mem_stepNbhd (by simp) hG z.isGField_backgroundConfig
    (stepRadius_pos hcf ((Z.setting.parameterSystem Z.run.x).α₀_pos z.n z.n_le)
      ((Z.setting.parameterSystem Z.run.x).α₁_pos z.n z.n_le))
    (fun x μ ν hμν _ ↦ (hplaq hγ Z z hz x μ ν hμν).trans_lt (mul_lt_mul_of_pos_right hP hr))
    (mul_nonneg hCb hε) hJ (fun b _ ↦ hcur hγ Z z hz hG b)

end ParameterConstants.ChainRunSetting

end WilsonLoop

end CoreLean
