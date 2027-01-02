module

public import CoreLean.WilsonLoop.Proof.BlockAverage
public import CoreLean.WilsonLoop.Proof.StoppingTermsOfRun

/-!
# The total mass along the run, and the density `ϱ₀` as the bare measure — [WL] `eq:two-integrals`

[WL] (`sec:two-integrals`) writes the expectation of the observable as a quotient of two integrals,
`𝔼_K[W_𝒞] = Z_K(𝒞) / Z_K` with `Z_K(𝒞) = ∫ W_𝒞 ϱ₀` and `Z_K = ∫ ϱ₀` (`eq:two-integrals`), and
carries both along the construction: "Each operation of the construction preserves the integral of
a density: the block averaging `T` does … and the `𝐑`-operation does … Hence `Z_K = ∫ ϱ_k(V_k) dV_k`
for every `k ≤ K`".  The numerator is `complexIntegral_numeratorDensity` (`eq:numerator-integral`).
This file proves the denominator, and identifies the density `ϱ₀` of the Core
(`Density.initial`) with the bare measure of the lattice theory (`bareMeasure`), so that the number
of the identity at the stopping step (`TubeSetting.stoppingValue`) is the expectation of the
lattice theory divided by the normalisation.

## Main statements

* `RunData.totalMass_next`: one step `ϱ ↦ 𝐑 F T ϱ` of the construction keeps the total mass of the
  fresh density `F T ϱ` (Core `lem:r-integrals`); `RunData.totalMass_next_of_eq_zero`: with the
  factor one, it keeps the total mass of `ϱ` (Core `thm:step-density`, `lem:r-integrals`).
* `TubeSetting.totalMass_historyDensity_of_isFlow`: **[WL] `sec:two-integrals`, `Z_K = ∫ ϱ_k`**:
  along a flow, the total mass of `ϱ^h_n` is that of `ϱ₀`.
* `Density.initialWeight_eq_gibbsWeight`, `Density.toMeasure_initial`,
  `Density.complexIntegral_initialTerm`, `Density.totalMass_initial`: the weight of `ϱ₀` is the
  Gibbs weight at `β = g₀⁻²`, its measure is `bareMeasure`, its integral against `W` is
  `numerator`, and its total mass is the partition function.
* `TubeSetting.stoppingValue_eq_expect_div_of_isFlow`: **[WL] `eq:two-integrals`** at the stopping
  step: along a flow, `∫ N_n / (∑_ℓ Z_ℓ · κ) = 𝔼[W] / κ`, the expectation of the lattice theory at
  `β = x₀` on the torus of the order `0`.

## Implementation notes

`weightedAction_const` belongs to `Lattice/WeightedAction.lean`; it is stated here because that
module is imported by most of the folder.

## References

* [WL] `sec:two-integrals`: `eq:two-integrals`, `eq:numerator-integral`; `thm:stopping-identity`
  (the first paragraph of the proof).
* Core `thm:inductive`(i), `thm:step-density`, `lem:r-integrals`.
-/

@[expose] public section

open MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- The action with a constant weight `c` is `c` times the action. -/
theorem weightedAction_const {n : ℕ} [NeZero n] (c : ℝ) (U : Config N n) :
    weightedAction (fun _ ↦ c) U = c * action U := by
  rw [show (fun _ : Site n ↦ c) = c • (1 : Site n → ℝ) by ext; simp, weightedAction_smul,
    weightedAction_one]

variable {C : CubeSystem} {G : GaugeGroup N}

/-! ### The density `ϱ₀` and the bare measure -/

namespace Density

/-- **The weight of `ϱ₀` is the Gibbs weight at `β = g₀⁻²`** ([WL] `eq:two-integrals`,
`eq:lattice-measure`): `e^{−g₀⁻² A(V₀)}`, read on the torus of the order `0`, whose side is that of
the cube system (`CubeSystem.cellNum_zero`). -/
theorem initialWeight_eq_gibbsWeight [NeZero N] (g₀ : ℝ) (V : GField G (C.cellNum 0)) :
    initialWeight g₀ V = (gibbsWeight G (g₀ ^ 2)⁻¹ V : ℂ) := by
  have him : (action V.toConfig).im = 0 := by
    simpa using im_weightedAction_eq_zero 1 (GField.isGaugeField_toConfig V)
  rw [initialWeight, weightedAction_const, GField.toConfig_cast, action_cast, gibbsWeight,
    Complex.ofReal_exp]
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, him]

variable [CompactSpace G.carrier] [NeZero N]

/-- **The measure of `ϱ₀` is the bare measure** `e^{−g₀⁻² A(U)} dU` ([WL] `eq:two-integrals`,
without the constant `E`, which cancels). -/
theorem toMeasure_initial (g : ℕ → ℝ) :
    (initial (C := C) (G := G) g).toMeasure = bareMeasure G (C.cellNum 0) (g 0 ^ 2)⁻¹ := by
  have e : (initialTerm (C := C) (G := G) (g 0)).toMeasure =
      bareMeasure G (C.cellNum 0) (g 0 ^ 2)⁻¹ := by
    change Measure.map (id : GField G (C.cellNum 0) → _) ((haarField G (C.cellNum 0)).withDensity
      fun V ↦ ((initialWeight (g 0) V).re.toNNReal : ℝ≥0∞)) = _
    rw [Measure.map_id, bareMeasure]
    congr 1
    funext V
    rw [initialWeight_eq_gibbsWeight, Complex.ofReal_re]
    rfl
  have : Unique (initial (C := C) (G := G) g).toDensityExpansion.toTermExpansion.Index :=
    inferInstanceAs (Unique PUnit)
  ext s hs
  rw [Density.toMeasure, DensityExpansion.toMeasure, TermExpansion.toMeasure,
    Measure.sum_apply _ hs, tsum_fintype, Fintype.sum_unique]
  exact congrArg (· s) e

/-- **The integral of `W` against `ϱ₀` is `Z_K(𝒞) = ∫ W ϱ₀`** ([WL] `eq:two-integrals`). -/
theorem complexIntegral_initialTerm (g₀ : ℝ) (W : GField G (C.cellNum 0) → ℂ) :
    (initialTerm (C := C) (G := G) g₀).complexIntegral W =
      numerator G (C.cellNum 0) (g₀ ^ 2)⁻¹ W := by
  simp only [ExpansionTerm.complexIntegral, numerator, initialTerm_integrand, initialTerm_measure,
    initialTerm_toBlock, id, smul_eq_mul]
  exact integral_congr_ae <| .of_forall fun V ↦
    congrArg (· * W V) (initialWeight_eq_gibbsWeight g₀ V)

/-- **The integral of `W` against the term of `ϱ₀` is `Z_K(𝒞) = ∫ W ϱ₀`**
(`complexIntegral_initialTerm`). -/
theorem complexIntegral_term_initial (g : ℕ → ℝ) (i : (initial (C := C) (G := G) g).Index)
    (W : GField G (C.cellNum 0) → ℂ) :
    ((initial g).term i).complexIntegral W = numerator G (C.cellNum 0) (g 0 ^ 2)⁻¹ W :=
  complexIntegral_initialTerm (g 0) W

/-- **The total mass of `ϱ₀` is the partition function `Z_K = ∫ ϱ₀`** ([WL] `eq:two-integrals`). -/
theorem totalMass_initial (g : ℕ → ℝ) :
    (initial (C := C) (G := G) g).totalMass =
      ENNReal.ofReal (partitionFunction G (C.cellNum 0) (g 0 ^ 2)⁻¹) := by
  rw [← toMeasure_apply_univ_eq_totalMass, toMeasure_initial, bareMeasure_apply_univ]

end Density

/-! ### One step of the construction keeps the total mass -/

namespace RunData

variable [CompactSpace G.carrier] [NeZero N] [ConnectedSpace G.carrier] (𝔇 : RunData C G) {n : ℕ}
  {ϱ : Density C G n} {f : ∀ i, (ϱ.term i).ComponentForm} {hk : n < C.k}
  {𝔥 : ϱ.TermMarks hk.le} {a : ℝ}

/-- **The operation `𝐑` keeps the total mass of the fresh density** (Core `lem:r-integrals`, [WL]
`sec:two-integrals`: "the `𝐑`-operation does"): for a positive density `ϱ` whose fresh density
`F T ϱ` has terms of a fresh density with integrals over the old fields and the hypotheses of
`lem:r-integrals`, `𝐑 F T ϱ` has the total mass of `F T ϱ`
(`Density.toMeasure_rCoreMeanOn_apply_univ`). -/
theorem totalMass_next (hpos : ϱ.toDensityExpansion.IsPositive)
    (hD : 𝔇.HasROperationData f hk 𝔥 a)
    (hS : (𝔇.fresh f hk a).IsIntegratedOutSetting (𝔇.op (n + 1)) (𝔇.oldComponents f hk 𝔥 a)
      (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c)
    (h : (𝔇.fresh f hk a).IsRIntegralsSetting (𝔇.op (n + 1)) (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL
      (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s) :
    (𝔇.next f hk 𝔥 a).totalMass = (𝔇.fresh f hk a).totalMass := by
  rw [← Density.toMeasure_apply_univ_eq_totalMass,
    ← Density.toMeasure_apply_univ_eq_totalMass]
  exact Density.toMeasure_rCoreMeanOn_apply_univ
    (Density.isConstruction_constructionROperationData _ _ _ _ _ _) hS
    hD Density.markedOldComponents_subset (𝔇.isPositive_fresh hpos hk a) h

/-- **One step of the construction with the factor one keeps the total mass** ([WL]
`sec:two-integrals`: "Each operation of the construction preserves the integral of a density";
Core `thm:step-density`, `lem:r-integrals`): for step data of the construction satisfying the
hypotheses of `lem:step-term`, `T ϱ` has the total mass of `ϱ`
(`Density.StepData.Hyp.toMeasure_step_apply_univ`), and `𝐑` keeps it (`totalMass_next`). -/
theorem totalMass_next_of_eq_zero (ha : a = 0) {σ : ϱ.StepData 𝔇.c hk}
    (hσ : 𝔇.stepData f hk = some σ) (hhyp : σ.Hyp) (hpos : ϱ.toDensityExpansion.IsPositive)
    (hD : 𝔇.HasROperationData f hk 𝔥 a)
    (hS : (𝔇.fresh f hk a).IsIntegratedOutSetting (𝔇.op (n + 1)) (𝔇.oldComponents f hk 𝔥 a)
      (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s 𝔇.c)
    (h : (𝔇.fresh f hk a).IsRIntegralsSetting (𝔇.op (n + 1)) (𝔇.oldComponents f hk 𝔥 a) 𝔇.hL
      (𝔇.c.stageNumbers ϱ.couplings.coupling) 𝔇.s) :
    (𝔇.next f hk 𝔥 a).totalMass = ϱ.totalMass := by
  subst ha
  have e : (𝔇.fresh f hk 0).totalMass = (ϱ.step σ).totalMass := by
    rw [𝔇.fresh_zero, hσ]
    rfl
  rw [𝔇.totalMass_next hpos hD hS h, e, ← Density.toMeasure_apply_univ_eq_totalMass,
    ← Density.toMeasure_apply_univ_eq_totalMass]
  exact hhyp.toMeasure_step_apply_univ hpos

end RunData

/-! ### The total mass along the run of a history -/

namespace ParameterConstants.TubeSetting

variable [CompactSpace G.carrier] [NeZero N] {L : ℕ} {PC : ParameterConstants L}
  (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- **[WL] `sec:two-integrals`: `Z_K = ∫ ϱ_k(V_k) dV_k` along a flow** ("Each operation of the
construction preserves the integral of a density … Hence `Z_K = ∫ ϱ_k(V_k) dV_k` for every
`k ≤ K`"): for a history of the tube which is a flow up to the order `n` (the factors `F_{j+1}` are
one, [WL] `def:construction`), and run data with the hypotheses of
`complexIntegral_numeratorDensity` (the numbers of the steps, `HasRegularHistories`,
`HasRIntegralsSteps`), the total mass of `ϱ^h_n` is that of `ϱ₀`.  By induction on `n` with
`RunData.totalMass_next_of_eq_zero`: the step data of `exists_isConstruction_historyDensity` satisfy
the hypotheses of `lem:step-term` (`stepData_hyp_historyDensity`), the terms of `F T ϱ^h_n` have
integrals over the old fields (`hasROperationData_historyDensity`), are terms of a fresh density
(`isIntegratedOutSetting_fresh_historyDensity`), and satisfy the hypotheses of `lem:r-integrals`
(`HasRIntegralsSteps`). -/
theorem totalMass_historyDensity_of_isFlow [ConnectedSpace G.carrier] (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) (hrun : S.HasRIntegralsSteps 𝔇 β x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hflow : ∀ j < n, historyCoeff β x j = 0) :
    (S.historyDensity 𝔇 β x n hn).totalMass =
      (Density.initial (C := S.cubeSystem) (G := G) (S.parameterSystem x).coupling).totalMass := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn' : n < S.k := hn
    have hnum' : ∀ j ≤ n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j :=
      fun j hj ↦ hnum j (Nat.lt_succ_of_le hj)
    obtain ⟨σ, -, hσ⟩ := 𝔇.exists_stepData_eq_some
      (S.exists_isConstruction_historyDensity 𝔇 β x hR hn' (hnum n n.lt_succ_self))
    rw [S.historyDensity_succ 𝔇 β x n hn, 𝔇.totalMass_next_of_eq_zero (hflow n n.lt_succ_self) hσ
      (S.stepData_hyp_historyDensity 𝔇 β x hR hop hx hreg hn' hnum' σ hσ)
      (S.isPositive_historyDensity 𝔇 β x n hn'.le)
      (S.hasROperationData_historyDensity 𝔇 β x hR hop hroom hx hreg hn)
      (S.isIntegratedOutSetting_fresh_historyDensity 𝔇 β x hR hop hx hn' hnum')
      (hrun n hn' hnum')]
    exact ih hn'.le (fun j hj ↦ hnum j (hj.trans n.lt_succ_self))
      (fun j hj ↦ hflow j (hj.trans n.lt_succ_self))

/-- `g_j⁻² = x_j`: the couplings of the system of parameters of `x` are `g_j = x_j^{-1/2}`. -/
theorem inv_sq_parameterSystem_coupling {j : ℕ} (hx : 0 ≤ x j) :
    ((S.parameterSystem x).coupling j ^ 2)⁻¹ = x j := by
  rw [parameterSystem_coupling, inv_pow, inv_inv, Real.sq_sqrt hx]

/-- **[WL] `eq:two-integrals` at the stopping step: `∫ N_n / (∑_ℓ Z_ℓ · κ) = 𝔼[W] / κ` along a
flow** ([WL], the proof of `thm:stopping-identity`: "`Z_K(𝒞) = ∫ N_{K'}`, `Z_K = ∑_ℓ Z_ℓ`"): under
the hypotheses of `complexIntegral_numeratorDensity`, the number of the identity at the order `n`
(`stoppingValue`) is the expectation of `W` in the lattice theory at `β = x₀ = g₀⁻²` on the torus
of the order `0`, divided by `κ`.  The numerator is `∫ W ϱ₀ = Z_K(𝒞)`
(`stoppingValue_eq_of_isFlow`, `Density.complexIntegral_initialTerm`), the total mass is
`∫ ϱ₀ = Z_K` (`totalMass_historyDensity_of_isFlow`, `Density.totalMass_initial`), and
`𝔼[W] = Z_K(𝒞) / Z_K` (`expect_eq_numerator_div`). -/
theorem stoppingValue_eq_expect_div_of_isFlow [ConnectedSpace G.carrier]
    (W : GField G (S.cubeSystem.cellNum 0) → ℂ) (hW : Measurable W) (hR : S.IsRunData 𝔇)
    (hop : S.IsOperationNumbers 𝔇) (hroom : S.IsStageRoomNumbers 𝔇)
    (hx : S.tube.IsHistory S.K S.k x)
    (hreg : S.HasRegularHistories 𝔇) (hrun : S.HasRIntegralsSteps 𝔇 β x) {n : ℕ} (hn : n ≤ S.k)
    (hnum : ∀ j < n, 𝔇.IsStepNumbers (S.parameterSystem x).coupling j)
    (hflow : ∀ j < n, historyCoeff β x j = 0) (hWb : ∃ B, ∀ V, ‖W V‖ ≤ B)
    (hWu : ∀ (u : GaugeTransform G.carrier (S.cubeSystem.cellNum 0)) V, W (u • V) = W V)
    (κ : ℂ) :
    S.stoppingValue 𝔇 β x W hW n hn κ = expect G (S.cubeSystem.cellNum 0) (x 0) W / κ := by
  rw [S.stoppingValue_eq_of_isFlow 𝔇 β x W hW hR hop hroom hx hreg hrun hn hnum hflow hWb hWu κ,
    S.totalMass_historyDensity_of_isFlow 𝔇 β x hR hop hroom hx hreg hrun hn hnum hflow,
    Density.totalMass_initial, S.inv_sq_parameterSystem_coupling x (hx.pos (Nat.zero_le _)).le,
    ENNReal.toReal_ofReal (partitionFunction_pos G _).le, expect_eq_numerator_div, div_div]
  -- The index of the term of `ϱ₀` is `PUnit` only up to unfolding `Density.initial`.
  exact congrArg (· / _) ((Density.complexIntegral_term_initial _ _ W).trans
    (by rw [S.inv_sq_parameterSystem_coupling x (hx.pos (Nat.zero_le _)).le]))

end ParameterConstants.TubeSetting

end WilsonLoop

end CoreLean
