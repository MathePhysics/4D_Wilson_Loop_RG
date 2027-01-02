module

public import CoreLean.WilsonLoop.Proof.HistoryStepBetaContinuity
public import CoreLean.WilsonLoop.Proof.WLConstruction

/-!
# Coupling flow from fluctuation bounds on finite tori

## Main statements

* `ZeroCouplingSetting.tendsto_fluctMoment_historyStepBeta_sub` identifies the correction to
  the coefficient at zero coupling on a history.
* `ParameterConstants.abs_flowCoeff_sub_le` adds the error from the collected family.
* `ParameterConstants.abs_flowCoeff_sub_le_of_fluctMoment` bounds the total error on a
  history in terms of `γ` before choosing a flow tolerance.
* `ZeroCouplingSetting.eventually_abs_flowCoeff_sub_le_of_fluctMoment_bound` gives this bound for
  small `γ` on every history with an eventual bound on its finite fluctuation moments, and
  `TermConstants.tendsto_couplingThreshold_add_Ec` its limit `0`.
* `ZeroCouplingSetting.eventually_exists_flowData_of_fluctMoment_bound` constructs `FlowData`
  with the coefficients of [WL] `def:construction`, given the one-loop window, an eventual
  bound on the finite fluctuation moments for each history and a collected coefficient
  satisfying `ConstructionConstants.IsCollectedCoeff`.

## Implementation notes

For the limit we extend a history constantly after its last index, both for couplings and
for thresholds. This puts the sequences in the regime of `eventually_exists_tendsto_moments`
without changing the first coefficient. The error bound still depends on `γ` when the
second coefficient is added. Only then do we use the fixed positive tolerance of `FlowData`.

## References

* [WL] `def:construction`, `eq:beta-definition`, `eq:beta-split`, `lem:infinite-volume`(iii),(iv),
  `prop:coefficients`(i),(ii), `thm:one-loop-window`, `eq:flow-gamma`, `thm:coupling-flow`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

open ConstructionConstants

variable {N L : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-- [WL] `eq:beta-split` on a history. Given convergence of the two moments with the
indicated limits (as in `lem:infinite-volume`(iii)), the fluctuation moment tends to the
difference between the first coefficient and the coefficient at zero coupling. The sequences
used for the limits need only agree with the history and its thresholds through `k`
(`lem:infinite-volume`(iv)). -/
theorem ZeroCouplingSetting.tendsto_fluctMoment_historyStepBeta_sub
    (P : ZeroCouplingSetting G L) (ϑ x : ℕ → ℝ) {ϑ' g : ℕ → ℝ} {k : ℕ} {f : ℝ}
    (hg : ∀ i ≤ k, (√(x i))⁻¹ = g i) (hϑ : ∀ i ≤ k, ϑ i = ϑ' i)
    (hf : Tendsto (P.fluctMoment ϑ' g (P.stepBeta ϑ' g) k) atTop (𝓝 f))
    (hstep : Tendsto (P.stepMoment ϑ' g (P.stepBeta ϑ' g) k) atTop
      (𝓝 (zeroCouplingCoeff P k + f))) :
    Tendsto (P.fluctMoment ϑ' g (P.stepBeta ϑ' g) k) atTop
      (𝓝 (P.historyStepBeta ϑ k x - zeroCouplingCoeff P k)) := by
  have hβ : P.historyStepBeta ϑ k x = P.stepBeta ϑ' g (k + 1) :=
    stepBeta_congr hg hϑ (k + 1) le_rfl
  rw [hβ, stepBeta_succ, hstep.limUnder_eq, add_sub_cancel_left]
  exact hf

/-- Adding the collected term increases the error relative to any `b` by at most
`C₉ C_δ E^c(γ)`, uniformly in the target, step and history. The size bound at the reference
coupling is assumed here in `IsCollectedCoeff` (expected from [WL] `prop:coefficients`(i)). -/
theorem ParameterConstants.abs_flowCoeff_sub_le (PC : ParameterConstants L)
    {P : ZeroCouplingSetting G L} {T : TermConstants} {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ}
    (hβc : PC.IsCollectedCoeff T βc) {g : ℝ} (hg : 0 < g) (hle : g ≤ PC.γ₀)
    {K k : ℕ} (hk : k < K) {x : ℕ → ℝ} (hx : x ∈ (tube hg hle).histories K k)
    {b ε : ℝ} (hβ : |P.historyStepBeta (PC.tubeThreshold (tube hg hle) K) k x - b| ≤ ε) :
    |PC.flowCoeff P βc (tube hg hle) K k x - b| ≤ ε + T.C₉ * T.Cδ * T.Ec PC.γ := by
  rw [flowCoeff, tube_gbar, add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add hβ ?_)
  refine (hβc.abs_le K g hg hle k hk x hx).trans ?_
  exact mul_le_mul_of_nonneg_left
    (T.Ec_le_Ec ((tube hg hle).ref_pos _).le ((tube hg hle).ref_le_gamma _))
    (mul_nonneg T.C₉_nonneg T.Cδ_nonneg)

/-- The two contributions to the error in [WL] `prop:coefficients`(i) on a history,
using `eq:beta-split` for sequences agreeing with the history through `k`. The two moment
limits are assumed here (expected from `lem:infinite-volume`(iii) and `eq:beta-split`).
We also assume the eventual fluctuation bound on the covering tori for this history
and the collected estimate in `IsCollectedCoeff`, both expected from the finite
polarisation bound (Core `prop:polarisation`(i)) as in the proof of `prop:coefficients`(i). -/
theorem ParameterConstants.abs_flowCoeff_sub_le_of_fluctMoment
    (PC : ParameterConstants L) {P : ZeroCouplingSetting G L}
    {T : TermConstants} {βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ}
    (hβc : PC.IsCollectedCoeff T βc) {g : ℝ} (hg : 0 < g) (hle : g ≤ PC.γ₀)
    {K k : ℕ} (hk : k < K) {x : ℕ → ℝ} (hx : x ∈ (tube hg hle).histories K k)
    {ϑ v : ℕ → ℝ} {f B : ℝ}
    (hv : ∀ i ≤ k, (√(x i))⁻¹ = v i)
    (hϑ : ∀ i ≤ k, PC.tubeThreshold (tube hg hle) K i = ϑ i)
    (hf : Tendsto (P.fluctMoment ϑ v (P.stepBeta ϑ v) k) atTop (𝓝 f))
    (hs : Tendsto (P.stepMoment ϑ v (P.stepBeta ϑ v) k) atTop
      (𝓝 (zeroCouplingCoeff P k + f)))
    (hb : ∀ᶠ m in atTop, |P.fluctMoment ϑ v (P.stepBeta ϑ v) k m| ≤
      B * couplingThreshold PC.A₀ PC.p₀ PC.γ) :
    |PC.flowCoeff P βc (tube hg hle) K k x - zeroCouplingCoeff P k| ≤
      B * couplingThreshold PC.A₀ PC.p₀ PC.γ + T.C₉ * T.Cδ * T.Ec PC.γ := by
  have hlim := P.tendsto_fluctMoment_historyStepBeta_sub _ x hv hϑ hf hs
  exact PC.abs_flowCoeff_sub_le hβc hg hle hk hx (le_of_tendsto hlim.abs hb)

/-- The error `δ'(γ)` of [WL] `prop:coefficients`(i) tends to `0` with `γ`, for fixed constants `T`
of the terms: the threshold does, and `E^c(γ) = E^c_0 γ^{κ₀ - 4}` does since `κ₀ > 4`. -/
theorem TermConstants.tendsto_couplingThreshold_add_Ec (T : TermConstants) (B c p : ℝ) :
    Tendsto (fun γ ↦ B * couplingThreshold c p γ + T.C₉ * T.Cδ * T.Ec γ) (𝓝[>] 0) (𝓝 0) := by
  simpa using ((tendsto_couplingThreshold c p).const_mul B).add
    (T.tendsto_Ec.const_mul (T.C₉ * T.Cδ))

/-- **The error of [WL] `prop:coefficients`(i) on a history with bounded fluctuation moments.** For
every small `γ`, the coefficient of a history differs from the coefficient at zero coupling by at
most `B ε(γ) + C₉ C_δ E^c(γ)`, if `B ε(γ)` bounds the finite fluctuation moments of this history
eventually along the chain. The bound on the moments is assumed here (it is
`ZeroCouplingSetting.HasHistoryFluctBound` for all histories together), and so are the properties of
the collected coefficient. The moments converge by `lem:infinite-volume`(iii). -/
theorem ZeroCouplingSetting.eventually_abs_flowCoeff_sub_le_of_fluctMoment_bound
    [NeZero L] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ C : PreCouplingConstants L, 1 / 2 < C.p₀ →
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ) (PC : ParameterConstants L),
        PC = C.toParameterConstants γ hγ →
        ∀ (T : TermConstants) (βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ), PC.IsCollectedCoeff T βc →
        ∀ (K : ℕ) (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (k : ℕ), k < K →
          ∀ x ∈ (tube hg hle).histories K k, ∀ B : ℝ,
            (∀ᶠ m in atTop, |P.fluctMoment
              (fun i ↦ PC.tubeThreshold (tube hg hle) K (min i k))
              (fun i ↦ (√(x (min i k)))⁻¹)
              (P.stepBeta (fun i ↦ PC.tubeThreshold (tube hg hle) K (min i k))
                (fun i ↦ (√(x (min i k)))⁻¹)) k m| ≤ B * couplingThreshold C.A₀ C.p₀ γ) →
            |PC.flowCoeff P βc (tube hg hle) K k x - zeroCouplingCoeff P k| ≤
              B * couplingThreshold C.A₀ C.p₀ γ + T.C₉ * T.Cδ * T.Ec γ := by
  filter_upwards [eventually_exists_tendsto_moments hsimple] with P ⟨γs, hγs, Cs, hCs, hmom⟩
  intro C hp₀
  obtain ⟨γ₁, hγ₁, hreg⟩ := C.exists_isStepRegime_history hp₀ hγs hCs
  filter_upwards [Ioc_mem_nhdsGT hγ₁] with γ hγ₁'
  intro hγ PC hPC T βc hβc K g hg hle k hk x hx B hbound
  subst PC
  let PC := C.toParameterConstants γ hγ
  -- Freeze the two sequences beyond k so that the step conditions hold at every index.
  let S := ParameterConstants.TubeSetting.ofTube (PC := PC) (tube hg hle) hk.le le_rfl
  let ϑ := PC.tubeThreshold (tube hg hle) K
  have hs : IsStepRegime γs Cs (fun i ↦ ϑ (min i k)) (fun i ↦ (√(x (min i k)))⁻¹) :=
    hreg (PC := PC) rfl hγ₁'.2 S (x := x) hx
  obtain ⟨f, hf, hstep⟩ := hmom _ _ hs k
  exact PC.abs_flowCoeff_sub_le_of_fluctMoment hβc hg hle hk hx
    (fun i hi ↦ by rw [min_eq_left hi]) (fun i hi ↦ by rw [min_eq_left hi]) hf hstep hbound

/-- **Flow data for the construction of [WL]** (`def:construction`, `thm:coupling-flow`).
Assume the window of `thm:one-loop-window` and the finite fluctuation bound expected from
the proof of `prop:coefficients`(i). That proof takes
`B = C₉ C₇ C₁₁ C_δ max {5 A₁ / (3 A₀), π C₁₂}`. Here any fixed `B` before `γ` suffices,
and the bound need only hold eventually along the chain for each history. The collected
coefficient and its properties are assumed here (expected from `eq:beta-definition` and
`prop:coefficients`). The construction of the run must supply this same coefficient.

For all sufficiently small `γ` the sum of the two errors fits the prescribed positive
tolerance `C.δ` (`eq:flow-gamma`). For each valid target, equality with `flowCoeff` holds
as functions of the order and the history, as required by
`FlowData.isWLConstruction_rgConstructionOfSteps`. -/
theorem ZeroCouplingSetting.eventually_exists_flowData_of_fluctMoment_bound
    [NeZero L] [ConnectedSpace G.carrier] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.wlRegime G L, ∀ (T : TermConstants)
      (C : PreCouplingConstants L), C.toConstructionExponents.IsStageZero →
      C.A = 2 * G.oneLoopCoefficient * Real.log L → 0 < C.δ →
      (∀ m n : ℕ, m < n → |∑ j ∈ Finset.Ico m n, zeroCouplingCoeff P j -
        C.A * ((n : ℝ) - m)| ≤ C.CW) →
      ∀ B : ℝ, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (PC : ParameterConstants L), PC = C.toParameterConstants γ hγ →
        ∀ βc : ℕ → ℝ → ℕ → (ℕ → ℝ) → ℝ, PC.IsCollectedCoeff T βc →
        (∀ (K : ℕ) (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (k : ℕ), k < K →
          ∀ x ∈ (tube hg hle).histories K k,
            ∀ᶠ m in atTop, |P.fluctMoment
              (fun i ↦ PC.tubeThreshold (tube hg hle) K (min i k))
              (fun i ↦ (√(x (min i k)))⁻¹)
              (P.stepBeta (fun i ↦ PC.tubeThreshold (tube hg hle) K (min i k))
                (fun i ↦ (√(x (min i k)))⁻¹)) k m| ≤ B * couplingThreshold C.A₀ C.p₀ γ) →
        ∃ F : FlowData G.oneLoopCoefficient L (zeroCouplingCoeff P),
          F.toConstructionConstants = PC.toConstructionConstants ∧
          ∀ (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (K : ℕ),
            F.β K g = PC.flowCoeff P βc (tube hg hle) K := by
  apply Eventually.filter_mono (wlRegime_le_regime G L)
  filter_upwards [eventually_abs_flowCoeff_sub_le_of_fluctMoment_bound hsimple,
    eventually_continuousOn_historyStepBeta hsimple] with P hcoeff hcont
  intro T C hC hA hδ hwindow B
  have hp₀ : 1 / 2 < C.p₀ :=
    lt_trans (by norm_num : (1 : ℝ) / 2 < 37 / 2) hC.thirtySeven_div_two_lt_p₀
  -- Choose γ before the target, the collected coefficient and the history.
  have hsmall : ∀ᶠ γ in 𝓝[>] (0 : ℝ),
      B * couplingThreshold C.A₀ C.p₀ γ + T.C₉ * T.Cδ * T.Ec γ < C.δ :=
    (T.tendsto_couplingThreshold_add_Ec B C.A₀ C.p₀).eventually_lt_const hδ
  filter_upwards [hcoeff C hp₀, hcont C hp₀, hsmall] with γ hβ' hc herror
  intro hγ PC hPC βc hβc hbound
  subst PC
  let PC := C.toParameterConstants γ hγ
  let β (K : ℕ) (g : ℝ) :=
    if h : 0 < g ∧ g ≤ PC.γ₀ then PC.flowCoeff P βc (tube h.1 h.2) K else 0
  have hβ (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (K : ℕ) :
      β K g = PC.flowCoeff P βc (tube hg hle) K :=
    dite_eq_left ⟨hg, hle⟩
  refine ⟨{ toConstructionConstants := PC.toConstructionConstants
            A_eq := hA
            β := β
            abs_sum_b_sub_le := hwindow
            continuousOn_β := ?_
            abs_β_sub_le := ?_ }, rfl, hβ⟩
  · intro K g hg hle k hk
    rw [hβ g hg hle]
    exact (hc hγ (tube hg hle) K k hk).add (hβc.continuousOn K g hg hle k hk)
  · intro K g hg hle k hk x hx
    rw [hβ g hg hle]
    exact (hβ' hγ PC rfl T βc hβc K g hg hle k hk x hx B
      (hbound K g hg hle k hk x hx)).trans herror.le

end CoreLean.WilsonLoop
