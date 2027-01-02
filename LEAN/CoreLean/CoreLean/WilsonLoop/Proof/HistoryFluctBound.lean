module

public import CoreLean.WilsonLoop.Core.TorusMoment
public import CoreLean.WilsonLoop.Core.WLRegime
public import CoreLean.WilsonLoop.Proof.HistoryStepBetaContinuity
public import CoreLean.WilsonLoop.Proof.WLConstruction

/-!
# Finite fluctuation moments on histories of a tube

## Main statements

* `HasFluctKernelBound.eventually_abs_fluctMoment_le` sums a bound on the mixed
  polarisation kernel to bound the fluctuation moment on the same tori.
* `eventually_hasHistoryFluctBound_of_moment` transfers a finite moment bound to
  every history of every target for sufficiently small coupling.
* `eventually_hasHistoryFluctBound` combines these steps for the fluctuation part
  of [WL] `prop:coefficients`(i), conditional on the kernel estimate.

## Implementation notes

The moment bound and the existence of the coefficients of earlier steps can require
different small-step constants. Freeze the thresholds and couplings after the last
entry of the history and apply both estimates to these same sequences. The bound is
uniform in the history, while the first torus on which it holds may depend on it.

## References

* [WL] `lem:tube-couplings`, `def:tube-parameters`, `prop:construction-admissible`,
  `eq:beta-definition`, `eq:beta-split`, `lem:infinite-volume`, `prop:coefficients`(i).
* Core `prop:polarisation`(i), `thm:fluctuation-integral`(iii).
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop.ZeroCouplingSetting

open ConstructionConstants

variable {N L : ℕ} [NeZero N]

section

variable {G : GaugeGroup N} [CompactSpace G.carrier]

/-- The kernel estimate assumed here for the fluctuation family of [WL] `eq:beta-split`,
expected from Core `prop:polarisation`(i) and `thm:fluctuation-integral`(iii). For each
small step with the earlier limit coefficients, the mixed entry decays exponentially
with prefactor `A * ϑ k` on all sufficiently large tori of the chain. -/
def HasFluctKernelBound (P : ZeroCouplingSetting G L) (A δ γs Cs : ℝ) : Prop :=
  ∀ ϑ g β : ℕ → ℝ, IsStepRegime γs Cs ϑ g → ∀ k : ℕ,
    P.HasLimitCoefficients ϑ g β k → ∀ᶠ m in atTop,
      IsExpDecay (A * ϑ k) δ fun x ↦
        ‖polarisationKernel (P.fluctFunctional g β (stepCutoff ϑ) k m) 0 1 x‖

/-- The finite fluctuation moment in [WL] `prop:coefficients`(i), assuming the kernel
estimate. Summing the two coordinate factors against the exponential costs at most
the second exponential moment on `ℤ⁴`, independently of the torus. -/
theorem HasFluctKernelBound.eventually_abs_fluctMoment_le
    {P : ZeroCouplingSetting G L} {A δ γs Cs : ℝ} (h : P.HasFluctKernelBound A δ γs Cs)
    (hδ : 0 < δ) (ϑ g β : ℕ → ℝ) (hs : IsStepRegime γs Cs ϑ g)
    (k : ℕ) (hβ : P.HasLimitCoefficients ϑ g β k) :
    ∀ᶠ m in atTop, |P.fluctMoment ϑ g β k m| ≤ A * expMoment 4 2 δ * ϑ k := by
  filter_upwards [h ϑ g β hs k hβ] with m hm
  rw [← Real.norm_eq_abs, fluctMoment]
  simpa only [mul_right_comm A (ϑ k)] using (norm_polarisationBeta_le (d := 2) hδ hm)

/-- The finite fluctuation bound needed for [WL] `prop:coefficients`(i) on histories,
including those which do not follow the flow. Use the thresholds of `def:tube-parameters`(ii)
and the coefficients `stepBeta` of `eq:beta-definition`. The same `B` works for every
target and history, on all sufficiently large tori for that history. -/
def HasHistoryFluctBound (P : ZeroCouplingSetting G L) (PC : ParameterConstants L)
    (B : ℝ) : Prop :=
  ∀ (K : ℕ) (g : ℝ) (hg : 0 < g) (hle : g ≤ PC.γ₀) (k : ℕ), k < K →
    ∀ x ∈ (tube hg hle).histories K k, ∀ᶠ m in atTop,
      |P.fluctMoment (fun i ↦ PC.tubeThreshold (tube hg hle) K (min i k))
        (fun i ↦ (√(x (min i k)))⁻¹)
        (P.stepBeta (fun i ↦ PC.tubeThreshold (tube hg hle) K (min i k))
          (fun i ↦ (√(x (min i k)))⁻¹)) k m| ≤ B * couplingThreshold PC.A₀ PC.p₀ PC.γ

end

/-- Transfer the finite moment estimate in [WL] `prop:coefficients`(i), assumed here
for small steps, to the histories of the construction. By `lem:infinite-volume`(iii)
the earlier coefficients satisfy the limit condition. The reference coupling is at
most `γ` by `lem:tube-couplings` and `prop:construction-admissible`, so the threshold
comparison in `def:tube-parameters`(ii) costs a factor `A₁ / A₀` independent of `γ`. -/
theorem eventually_hasHistoryFluctBound_of_moment [NeZero L] {G : GaugeGroup N}
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (hb : ∀ᶠ P in wlRegime G L, ∃ A γs Cs : ℝ, 0 ≤ A ∧ 0 < γs ∧ 0 < Cs ∧
      ∀ ϑ g β : ℕ → ℝ, IsStepRegime γs Cs ϑ g → ∀ k : ℕ,
        P.HasLimitCoefficients ϑ g β k → ∀ᶠ m in atTop,
          |P.fluctMoment ϑ g β k m| ≤ A * ϑ k) :
    ∀ᶠ P in wlRegime G L, ∀ C : PreCouplingConstants L, 1 / 2 < C.p₀ →
      ∃ B : ℝ, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ hγ : C.IsSmallCoupling γ,
        P.HasHistoryFluctBound (C.toParameterConstants γ hγ) B := by
  filter_upwards [hb, (eventually_hasLimitCoefficients_stepBeta hsimple).filter_mono
    (wlRegime_le_regime G L)] with P ⟨A, γs, Cs, hA, hγs, hCs, hmom⟩ ⟨γβ, hγβ, Cβ, hCβ, hlim⟩
  intro C hp₀
  -- Choose the bound before imposing the smallness conditions for the two step regimes.
  refine ⟨A * (C.A₁ / C.A₀), ?_⟩
  obtain ⟨γ₁, hγ₁, hreg⟩ := C.exists_isStepRegime_history hp₀ hγs hCs
  obtain ⟨γ₂, hγ₂, hregβ⟩ := C.exists_isStepRegime_history hp₀ hγβ hCβ
  filter_upwards [Ioc_mem_nhdsGT hγ₁, Ioc_mem_nhdsGT hγ₂, Ioo_mem_nhdsGT zero_lt_one,
    Ioc_mem_nhdsGT (Real.exp_pos (-C.p₀))] with γ h₁ h₂ hlt hexp
  intro hγ K g hg hle k hk x hx
  let PC := C.toParameterConstants γ hγ
  let T := tube hg hle
  let S := ParameterConstants.TubeSetting.ofTube (PC := PC) T hk.le le_rfl
  let ϑ (i : ℕ) := PC.tubeThreshold T K (min i k)
  let u (i : ℕ) := (√(x (min i k)))⁻¹
  -- The two regimes hold for the same frozen sequences.
  have hs : IsStepRegime γs Cs ϑ u := hreg (PC := PC) rfl h₁.2 S (x := x) hx
  have hsβ : IsStepRegime γβ Cβ ϑ u := hregβ (PC := PC) rfl h₂.2 S (x := x) hx
  have hβ := hlim ϑ u hsβ k
  filter_upwards [hmom ϑ u _ hs k hβ] with m hm
  refine hm.trans ?_
  -- Compare the threshold at the reference coupling of step k with that at γ.
  dsimp only [ϑ]
  rw [min_self, ParameterConstants.tubeThreshold, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (couplingThreshold_le_couplingThreshold C.A₀_pos.le (T.ref_pos _) (T.ref_le_gamma _)
      hlt.2 hexp.2)
    (mul_nonneg hA (div_nonneg C.A₁_pos.le C.A₀_pos.le))

/-- The fluctuation part of the finite estimate in [WL] `prop:coefficients`(i)
for every history and all sufficiently large tori, with the constant chosen before
`γ`. The kernel estimate is assumed here, expected from Core `prop:polarisation`(i)
and `thm:fluctuation-integral`(iii). -/
theorem eventually_hasHistoryFluctBound [NeZero L] {G : GaugeGroup N}
    [CompactSpace G.carrier] [ConnectedSpace G.carrier] (hsimple : G.IsSimple)
    (hb : ∀ᶠ P in wlRegime G L, ∃ A δ γs Cs : ℝ, 0 < A ∧ 0 < δ ∧ 0 < γs ∧ 0 < Cs ∧
      P.HasFluctKernelBound A δ γs Cs) :
    ∀ᶠ P in wlRegime G L, ∀ C : PreCouplingConstants L, 1 / 2 < C.p₀ →
      ∃ B : ℝ, ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ hγ : C.IsSmallCoupling γ,
        P.HasHistoryFluctBound (C.toParameterConstants γ hγ) B := by
  apply eventually_hasHistoryFluctBound_of_moment hsimple
  filter_upwards [hb] with P ⟨A, δ, γs, Cs, hA, hδ, hγ, hC, h⟩
  exact ⟨A * expMoment 4 2 δ, γs, Cs, mul_nonneg hA.le (expMoment_nonneg _ _), hγ, hC,
    h.eventually_abs_fluctMoment_le hδ⟩

end CoreLean.WilsonLoop.ZeroCouplingSetting
