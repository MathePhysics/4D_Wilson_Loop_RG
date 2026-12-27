module

public import CoreLean.WilsonLoop.Core.StepBetaContinuity
public import CoreLean.WilsonLoop.Proof.CouplingFlow
public import CoreLean.WilsonLoop.Proof.FirstFamilyCoefficients
public import CoreLean.WilsonLoop.Proof.ParameterConstantsExist

/-!
# Continuity of the coefficients of the first family on the histories of a tube

## Main statement

* `ZeroCouplingSetting.eventually_continuousOn_historyStepBeta` is the first family's
  contribution to [WL] `prop:coefficients`(ii). The second family has its own coefficient.

## Implementation notes

The thresholds are written out as in [WL] `def:tube-parameters`(ii). This is definitionally
`ParameterConstants.tubeThreshold` in the construction, which imports this file.
The set `tube.histories K k` carries the topology induced by the product topology on sequences.
Both membership and the coefficient depend only on entries through `k`.

## References

* [WL] `def:tube`, `def:tube-parameters`, `eq:beta-definition`, `eq:beta-split`,
  `lem:infinite-volume`(iii), `prop:coefficients`(ii).
* Core `thm:small-field-step`(v), `prop:coupling-continuity`.
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

/-- **Continuity of the coefficient of the first family on histories**
([WL] `prop:coefficients`(ii), Core `prop:coupling-continuity`). For fixed construction
constants with `1/2 < p₀`, the bound on `γ` is uniform in the tube, the cutoff, the step
and the history. This exponent condition suffices for `exists_isStepRegime_history`.
The proof uses only the chain of tori defining the coefficient, so the block size of
that chain need not equal the block size of a tube setting.

The induction in `eventually_continuousOn_stepBeta` uses the decomposition
`eq:beta-split` on each torus and the uniform error in `lem:infinite-volume`(iii)
to give continuity of the limit in `eq:beta-definition`. Apply it to the continuous
inverse square roots of the history entries. Freeze both couplings and thresholds
after `k` to meet the small-step conditions at every index without changing the
coefficient of step `k + 1`. -/
theorem ZeroCouplingSetting.eventually_continuousOn_historyStepBeta
    {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {L : ℕ} [NeZero L] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ C : PreCouplingConstants L, 1 / 2 < C.p₀ →
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (tube : Tube (C.toParameterConstants γ hγ).toTubeClass) (K k : ℕ), k < K →
          ContinuousOn (P.historyStepBeta
            (fun j ↦ C.A₁ / C.A₀ * couplingThreshold C.A₀ C.p₀ (tube.ref (K - j))) k)
            (tube.histories K k) := by
  filter_upwards [eventually_continuousOn_stepBeta.{0} hsimple] with P ⟨γs, hγs, Cs, hCs, hc⟩
  intro C hp₀
  obtain ⟨γ₁, hγ₁, hreg⟩ := C.exists_isStepRegime_history hp₀ hγs hCs
  filter_upwards [Ioc_mem_nhdsGT hγ₁] with γ hγ₁'
  intro hγ tube K k hk
  -- A torus large enough for the grids lets us apply the uniform estimate for histories.
  let PC := C.toParameterConstants γ hγ
  let S := ParameterConstants.TubeSetting.ofTube (PC := PC) tube hk.le le_rfl
  let ϑ (i : ℕ) := C.A₁ / C.A₀ * couplingThreshold C.A₀ C.p₀ (tube.ref (K - i))
  let g (x : ℕ → ℝ) (i : ℕ) := (√(x (min i k)))⁻¹
  have hs (x : ℕ → ℝ) (hx : x ∈ tube.histories K k) :
      IsStepRegime γs Cs (fun i ↦ ϑ (min i k)) (g x) :=
    hreg (PC := PC) rfl hγ₁'.2 S (x := x) hx
  have hg (i : ℕ) (hi : i ≤ k) : ContinuousOn (fun x ↦ g x i) (tube.histories K k) := by
    simp only [g, min_eq_left hi]
    refine (continuous_apply i).sqrt.continuousOn.inv₀ ?_
    intro x hx
    exact (Real.sqrt_pos.2 (Tube.IsHistory.pos hx hi)).ne'
  refine (hc _ _ _ hs k hg).congr fun x _ ↦ ?_
  exact stepBeta_congr (n := k) (fun i hi ↦ by simp only [g, min_eq_left hi])
    (fun i hi ↦ by simp only [ϑ, min_eq_left hi]) (k + 1) le_rfl

end CoreLean.WilsonLoop
