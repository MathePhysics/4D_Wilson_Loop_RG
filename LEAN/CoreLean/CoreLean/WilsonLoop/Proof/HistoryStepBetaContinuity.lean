module

public import CoreLean.WilsonLoop.Core.FluctMomentContinuity
public import CoreLean.WilsonLoop.Core.StepBeta
public import CoreLean.WilsonLoop.Proof.CouplingFlow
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

Induct on the step. Freeze couplings and thresholds after `k` to apply the small step
estimates. On each torus take the field Hessian of the functional analytic in the field
and the finite list of couplings and earlier coefficients. Compose its moment with the
continuous map from histories to this list. The uniform error in `lem:infinite-volume`(iii)
then gives continuity of the limit in `eq:beta-definition`, with `eq:beta-split` as its
decomposition. -/
theorem ZeroCouplingSetting.eventually_continuousOn_historyStepBeta
    {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    {L : ℕ} [NeZero L] (hsimple : G.IsSimple) :
    ∀ᶠ P in ZeroCouplingSetting.regime G L, ∀ C : PreCouplingConstants L, 1 / 2 < C.p₀ →
      ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ (hγ : C.IsSmallCoupling γ)
        (tube : Tube (C.toParameterConstants γ hγ).toTubeClass) (K k : ℕ), k < K →
          ContinuousOn (P.historyStepBeta
            (fun j ↦ C.A₁ / C.A₀ * couplingThreshold C.A₀ C.p₀ (tube.ref (K - j))) k)
            (tube.histories K k) := by
  have _ := @ZeroCouplingSetting.eventually_continuousOn_fluctMoment.{0}
  sorry

end CoreLean.WilsonLoop
