module

public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.FluctuationCoordinateGauge
public import CoreLean.WilsonLoop.Core.GaugeActionAE
public import CoreLean.WilsonLoop.Core.StepComponentForm
public import CoreLean.WilsonLoop.Core.StepTermComponentForm
/-!
# The step keeps the gauge invariance of a term — `lem:step-term` (statement)

A term of the run is invariant under the gauge transformations of its label, and so is its product
with the carried factor (`GaugeAction.IsRunInvariant`).  This file states that the step `T` keeps
this property.  The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) uses it in the proof of
`lem:step-term`, "The identity of the step", at every order, and proves it for the factors of a step
in the proof of `lem:stage-invariance`(ii), each time for the transformations which it needs there.
The group `𝒢(ℓ)` of a label (`Label.gaugeGroup`), which contains them, is not in the Core.

**The statement is a `sorry`, on purpose.**  It belongs to the section "The Step on a Term" of the
Core, which the upstream maintainers are formalising.  It is to be replaced by their statement, or
derived from it.  It has a file of its own, so that this changes nothing else.

## Main statements

* `Density.exists_isRunInvariant_stepComponentForm` (`sorry`): the step keeps the gauge invariance
  of a term.

## References

* Core, "The Step on a Term": `lem:step-term`, `thm:step-identity`, `prop:boundary-change`;
  `thm:step-density`, `lem:stage-invariance`(ii).
* [WL], `prop:step-identity`, `eq:carried-step`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

open DensityTerm.ComponentForm

namespace Density

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ}
  {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k} {W : ∀ i, (ϱ.term i).Field → ℂ}

/-- **The step `T` keeps the gauge invariance of a term** (Core, `lem:step-term` with its proof,
"The identity of the step", and the proof of `lem:stage-invariance`(ii), "For a step at scale
`i + 1`"; [WL] `prop:step-identity`, `eq:carried-step`): if a term of `ϱ` has an action of the group
of its label on its fields with which its state transforms, and for which its integrand, and the
integrand times a factor `W`, are invariant at almost every field, then every new term which the
step makes of it has such an action of the group of the new label, in the component form which the
step makes, with the factor `⟨W⟩` which the step carries.

`sorry`.  The section "The Step on a Term" of the Core, to which `lem:step-term` belongs, is being
formalised by the upstream maintainers.  This statement is to be replaced by theirs, or derived from
it.

The hypotheses are those of the Core which concern one term and one region `Ω_{n+1}`: the numbers
satisfy the hypotheses of `prop:boundary-change` (`hB`, `hN`), `ϑ_n ≤ (π/2) C₁₂ ε_n` (`hϑ`), and the
support of the new sequence contains `Λ_n ∩ Ω₁^∼` (`hΩ`); the label is separated (`hℓ`,
`lem:labels-separated`), and the state off the Haar block reads the fields of the components (`hl`,
`def:density`(iv)).  The first four are clauses of `CoreTerm.StepFactorHyp`, whose other clause,
that `Φ` is bounded, is not asked. -/
theorem exists_isRunInvariant_stepComponentForm (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index)
    {B : BoundaryChangeConstants}
    (hB : c.minimiser.IsBoundaryChangeConstants c.hr c.hG c.eMc σ.O B)
    (hN : c.historyTests.BoundaryChangeNumbers B σ.O n (σ.setting p.1).ε)
    (hϑ : c.historyTests.ϑ n ≤ ENNReal.ofReal (c.historyTests.stepRadius σ.O n))
    (hΩ : (σ.setting p.1).ContainsBoundaryHull p.2.region)
    (hℓ : (ϱ.term p.1).label.Separated) (hl : (σ.componentForm p.1).StateLocal)
    (hW : Measurable (W p.1)) {a : (σ.componentForm p.1).GaugeAction}
    (ha : a.IsRunInvariant (W p.1)) :
    ∃ b : (stepComponentForm σ p).GaugeAction, b.IsRunInvariant (stepFactor W σ p) := by
  -- The group of the new label lies in that of the old one, and the coordinates of the fluctuation
  -- and their Jacobian are covariant.
  have _ := @Label.gaugeGroup_step_le
  have _ := @fluctCoord_gauge
  have _ := @fluctJacobian_gauge
  sorry

end Density

end WilsonLoop

end CoreLean
