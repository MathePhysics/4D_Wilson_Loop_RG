module

public import CoreLean.CubicGradient
public import CoreLean.RetainedUnitForm
public import CoreLean.WilsonLoop.Core.StepOperators
public import CoreLean.WilsonLoop.Lattice.TrivialGradient

/-!
# At `U = 1` the gauge parameter drops out of the gauge invariant Hessian

At the trivial configuration the Hessian is `∂ᵀ ∂` and `∂ D = 0`, so the form
`⟨(1 - D φ) A', 𝐇 (1 - D φ) A⟩` is `⟨A', 𝐇 A⟩` for every gauge parameter `φ`.  At the current `0`
the rest of the step operator `G₁⁻¹` does not contain `φ`.  So every gauge parameter gives the
same `G₁(1, 0)`, in particular the regular one `φ̃`.

## Main statements

* `CoreLean.PairConcrete.Data.gaugeInvariantHessianWith_eq_of_U_eq_one`: `h_φ` does not depend on
  `φ`.
* `CoreLean.PairConcrete.Data.stepG1With_zero_eq_stepG1_of_U_eq_one`: `G₁(1, 0)` built with any
  gauge parameter is that of the step.

## Implementation notes

`CoreLean.WilsonLoop.gaugeInvariantHessian_one` is the case `φ = φ(1)` on a whole torus, where
`𝐇(1) = h(1)` as operators of the `𝔤`-valued `ℓ²` forms; here the operators act on the complex forms
of the data of a sequence of averages, and `φ` is any map.

## References

* Supplement `S-eq:gauge-invariant-hessian`, `S-eq:g-one-inverse`, `S-prop:current-terms`(b).
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SequenceIndex MultiscaleAverages ConcretePairing SequenceAverages SequenceOperators

namespace PairConcrete.Data

variable {N : ℕ} {S : SeqDom} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (d : Data S N)

/-- At `U = 1` the form of `h_φ` is that of `∂ᵀ ∂`. -/
private theorem gaugeInvariantHessianFormWith_one (hU : d.U = 1)
    (φ : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S))
    (A' A : Form1 N (SequenceAverages.N0 S)) :
    d.gaugeInvariantHessianFormWith hG φ A' A = pair2 (aC S) (D1 (aC S) 1 A') (D1 (aC S) 1 A) := by
  have hD (B l) : D1 (aC S) (1 : Config N (SequenceAverages.N0 S)) (B - D0L (aC S) 1 l) =
      D1 (aC S) 1 B := by
    have h₀ : D1 (aC S) 1 (D0L (aC S) 1 l) = 0 := D1_one_D0_one _ _ l
    rw [sub_eq_add_neg, ← neg_one_smul ℂ, D1_add_smul, h₀, smul_zero, add_zero]
  rw [gaugeInvariantHessianFormWith_apply, hU]
  exact (RetainedUnit.pair_hessLin_oneC hG (aC_ne S) _ _).trans (by
    rw [show (RelativeAverage.oneC : Config N (SequenceAverages.N0 S)) = 1 from rfl, hD, hD])

/-- **At `U = 1` the gauge invariant part of the Hessian does not depend on the gauge parameter**
(Supplement `S-eq:gauge-invariant-hessian`): it is `𝐇(1) = ∂ᵀ ∂`, and `∂ D = 0`. -/
theorem gaugeInvariantHessianWith_eq_of_U_eq_one (hU : d.U = 1)
    (φ φ' : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)) :
    d.gaugeInvariantHessianWith hG φ = d.gaugeInvariantHessianWith hG φ' := by
  have h : d.gaugeInvariantHessianFormWith hG φ = d.gaugeInvariantHessianFormWith hG φ' :=
    LinearMap.ext fun A' ↦ LinearMap.ext fun A ↦ by
      rw [gaugeInvariantHessianFormWith_one hG d hU, gaugeInvariantHessianFormWith_one hG d hU]
  rw [gaugeInvariantHessianWith, h, gaugeInvariantHessianWith]

/-- **`G₁(1, 0)` built with any gauge parameter is that of the step** (Supplement
`S-eq:g-one-inverse`, `S-prop:current-terms`(b)): the defect of the step is linear in the
current. -/
theorem stepG1With_zero_eq_stepG1_of_U_eq_one (hU : d.U = 1)
    (φ : Form1 N (SequenceAverages.N0 S) →ₗ[ℂ] Form0 N (SequenceAverages.N0 S)) :
    d.stepG1With hG φ 0 = d.stepG1 hG 0 := by
  rw [← stepG1With_gaugeParameter, stepG1With, stepG1With, stepG1InvWith, stepG1InvWith, map_zero,
    map_zero, gaugeInvariantHessianWith_eq_of_U_eq_one hG d hU φ (d.gaugeParameter hG)]

end PairConcrete.Data

end CoreLean
