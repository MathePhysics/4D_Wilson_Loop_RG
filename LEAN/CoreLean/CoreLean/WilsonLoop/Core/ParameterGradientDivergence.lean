module

import CoreLean.WilsonLoop.Core.CurrentRemainderOn
public import CoreLean.WilsonLoop.Core.ParameterFamilyGradient

/-!
# Divergence form of the first potential-gradient formula

## Main statements

* `ParameterFamilies.source_gradientSource_eq` evaluates the source `(K, 0, p)` of Supplement
  `eq:gradient-representation` as the right side of the first line of Core
  `eq:potential-gradients` for a triple.
* `ParameterFamilies.isGradientSourceAt_iff` reduces the representation at a bond to that
  formula for the trace gradient there.

## Implementation notes

The cancellation of the two occurrences of `D^*_𝐔 F(W)` works for any two-form in place of
`F(W)`. The split `X = A + Hν` accounts for both Hessian terms.
The transpose terms are unchanged. In the derivative of `𝖣₃` on the ambient space,
both arguments of the quadratic term are projected to `𝔤ᶜ`, as in `gradientValue`.

## References

* Supplement `prop:two-run-gradients`, `eq:gradient-representation`.
* Core `def:operator-triple`, `eq:potential-gradients`, `lem:cubic-gradient`, `lem:hessian`(ii).
-/

public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices SequenceAverages WalkLocal WalkFamilies PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}

/-- The terms of Supplement `eq:gradient-representation` before the two transposes.
Here `B` stands for `Hν` and `F` for `F(W)`. -/
private theorem divergence_add_gradAction_eq {l : ℕ} [NeZero l] {a : ℂ} (ha : a ≠ 0)
    (U : Config N l) (X B : Form1 N l) (F : Form2 N l) :
    Ds2 a U (F - curv a hG U - D1 a U X) +
        (gradAction a hG U (X - B) - Ds2 a U F - hessOp' a hG U X) =
      CoreLean.N0 a hG U (X - B) - hessOp a hG U B := by
  have hΔ : hessOp a hG U (X - B) = hessOp a hG U X - hessOp a hG U B :=
    map_sub (hessLin a hG ha U) X B
  rw [Ds2_sub, Ds2_sub, CoreLean.N0, hΔ, hessOp, current]
  abel

variable {S : SeqDom} {m n : ℕ} {κ : ℝ} (E : ParameterFamilies S hG m n κ)
  (Yc : Set (Tor (ellT S.L S.mT))) (σ : Finset (Tor (ellT S.L S.mT)))
  (s : Tor (ellT S.L S.mT) → ℂ) (Φ : Quad S N) (X : Form1 N (SequenceAverages.N0 S))

local notation "𝖣" => E.linearise Yc σ s Φ
local notation "𝖣₃" => (fun W ↦ 𝖣 W -
  retainedTripleSetQuadratic (S := S) (ZSigma E.hD m n Yc σ) Φ.U
    (Subtype.val (retainedLieProjection hG W)) (Subtype.val (retainedLieProjection hG W)))
local notation "A" => E.unshift Yc σ s Φ X
local notation "Hν" => (Subtype.val (RetainedTripleSetOperators.H (E.operators Yc σ s Φ) (𝖣 X)))

/-- The current of `(K, 0, p)` in Supplement `eq:gradient-representation` is the expression
on the right of the first line of Core `eq:potential-gradients`. This identity holds for
every ambient one-form, without support or analyticity assumptions. -/
theorem source_gradientSource_eq :
    retainedTripleSource (S := S) Φ.U (E.gradientSource Yc σ s Φ X) =
      CoreLean.N0 (aC S) hG Φ.U A - hessOp (aC S) hG Φ.U Hν -
        E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣 X)
          (CoreLean.N0 (aC S) hG Φ.U A + hessOp (aC S) hG Φ.U A) -
        E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣₃ X) Φ.J := by
  have h₀ : D0 (aC S) Φ.U 0 = 0 := map_zero (SequenceOperators.D0L (aC S) Φ.U)
  simp only [retainedTripleSource, gradientSource, landauDivergenceCurrent, h₀, add_zero,
    gradientCurl, gradientValue, unshift]
  rw [← add_sub_assoc, ← add_sub_assoc, divergence_add_gradAction_eq (aC_ne S)]

/-- At any bond, Supplement `eq:gradient-representation` is equivalent to the first
formula of Core `eq:potential-gradients` for the trace gradient of the triple there. -/
theorem isGradientSourceAt_iff (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    E.IsGradientSourceAt Yc σ s Φ X μ x ↔
      E.gradientForm Yc σ s Φ X μ x =
        (CoreLean.N0 (aC S) hG Φ.U A - hessOp (aC S) hG Φ.U Hν -
          E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣 X)
            (CoreLean.N0 (aC S) hG Φ.U A + hessOp (aC S) hG Φ.U A) -
          E.liftTranspose Yc σ s Φ (fderiv ℂ 𝖣₃ X) Φ.J) μ x := by
  rw [IsGradientSourceAt, source_gradientSource_eq]

end CoreLean.WilsonLoop.ParameterFamilies
