module

public import CoreLean.WilsonLoop.Core.ParameterFamilyGradient
import CoreLean.RetainedTripleSetGradientExtension

/-!
# The gradient in the canonical fixed-point map

The proof of Supplement `prop:two-run-parameter-fields` uses the gradient of
`eq:gradient-representation` in the fixed-point map of each run. The canonical map first
compresses the argument of the linearising map to the forms supported in `Z(σ)`.

## Main statements

* `ParameterFamilies.gradient_eq_of_linearise` identifies the resulting supported gradient
  with the compression of the ambient gradient.
* `ParameterFamilies.tripleFixedMapCan_eq_force_sub` expresses the canonical map in terms of
  the responses to the quadratic term and the ambient gradient, as in `eq:triple-map`.

## Implementation notes

The two corrections agree on the whole supported space. At a point of ambient analyticity,
their derivatives therefore agree in every supported direction. This suffices for equality
of the compressed gradients by `retainedTripleSet_gradient_extension`.

## References

* Core `def:operator-triple`, `eq:triple-map`, `prop:linearising-pair`.
* Supplement `prop:two-run-gradients`, `eq:gradient-representation`,
  `prop:two-run-parameter-fields`, `eq:parameter-residual`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ParameterFamilies

open Lattices WalkLocal WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {m n : ℕ} {κ : ℝ}
  (E : ParameterFamilies S hG m n κ) (Yc : Set (Tor (ellT S.L S.mT)))
  (σ : Finset (Tor (ellT S.L S.mT))) (s : Tor (ellT S.L S.mT) → ℂ) (Φ : Quad S N)
  (A f y : retainedTripleFineSpace hG (ZSigma E.hD m n Yc σ))

/-- The gradient formed with the canonical correction on `Z(σ)` is the compression of the
ambient gradient of Supplement `eq:gradient-representation`. Analyticity of the ambient
linearising map at the supported form is assumed here (expected from the construction in
Core `prop:linearising-pair` on a smaller ball). -/
theorem gradient_eq_of_linearise (hlin : AnalyticAt ℂ (E.linearise Yc σ s Φ) A.val) :
    retainedTripleSetGradient hG (ZSigma E.hD m n Yc σ) Φ.U Φ.J (E.operators Yc σ s Φ)
      (fun W ↦ tripleDcan hG _ Φ.U (E.operators Yc σ s Φ) E.a₃ (retainedTripleCompress hG _ W))
      A = E.gradient Yc σ s Φ A.val := by
  simp_rw [← E.linearise_eq_tripleDcan]
  refine retainedTripleSet_gradient_extension hG _ Φ.U Φ.J _ _ (E.linearise Yc σ s Φ) A
    (retainedTripleSet_projected_correction hG _ A hlin).1 hlin ?_
  exact Filter.Eventually.of_forall fun X ↦ by rw [retainedTripleCompress_self]

/-- Core `eq:triple-map` in the form used to compute Supplement `eq:parameter-residual`,
with data `A`, source term `f` and argument `y`. Ambient analyticity at `y + A` is assumed
here (expected from the construction in Core `prop:linearising-pair` on a smaller ball). -/
theorem tripleFixedMapCan_eq_force_sub
    (hlin : AnalyticAt ℂ (E.linearise Yc σ s Φ) (y + A).val) :
    tripleFixedMapCan hG (ZSigma E.hD m n Yc σ) Φ.U (Φ.K, Φ.ψ, Φ.p) (E.operators Yc σ s Φ)
      E.a₃ A f y =
      -f + E.force Yc σ s Φ
        (retainedTripleSetQuadraticOperator hG _ Φ.U Φ.J (E.operators Yc σ s Φ) A.val) -
      E.force Yc σ s Φ (E.gradientForm Yc σ s Φ (y + A).val) := by
  have hJ : retainedTripleSource (S := S) Φ.U (Φ.K, Φ.ψ, Φ.p) = Φ.J := rfl
  rw [tripleFixedMapCan, hJ, E.gradient_eq_of_linearise Yc σ s Φ (y + A) hlin]
  rfl

end CoreLean.WilsonLoop.ParameterFamilies

end
