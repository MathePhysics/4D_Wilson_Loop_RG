module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AverageInverseSq
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormBlockFormInverse

/-!
# The average of the squared inverse on complexifications, `Q Δ⁻² Q^*`

The operator `Q Δ⁻¹ Δ⁻¹ Q^*` (`LinearMap.averageInverseSq`; the operator `Q' G'² Q'^*` of Core
`def:operators`(iii)) for an operator `Δ` and a map `Q` of the complexifications of real inner
product spaces, with the adjoint for the extended inner products (`RealForm.adjoint`).  It is the
covariance of the average for `Δ²` (`RealForm.averageInverseSq_eq_averageCovariance`), from which
its properties follow.

## Main definitions

* `RealForm.averageInverseSq`.

## Main statements

* `RealForm.toWithInner_conj_averageInverseSq`: transported to the inner product spaces it is the
  abstract operator.
* `RealForm.extend_averageInverseSq`: the extension of the operator of real maps is the operator of
  the extensions.
* `ContinuousOn.realFormAverageInverseSq`: it depends continuously on `Δ` and `Q` where `Δ` is
  invertible.

## References

* Core (`BALABAN_CORE.tex`) `def:operators`(iii); Supplement (`BALABAN_SUPPLEMENT.tex`)
  `S-sec:symbols` ("Symbols").
-/

@[expose] public section

noncomputable section

namespace RealForm

variable {E E' V V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

section Defs

variable (e : RealForm E V) (e' : RealForm E' V')

/-- **The average of the squared inverse on a complexification** `Q Δ⁻¹ Δ⁻¹ Q^*`: the operator
`Q' G'² Q'^*` of Core `def:operators`(iii), for `Δ = Δ'_𝖺`, `G' = Δ⁻¹` and `Q = Q'`, with the
adjoint for the extended inner products.  It is the operator `LinearMap.averageInverseSq` there
(`RealForm.toWithInner_conj_averageInverseSq`). -/
def averageInverseSq (Δ : Module.End ℂ V) (Q : V →ₗ[ℂ] V') : Module.End ℂ V' :=
  Q ∘ₗ Ring.inverse Δ ∘ₗ Ring.inverse Δ ∘ₗ e.adjoint e' Q

/-- **`Q Δ⁻² Q^*` is the covariance of the average for `Δ²`** (`RealForm.averageCovariance`). -/
theorem averageInverseSq_eq_averageCovariance (Δ : Module.End ℂ V) (Q : V →ₗ[ℂ] V') :
    e.averageInverseSq e' Δ Q = e.averageCovariance e' (Δ ∘ₗ Δ) Q := by
  rw [averageInverseSq, averageCovariance, ← Module.End.mul_eq_comp Δ Δ,
    Ring.mul_inverse_rev' (Commute.refl Δ)]
  rfl

/-- **`Q Δ⁻² Q^*` transported to the inner product spaces is the abstract operator** of the
transported maps (`RealForm.toWithInner_conj_averageCovariance`). -/
theorem toWithInner_conj_averageInverseSq (Δ : Module.End ℂ V) (Q : V →ₗ[ℂ] V') :
    e'.toWithInner.conj (e.averageInverseSq e' Δ Q) =
      (e.toWithInner.conj Δ).averageInverseSq (e.toWithInner.arrowCongr e'.toWithInner Q) := by
  rw [averageInverseSq_eq_averageCovariance, toWithInner_conj_averageCovariance,
    LinearMap.averageInverseSq_eq_averageCovariance, LinearEquiv.conj_comp]

/-- **The extension of `Q Δ⁻² Q^*` is that of the extensions** (Supplement `S-sec:symbols`,
"Symbols"; `RealForm.extend_averageCovariance`). -/
theorem extend_averageInverseSq (Δ : Module.End ℝ E) (Q : E →ₗ[ℝ] E') :
    e'.extend (LinearMap.averageInverseSq Δ Q) =
      e.averageInverseSq e' (e.extend Δ) (e.extendHom e' Q) := by
  rw [LinearMap.averageInverseSq_eq_averageCovariance, extend_averageCovariance e, extend_comp,
    averageInverseSq_eq_averageCovariance]

end Defs

open scoped LinearMap.ModuleTopology in
/-- **`Q Δ⁻² Q^*` depends continuously on `Δ` and `Q`** on a set where `Δ` is invertible, in the
module topologies of the spaces of linear maps (`ContinuousOn.realFormAverageCovariance`). -/
theorem _root_.ContinuousOn.realFormAverageInverseSq {e : RealForm E V} {e' : RealForm E' V'}
    {T : Type*} [TopologicalSpace T] {Δ : T → Module.End ℂ V} {Q : T → V →ₗ[ℂ] V'} {s : Set T}
    (hΔc : ContinuousOn Δ s) (hQ : ContinuousOn Q s) (hΔ : ∀ t ∈ s, IsUnit (Δ t)) :
    ContinuousOn (fun t ↦ e.averageInverseSq e' (Δ t) (Q t)) s := by
  have := e.finiteDimensional_complex
  simp only [averageInverseSq_eq_averageCovariance]
  exact (hΔc.linearMap_comp hΔc).realFormAverageCovariance hQ fun t ht ↦ (hΔ t ht).mul (hΔ t ht)

end RealForm
