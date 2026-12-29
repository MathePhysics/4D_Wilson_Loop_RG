module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.ComplexificationBlockFormInverse

/-!
# The constrained minimiser on a complexification

The minimiser `T⁻¹ Q^* (Q T⁻¹ Q^*)⁻¹` of a form under a linear constraint
(`LinearMap.constrainedMinimiser`), for complex operators between complexifications of real inner
product spaces and the extended inner products.  It is the complex extension of the minimiser of
real operators, and it commutes with a unitary representation if the two operators do.

## Main definitions

* `RealForm.constrainedMinimiser`: the operator `Δ⁻¹ Q^* (Q Δ⁻¹ Q^*)⁻¹`.

## Main statements

* `RealForm.extendHom_constrainedMinimiser`: the extension of the minimiser.
* `Representation.IsIntertwiningMap.realFormConstrainedMinimiser`: it is intertwining.
* `Continuous.realFormConstrainedMinimiser`: it depends continuously on the operators.
-/

@[expose] public section

noncomputable section

namespace RealForm

variable {E E' V V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

/-- **The constrained minimiser on a complexification** `Δ⁻¹ Q^* (Q Δ⁻¹ Q^*)⁻¹`: the operator
`LinearMap.constrainedMinimiser` for the extended inner products
(`RealForm.extendHom_constrainedMinimiser`). -/
def constrainedMinimiser (e : RealForm E V) (e' : RealForm E' V') (Δ : Module.End ℂ V)
    (Q : V →ₗ[ℂ] V') : V' →ₗ[ℂ] V :=
  Ring.inverse Δ ∘ₗ e.adjoint e' Q ∘ₗ e.blockFormInverse e' Δ Q

/-- **The extension of the constrained minimiser is that of the extensions.** -/
theorem extendHom_constrainedMinimiser (e : RealForm E V) (e' : RealForm E' V')
    (Δ : Module.End ℝ E) (Q : E →ₗ[ℝ] E') :
    e'.extendHom e (LinearMap.constrainedMinimiser Δ Q) =
      e.constrainedMinimiser e' (e.extend Δ) (e.extendHom e' Q) := by
  rw [LinearMap.constrainedMinimiser, extendHom_comp (e' := e), extendHom_comp (e' := e'),
    extendHom_self, extendHom_self, extend_ringInverse, extend_blockFormInverse e,
    constrainedMinimiser, adjoint_extendHom]

open scoped LinearMap.ModuleTopology in
/-- **The constrained minimiser depends continuously on the operators** where the inverses
exist. -/
theorem _root_.Continuous.realFormConstrainedMinimiser {T : Type*} [TopologicalSpace T]
    {e : RealForm E V} {e' : RealForm E' V'} {Δ : T → Module.End ℂ V} {Q : T → V →ₗ[ℂ] V'}
    (hΔ : Continuous Δ) (hQ : Continuous Q) (hΔu : ∀ t, IsUnit (Δ t))
    (hM : ∀ t, IsUnit (e.averageCovariance e' (Δ t) (Q t))) :
    Continuous fun t ↦ e.constrainedMinimiser e' (Δ t) (Q t) := by
  have := e.finiteDimensional_complex
  have := e'.finiteDimensional_complex
  exact (continuousOn_univ.1 (hΔ.continuousOn.moduleEnd_ringInverse fun t _ ↦
    hΔu t)).linearMap_comp (((continuous_adjoint e e').comp hQ).linearMap_comp
      (hΔ.realFormBlockFormInverse hQ hM))

end RealForm

namespace Representation.IsIntertwiningMap

open RealForm

variable {G E E' V V' : Type*} [Group G] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] {e : RealForm E V}
  {e' : RealForm E' V'} {σ : Representation ℂ G V} {σ' : Representation ℂ G V'}
  {Δ : Module.End ℂ V} {Q : V →ₗ[ℂ] V'}

/-- **The constrained minimiser of intertwining maps is intertwining**, for representations unitary
for the extended inner products. -/
theorem realFormConstrainedMinimiser (hΔ : σ.IsIntertwiningMap σ Δ) (hQ : σ.IsIntertwiningMap σ' Q)
    (h : e.IsUnitary σ) (h' : e'.IsUnitary σ') :
    σ'.IsIntertwiningMap σ (e.constrainedMinimiser e' Δ Q) :=
  hΔ.ringInverse.comp ((hQ.realFormAdjoint h h').comp (hΔ.realFormBlockFormInverse hQ h h'))

end Representation.IsIntertwiningMap
