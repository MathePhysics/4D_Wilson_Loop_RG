module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Complex.RealFormSesq
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The adjoint of the complexifications is continuous

For complexifications `V`, `V'` of finite-dimensional real inner product spaces, the adjoint
`T ↦ T^*` for the extended inner products (`RealForm.adjoint`) is conjugate linear
(`RealForm.adjointₛₗ`), hence continuous for any topologies of `V →ₗ[ℂ] V'` and `V' →ₗ[ℂ] V`
which are their module topologies (`IsModuleTopology.continuous_of_linearMapₛₗ`).  For the
symbols of the operators of a lattice, functions of the momentum with values in the operators
between the fields of the cells, the adjoint of a continuous symbol is continuous, and so is the
Gram family `x ↦ t(x)^* t(x)` of a continuous family `t` (`Continuous.linearMap_comp`).

## Main statements

* `RealForm.continuous_adjoint`: the adjoint is continuous.
* `Continuous.realFormAdjoint_comp_self`: the Gram family of a continuous family is continuous.

## TODO

* `ZeroCouplingSetting.exists_hasFibreSymbol_chainLandauGramOne` (`LandauSymbolsKernel`, the local
  `hadj`) and `ZeroCouplingSetting.continuous_hessianSymbol` (`TowerCurvatureSymbol`) prove
  instances of `Continuous.realFormAdjoint_comp_self` by hand; rewire them to it.

## Implementation notes

Goes with `RealForm` (`Complex/RealForm.lean`), and with it a Mathlib candidate, next to the
complex modules seen as real ones of `Mathlib/LinearAlgebra/Complex/Module.lean`.
-/

@[expose] public section

namespace RealForm

variable {E E' V V' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  (e : RealForm E V) (e' : RealForm E' V')
  [TopologicalSpace (V →ₗ[ℂ] V')] [IsModuleTopology ℂ (V →ₗ[ℂ] V')]
  [TopologicalSpace (V' →ₗ[ℂ] V)] [IsModuleTopology ℂ (V' →ₗ[ℂ] V)]

/-- **The adjoint is continuous** for the module topologies of the spaces of linear maps: it is
conjugate linear (`adjointₛₗ`), and the conjugation of `ℂ` is continuous. -/
@[fun_prop]
theorem continuous_adjoint : Continuous (e.adjoint e') := by
  have := IsModuleTopology.toContinuousAdd ℂ (V' →ₗ[ℂ] V)
  have := IsModuleTopology.toContinuousSMul ℂ (V' →ₗ[ℂ] V)
  exact IsModuleTopology.continuous_of_linearMapₛₗ Complex.continuous_conj (e.adjointₛₗ e')

/-- **The Gram family `x ↦ t(x)^* t(x)` of a continuous family is continuous**, for the module
topologies (`RealForm.continuous_adjoint`, `Continuous.linearMap_comp`); for instance the Gram
symbol `p ↦ t(p)^* t(p)` of a continuous symbol `t`. -/
@[fun_prop]
theorem _root_.Continuous.realFormAdjoint_comp_self [FiniteDimensional ℂ V]
    [FiniteDimensional ℂ V'] [TopologicalSpace (V →ₗ[ℂ] V)] [IsModuleTopology ℂ (V →ₗ[ℂ] V)]
    {X : Type*} [TopologicalSpace X] {t : X → V →ₗ[ℂ] V'} (ht : Continuous t) :
    Continuous fun x ↦ e.adjoint e' (t x) ∘ₗ t x :=
  ((e.continuous_adjoint e').comp ht).linearMap_comp ht

end RealForm
