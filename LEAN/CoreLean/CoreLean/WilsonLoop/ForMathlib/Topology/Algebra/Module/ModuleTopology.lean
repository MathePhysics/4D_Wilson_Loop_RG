module

public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.RingTheory.Finiteness.Projective
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# The module topology on the linear maps

For modules `M`, `N`, `P` over a topological ring `R`, with the spaces of linear maps carrying
their module topologies, the composition `(g, f) ↦ g ∘ₗ f` is jointly continuous when the space
`N →ₗ[R] P` of the left factors is a finite module: it is the bilinear map `LinearMap.llcomp`,
continuous in the module topology (`IsModuleTopology.continuous_bilinear_of_finite_left`).  This
is the case of the operators between finite-dimensional spaces, such as the symbols of the
operators of a lattice on the functions on a cell.

The scoped instances of `LinearMap.ModuleTopology` put the module topology on every space of
linear maps `M →ₗ[R] N`; Mathlib gives these spaces no topology.  On finite-dimensional spaces
over `ℂ` it is the topology of every norm (the topology of the entries of the matrices), and it
asks for no norm: statements on families of operators between spaces with several norms or
additive structures (a submodule of matrices with a matrix norm) do not depend on them.
Statements are best phrased for any topology with `IsModuleTopology`, and the scope used in their
proofs, for the auxiliary spaces of maps.

## Main definitions

* `LinearMap.ModuleTopology.topologicalSpace` (scoped instance): the module topology on
  `M →ₗ[R] N`, with the scoped instances `IsModuleTopology R (M →ₗ[R] N)`,
  `ContinuousAdd (M →ₗ[R] N)` and, over a topological ring, `IsTopologicalAddGroup (M →ₗ[R] N)`.

## Main statements

* `LinearMap.continuous_uncurry_comp`: `(g, f) ↦ g ∘ₗ f` is continuous.
* `Continuous.linearMap_comp`, `ContinuousOn.linearMap_comp`: the composite of continuous families
  of linear maps is continuous.
* `IsModuleTopology.t2Space`: a finite projective module with its module topology is Hausdorff;
  `LinearMap.ModuleTopology.t2Space` (scoped instance): so are the linear maps between
  finite-dimensional spaces.
-/

@[expose] public section

namespace LinearMap

namespace ModuleTopology

section Semiring

variable {R M N : Type*} [CommSemiring R] [TopologicalSpace R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- **The module topology on the linear maps**, as a scoped instance: the finest topology for
which the addition and the scalar multiplication of `M →ₗ[R] N` are continuous. -/
scoped instance topologicalSpace : TopologicalSpace (M →ₗ[R] N) := moduleTopology R _

scoped instance isModuleTopology : IsModuleTopology R (M →ₗ[R] N) := ⟨rfl⟩

/-- **Addition of linear maps is continuous in the module topology** (scoped). -/
scoped instance continuousAdd : ContinuousAdd (M →ₗ[R] N) :=
  IsModuleTopology.toContinuousAdd R _

end Semiring

variable {R M N : Type*} [TopologicalSpace R] [CommRing R] [IsTopologicalRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

scoped instance isTopologicalAddGroup : IsTopologicalAddGroup (M →ₗ[R] N) :=
  IsModuleTopology.isTopologicalAddGroup R _

end ModuleTopology

variable {R M N P : Type*} [TopologicalSpace R] [CommRing R] [IsTopologicalRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]

section Comp

variable [TopologicalSpace (N →ₗ[R] P)] [IsModuleTopology R (N →ₗ[R] P)]
  [TopologicalSpace (M →ₗ[R] N)] [IsModuleTopology R (M →ₗ[R] N)]
  [TopologicalSpace (M →ₗ[R] P)] [IsModuleTopology R (M →ₗ[R] P)]

/-- **Composition of linear maps is jointly continuous in the module topology**, when the space of
the left factors is a finite module. -/
theorem continuous_uncurry_comp [Module.Finite R (N →ₗ[R] P)] :
    Continuous (Function.uncurry fun (g : N →ₗ[R] P) (f : M →ₗ[R] N) ↦ g ∘ₗ f) :=
  IsModuleTopology.continuous_bilinear_of_finite_left (LinearMap.llcomp R M N P)

end Comp

end LinearMap

section Comp

variable {R M N P : Type*} [TopologicalSpace R] [CommRing R] [IsTopologicalRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
  [TopologicalSpace (N →ₗ[R] P)] [IsModuleTopology R (N →ₗ[R] P)]
  [TopologicalSpace (M →ₗ[R] N)] [IsModuleTopology R (M →ₗ[R] N)]
  [TopologicalSpace (M →ₗ[R] P)] [IsModuleTopology R (M →ₗ[R] P)]

/-- **The composite of continuous families of linear maps is continuous**, in the module
topologies, when the space of the left factors is a finite module
(`LinearMap.continuous_uncurry_comp`). -/
@[fun_prop]
theorem Continuous.linearMap_comp [Module.Finite R (N →ₗ[R] P)] {X : Type*} [TopologicalSpace X]
    {g : X → N →ₗ[R] P} {f : X → M →ₗ[R] N} (hg : Continuous g) (hf : Continuous f) :
    Continuous fun x ↦ g x ∘ₗ f x :=
  LinearMap.continuous_uncurry_comp.comp (hg.prodMk hf)

/-- **The composite of families of linear maps continuous on a set is continuous on it**, in the
module topologies (`Continuous.linearMap_comp`). -/
@[fun_prop]
theorem ContinuousOn.linearMap_comp [Module.Finite R (N →ₗ[R] P)] {X : Type*} [TopologicalSpace X]
    {g : X → N →ₗ[R] P} {f : X → M →ₗ[R] N} {s : Set X} (hg : ContinuousOn g s)
    (hf : ContinuousOn f s) : ContinuousOn (fun x ↦ g x ∘ₗ f x) s :=
  LinearMap.continuous_uncurry_comp.comp_continuousOn (hg.prodMk hf)

end Comp

/-- **A finite projective module with its module topology is Hausdorff**, over a Hausdorff
topological ring: it is a direct summand of some `Fin n → R`, and the inclusion is a continuous
injection (`Module.Finite.exists_comp_eq_id_of_projective`,
`IsModuleTopology.continuous_of_linearMap`).  So are the finite free modules, and the spaces of
linear maps between finite-dimensional complex spaces with the scoped instances of
`LinearMap.ModuleTopology`. -/
theorem IsModuleTopology.t2Space (R M : Type*) [TopologicalSpace R] [Ring R]
    [IsTopologicalRing R] [T2Space R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    [Module.Projective R M] [TopologicalSpace M] [IsModuleTopology R M] : T2Space M := by
  obtain ⟨_, -, g, -, hg, -⟩ := Module.Finite.exists_comp_eq_id_of_projective R M
  exact .of_injective_continuous hg (IsModuleTopology.continuous_of_linearMap g)

namespace LinearMap.ModuleTopology

/-- **The linear maps between finite-dimensional spaces are Hausdorff in the module topology**
(scoped), over a Hausdorff topological field: they form a finite-dimensional space
(`IsModuleTopology.t2Space`).  In particular the spaces of linear maps between finite-dimensional
complex spaces, where the symbols of the operators live.  (Stated over a field rather than for
finite free modules over a ring: the instance search for the freeness of the two modules of the
symbols exceeds its size limit.) -/
scoped instance t2Space {R M N : Type*} [Field R] [TopologicalSpace R] [IsTopologicalRing R]
    [T2Space R] [AddCommGroup M] [Module R M] [Module.Finite R M] [AddCommGroup N] [Module R N]
    [Module.Finite R N] : T2Space (M →ₗ[R] N) :=
  IsModuleTopology.t2Space R _

end LinearMap.ModuleTopology
