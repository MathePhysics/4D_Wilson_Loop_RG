module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.IsContinuous
public import CoreLean.WilsonLoop.Lattice

@[expose] public section

/-!
# Continuous unitary matrix representations of the gauge group

A *continuous unitary representation* of dimension `n` of the gauge group `G` is a continuous
homomorphism `π : G → U(n)` (`CoreLean.WilsonLoop.UnitaryRep G n`).  The irreducible unitary
representations of [WL] `def:loop-ensemble`(iii) (`CoreLean.WilsonLoop.Irrep`) are among them
(`Irrep.toUnitaryRep`), and so are the representations built from them which need not be
irreducible: the determinant `g ↦ det π(g)`, tensor products, sums.

The differential calculus of representations — the differential `dπ(iA)`, the constant `c_π`,
the complexified differential `π_*` and exponential, `dπ` as a homomorphism of Lie algebras, the
trace form and the Casimir operator — never uses irreducibility, and is stated for `UnitaryRep`
(`GaugeGroup/Representation.lean`, `GaugeGroup/ComplexRepresentation.lean`,
`GaugeGroup/LieDifferential.lean`, `GaugeGroup/CasimirOperator.lean`).  This file gives the
structure, the forgetful map from `Irrep`, and the reading of `π` as a representation in
Mathlib's sense (`UnitaryRep.toRepresentation`).

## Main definitions

* `CoreLean.WilsonLoop.UnitaryRep G n`: the continuous homomorphisms `G → U(n)`, Mathlib's
  `G →ₜ* unitaryGroup (Fin n) ℂ`.
* `CoreLean.WilsonLoop.Irrep.toUnitaryRep`: an irreducible unitary representation `π` as a
  continuous unitary representation of dimension `dim π`.
* `CoreLean.WilsonLoop.UnitaryRep.toRepresentation`: `π` as a `Representation ℂ G (Fin n → ℂ)`,
  `g ↦ (v ↦ π(g) v)`; `Irrep.toRepresentation` is its specialisation.

## Main statements

* `CoreLean.WilsonLoop.UnitaryRep.continuous_toMatrix`, `Irrep.continuous_toMatrix`:
  `g ↦ π(g)` is continuous as a map to the matrices.
* `CoreLean.WilsonLoop.UnitaryRep.isContinuous_toRepresentation`: `π.toRepresentation` is a
  continuous representation (`Representation.IsContinuous`).
* `CoreLean.WilsonLoop.Irrep.toUnitaryRep_eq_one_iff`: `π.toUnitaryRep` is trivial exactly when
  `π` is; `Irrep.instNeZeroDim`: an irreducible representation has positive dimension, as an
  instance.

## Implementation notes

* `UnitaryRep G n` is an `abbrev` for `ContinuousMonoidHom`, as Mathlib's `Representation` is an
  `abbrev` for a monoid homomorphism: the API of `ContinuousMonoidHom` (coercion to functions,
  `map_mul`, `ext`, continuity) applies to it, and dot notation finds the declarations of the
  namespace `UnitaryRep`.
* The dimension is a parameter, not a field: the representations of a given dimension form a
  type, as Mathlib's `Representation k G V` for a given `V`.  An `Irrep` bundles its dimension,
  and `π.toUnitaryRep : UnitaryRep G π.dim`.
* The matrices are indexed by `Fin n`, not by a finite type `ι`: the differential calculus of
  `π` (`GaugeGroup/Representation.lean` to `GaugeGroup/CasimirOperator.lean`) reads them with
  upstream's toolkit for `M_N(ℂ)` at `N = n` — the normalised trace `ntr`, the Hilbert–Schmidt
  norm `hs2`, the conjugation `Ad` and the exponential `expU` — which is stated for `Fin N` only.
* Upstream's library `PeterWeyl` has `FDUnitaryRep`
  (`LEAN/Libraries/PeterWeyl/PeterWeyl/Basic.lean`), a unitary representation on an abstract
  finite-dimensional inner product space; it is not a dependency of `CoreLean`.  The bridge to
  the Euclidean space and the inner product is `Irrep.toEuclideanRepresentation`
  (`GaugeGroup/IrrepUnitary.lean`).

## References

* [WL] `def:loop-ensemble`(iii), `eq:representation-constant`, `lem:near-one`.
-/

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **A continuous unitary representation of dimension `n`** of the gauge group `G`: a continuous
homomorphism `π : G → U(n)`, not necessarily irreducible.  The irreducible unitary representations
of [WL] `def:loop-ensemble`(iii) are among them (`Irrep.toUnitaryRep`). -/
abbrev UnitaryRep (G : GaugeGroup N) (n : ℕ) : Type :=
  G.carrier →ₜ* Matrix.unitaryGroup (Fin n) ℂ

/-- **An irreducible unitary representation is a continuous unitary representation**, of
dimension `dim π`. -/
def Irrep.toUnitaryRep {G : GaugeGroup N} (π : Irrep G) : UnitaryRep G π.dim :=
  ⟨π.toHom, π.continuous_toHom⟩

@[simp]
theorem Irrep.toUnitaryRep_apply {G : GaugeGroup N} (π : Irrep G) (g : G.carrier) :
    π.toUnitaryRep g = π.toHom g :=
  rfl

@[simp]
theorem Irrep.toMonoidHom_toUnitaryRep {G : GaugeGroup N} (π : Irrep G) :
    π.toUnitaryRep.toMonoidHom = π.toHom :=
  rfl

/-- `π` is the trivial representation exactly when `π.toUnitaryRep` is. -/
@[simp]
theorem Irrep.toUnitaryRep_eq_one_iff {G : GaugeGroup N} (π : Irrep G) :
    π.toUnitaryRep = 1 ↔ π.toHom = 1 :=
  ContinuousMonoidHom.toMonoidHom_injective.eq_iff.symm

/-- An irreducible unitary representation has positive dimension (`Irrep.dim_pos`), so that the
statements about `π.toUnitaryRep` in positive dimension apply to it without a hypothesis. -/
instance Irrep.instNeZeroDim {G : GaugeGroup N} (π : Irrep G) : NeZero π.dim :=
  ⟨π.dim_pos.ne'⟩

namespace UnitaryRep

variable {G : GaugeGroup N} {n : ℕ} (π : UnitaryRep G n)

/-- **A representation is continuous as a map to the matrices**: `g ↦ π(g)`, read in
`Matrix (Fin n) (Fin n) ℂ` rather than in the unitary group. -/
@[continuity, fun_prop]
theorem continuous_toMatrix :
    Continuous fun g : G.carrier ↦ (π g : Matrix (Fin n) (Fin n) ℂ) :=
  continuous_subtype_val.comp π.continuous

/-! ### The representation in Mathlib's sense -/

/-- A continuous unitary representation `π` as a representation in Mathlib's sense: `G` acts on
`Fin n → ℂ` by `v ↦ π(g) v`. -/
noncomputable def toRepresentation : Representation ℂ G.carrier (Fin n → ℂ) :=
  (Units.coeHom _).comp (Matrix.UnitaryGroup.embeddingGL.comp π.toMonoidHom)

/-- `π.toRepresentation g` is the linear map `v ↦ π(g) v` of the matrix `π(g)`. -/
theorem toRepresentation_apply (g : G.carrier) :
    π.toRepresentation g = Matrix.toLin' (π g : Matrix (Fin n) (Fin n) ℂ) :=
  rfl

/-- `G` acts on `Fin n → ℂ` by multiplication by the matrices `π(g)`. -/
@[simp]
theorem toRepresentation_apply_apply (g : G.carrier) (v : Fin n → ℂ) :
    π.toRepresentation g v = (π g : Matrix (Fin n) (Fin n) ℂ).mulVec v :=
  rfl

/-- The matrix of `π.toRepresentation g` is `π(g)`. -/
@[simp]
theorem toMatrix'_toRepresentation (g : G.carrier) :
    LinearMap.toMatrix' (π.toRepresentation g) = (π g : Matrix (Fin n) (Fin n) ℂ) :=
  LinearMap.toMatrix'_toLin' _

/-- The orbit maps `g ↦ π(g) v` are continuous. -/
@[fun_prop]
theorem continuous_toRepresentation_apply (v : Fin n → ℂ) :
    Continuous fun g ↦ π.toRepresentation g v := by
  simp only [toRepresentation_apply_apply]
  exact π.continuous_toMatrix.matrix_mulVec continuous_const

/-- `π.toRepresentation` is a continuous representation. -/
theorem isContinuous_toRepresentation : π.toRepresentation.IsContinuous :=
  ⟨π.continuous_toRepresentation_apply⟩

end UnitaryRep

namespace Irrep

variable {G : GaugeGroup N} (π : Irrep G)

/-- **A representation is continuous as a map to the matrices**: `g ↦ π(g)`, the field
`Irrep.continuous_toHom` read in `Matrix (Fin π.dim) (Fin π.dim) ℂ` rather than in the unitary
group. -/
@[continuity, fun_prop]
theorem continuous_toMatrix :
    Continuous fun g : G.carrier ↦ (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) :=
  π.toUnitaryRep.continuous_toMatrix

end Irrep

end WilsonLoop

end CoreLean
