module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.IsContinuous
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Unitary
public import CoreLean.WilsonLoop.GaugeGroup.IrrepRepresentation

@[expose] public section

/-!
# An irreducible unitary representation on the Euclidean space

An irreducible unitary representation `π` of the gauge group `G` ([WL] `def:loop-ensemble`(iii),
`CoreLean.WilsonLoop.Irrep`) acts on `Fin (dim π) → ℂ` by the unitary matrices `π(g)`
(`Irrep.toRepresentation`).  Unitarity is a statement about an inner product, which lives on the
Euclidean space `ℂ^{dim π} = EuclideanSpace ℂ (Fin (dim π))`.  This file transports `π` there
(`Irrep.toEuclideanRepresentation`), along the identification `WithLp.linearEquiv` of the two
models of `ℂ^{dim π}`, and proves that it is unitary in the sense of the inner product
(`Representation.IsUnitary`): `⟪π(g) v, π(g) w⟫ = ⟪v, w⟫`, so that `π(g)^* = π(g⁻¹)`.  The matrix
coefficients `π(g)_{ij}` are the inner products `⟪e_i, π(g) e_j⟫` with the standard orthonormal
basis.  This is the form of `π` in which Schur orthogonality and the Peter–Weyl theorem are
stated.

## Main definitions

* `CoreLean.WilsonLoop.Irrep.toEuclideanRepresentation`: `π` as a representation of `G` on
  `EuclideanSpace ℂ (Fin (dim π))`, `g ↦ (v ↦ π(g) v)`.
* `CoreLean.WilsonLoop.Irrep.equivToEuclideanRepresentation`: its equivalence with
  `π.toRepresentation`.

## Main statements

* `CoreLean.WilsonLoop.Irrep.toEuclideanRepresentation_apply`: `π(g)` acts by
  `Matrix.toEuclideanLin`.
* `CoreLean.WilsonLoop.Irrep.isUnitary_toEuclideanRepresentation`: the representation is unitary.
* `CoreLean.WilsonLoop.Irrep.adjoint_toEuclideanRepresentation`: `π(g)^* = π(g⁻¹)`.
* `CoreLean.WilsonLoop.Irrep.isContinuous_toRepresentation`,
  `CoreLean.WilsonLoop.Irrep.isContinuous_toEuclideanRepresentation`: both representations are
  continuous (`Representation.IsContinuous`).
* `CoreLean.WilsonLoop.Irrep.isIrreducible_toEuclideanRepresentation` (an instance): the
  representation is irreducible.
* `CoreLean.WilsonLoop.Irrep.inner_single_toEuclideanRepresentation_single`: the matrix
  coefficients are `⟪e_i, π(g) e_j⟫ = π(g)_{ij}`.
* `CoreLean.WilsonLoop.Irrep.character_eq_inv_dim_mul_toEuclideanRepresentation_character`: the
  normalised character `χ_π` is Mathlib's character of the Euclidean representation divided by
  the dimension.

## Implementation notes

* The representation is the transport (`Representation.transport`) of `π.toRepresentation`, not a
  second representation built from `π.toHom`, so that everything proved for `π.toRepresentation`
  (Schur's lemma, the characters) passes to it through `Irrep.equivToEuclideanRepresentation`.
  Its action is `Matrix.toEuclideanLin (π g)` by definition.
* Unitarity comes from the unitarity of the matrices `π(g)` through the star-algebra isomorphism
  `Matrix.toEuclideanCLM`, which maps unitary matrices to unitary operators.
* The pair `isContinuous_toEuclideanRepresentation`, `isUnitary_toEuclideanRepresentation` is
  the structure `IsContinuousUnitary` of upstream's library `PeterWeyl`
  (`LEAN/Libraries/PeterWeyl/PeterWeyl/Basic.lean`), and `EuclideanSpace ℂ (Fin (dim π))` lies in
  `Type`, as its `FDUnitaryRep` asks.  That library is not a dependency of `CoreLean` (it is built
  on another toolchain and imports all of Mathlib), so the bridge is not stated here.

## References

* [WL] `def:loop-ensemble`(iii) (the irreducible unitary representations), `app:conventions`.
-/

open scoped InnerProductSpace

namespace CoreLean

namespace WilsonLoop

namespace Irrep

variable {N : ℕ} {G : GaugeGroup N} (π : Irrep G)

/-- **An irreducible unitary representation on the Euclidean space**: `π`
([WL] `def:loop-ensemble`(iii)) as a representation of `G` on `ℂ^{dim π}` with its inner product,
`EuclideanSpace ℂ (Fin (dim π))`, `g ↦ (v ↦ π(g) v)`.  It is the transport of
`π.toRepresentation` along `WithLp.linearEquiv`. -/
noncomputable def toEuclideanRepresentation :
    Representation ℂ G.carrier (EuclideanSpace ℂ (Fin π.dim)) :=
  π.toRepresentation.transport (WithLp.linearEquiv 2 ℂ (Fin π.dim → ℂ)).symm

/-- `π(g)` acts on the Euclidean space by the linear map `Matrix.toEuclideanLin` of the matrix
`π(g)`. -/
theorem toEuclideanRepresentation_apply (g : G.carrier) :
    π.toEuclideanRepresentation g =
      Matrix.toEuclideanLin (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) :=
  rfl

/-- `π(g)` acts on the Euclidean space by the continuous linear map `Matrix.toEuclideanCLM` of the
matrix `π(g)`. -/
theorem toEuclideanRepresentation_apply_eq_toEuclideanCLM (g : G.carrier)
    (v : EuclideanSpace ℂ (Fin π.dim)) :
    π.toEuclideanRepresentation g v =
      Matrix.toEuclideanCLM (n := Fin π.dim) (𝕜 := ℂ) (π.toHom g) v :=
  rfl

@[simp]
theorem toEuclideanRepresentation_toLp (g : G.carrier) (v : Fin π.dim → ℂ) :
    π.toEuclideanRepresentation g (WithLp.toLp 2 v) =
      WithLp.toLp 2 ((π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).mulVec v) :=
  rfl

@[simp]
theorem ofLp_toEuclideanRepresentation_apply (g : G.carrier) (v : EuclideanSpace ℂ (Fin π.dim)) :
    WithLp.ofLp (π.toEuclideanRepresentation g v) =
      (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).mulVec (WithLp.ofLp v) :=
  rfl

/-- **The two models of `π` are equivalent**: `WithLp.toLp` intertwines `π.toRepresentation` with
`π.toEuclideanRepresentation`. -/
noncomputable def equivToEuclideanRepresentation :
    π.toRepresentation.Equiv π.toEuclideanRepresentation :=
  π.toRepresentation.transportEquiv _

@[simp]
theorem equivToEuclideanRepresentation_apply (v : Fin π.dim → ℂ) :
    π.equivToEuclideanRepresentation v = WithLp.toLp 2 v :=
  rfl

/-- **The Euclidean representation is irreducible.** -/
instance isIrreducible_toEuclideanRepresentation : π.toEuclideanRepresentation.IsIrreducible :=
  Representation.isIrreducible_transport _ _

/-- **An irreducible unitary representation is unitary** for the inner product of
`EuclideanSpace ℂ (Fin (dim π))`: `⟪π(g) v, π(g) w⟫ = ⟪v, w⟫`. -/
theorem isUnitary_toEuclideanRepresentation : π.toEuclideanRepresentation.IsUnitary :=
  fun g v w ↦ by
    have hU : (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) ∈ unitary _ := (π.toHom g).2
    rw [toEuclideanRepresentation_apply_eq_toEuclideanCLM,
      toEuclideanRepresentation_apply_eq_toEuclideanCLM]
    exact ContinuousLinearMap.inner_map_map_of_mem_unitary
      (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin π.dim) (𝕜 := ℂ)) hU) v w

/-- **`π(g)^* = π(g⁻¹)`** on the Euclidean space. -/
theorem adjoint_toEuclideanRepresentation (g : G.carrier) :
    (π.toEuclideanRepresentation g).adjoint = π.toEuclideanRepresentation g⁻¹ :=
  π.isUnitary_toEuclideanRepresentation.adjoint_eq g

@[simp]
theorem norm_toEuclideanRepresentation_apply (g : G.carrier) (v : EuclideanSpace ℂ (Fin π.dim)) :
    ‖π.toEuclideanRepresentation g v‖ = ‖v‖ :=
  π.isUnitary_toEuclideanRepresentation.norm_map g v

/-- The orbit maps `g ↦ π(g) v` on the Euclidean space are continuous. -/
@[fun_prop]
theorem continuous_toEuclideanRepresentation_apply (v : EuclideanSpace ℂ (Fin π.dim)) :
    Continuous fun g ↦ π.toEuclideanRepresentation g v :=
  (PiLp.continuous_toLp 2 _).comp (π.continuous_toRepresentation_apply (WithLp.ofLp v))

/-- `π.toRepresentation` is a continuous representation
(`UnitaryRep.isContinuous_toRepresentation`). -/
theorem isContinuous_toRepresentation : π.toRepresentation.IsContinuous :=
  π.toUnitaryRep.isContinuous_toRepresentation

/-- The Euclidean representation is a continuous representation. -/
theorem isContinuous_toEuclideanRepresentation : π.toEuclideanRepresentation.IsContinuous :=
  ⟨π.continuous_toEuclideanRepresentation_apply⟩

/-- **The matrix coefficients**: `⟪e_i, π(g) e_j⟫ = π(g)_{ij}` for the standard orthonormal basis
`e_i = EuclideanSpace.single i 1`. -/
theorem inner_single_toEuclideanRepresentation_single (g : G.carrier) (i j : Fin π.dim) :
    ⟪EuclideanSpace.single i 1, π.toEuclideanRepresentation g (EuclideanSpace.single j 1)⟫_ℂ =
      (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) i j := by
  simp [EuclideanSpace.inner_single_left]

/-- Mathlib's character of the Euclidean representation is the trace of `π(g)`. -/
@[simp]
theorem character_toEuclideanRepresentation (g : G.carrier) :
    π.toEuclideanRepresentation.character g =
      (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).trace := by
  rw [← Representation.char_iso π.equivToEuclideanRepresentation, character_toRepresentation]

/-- **The normalised character** `χ_π = (dim π)⁻¹ Tr π` of [WL] `def:loop-ensemble`(iii) is
Mathlib's character of the Euclidean representation, divided by the dimension. -/
theorem character_eq_inv_dim_mul_toEuclideanRepresentation_character (g : G.carrier) :
    π.character g = (π.dim : ℂ)⁻¹ * π.toEuclideanRepresentation.character g := by
  rw [character_toEuclideanRepresentation, character, ntr]

end Irrep

end WilsonLoop

end CoreLean
