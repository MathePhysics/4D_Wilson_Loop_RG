module

public import Mathlib.RepresentationTheory.Character
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Irreducible
public import CoreLean.WilsonLoop.GaugeGroup.UnitaryRep

@[expose] public section

/-!
# An irreducible unitary representation as a Mathlib representation

The irreducible unitary representations `π` of the gauge group `G` of [WL] `def:loop-ensemble`(iii)
are matrix representations (`CoreLean.WilsonLoop.Irrep`): a continuous homomorphism
`π.toHom : G → U(dim π)` whose invariant subspaces of `ℂ^{dim π}` are `0` and everything.  This
file reads them as representations in Mathlib's sense, `G` acting on `Fin (dim π) → ℂ` by matrix
multiplication (`Irrep.toRepresentation`), so that Mathlib's representation theory applies to
them: they are irreducible (`Representation.IsIrreducible`), Schur's lemma holds for them, and
their normalised characters are the characters of Mathlib divided by the dimension.

## Main definitions

* `CoreLean.WilsonLoop.Irrep.toRepresentation`: `π` as a `Representation ℂ G (Fin (dim π) → ℂ)`,
  `g ↦ (v ↦ π(g) v)`.
* `CoreLean.WilsonLoop.Irrep.intertwiningMapOfMatrix`: a matrix `A` with `A π(g) = σ(g) A` as an
  intertwining map `v ↦ A v` from `π.toRepresentation` to `σ.toRepresentation`.

## Main statements

* `CoreLean.WilsonLoop.Irrep.toRepresentation_apply_apply`,
  `CoreLean.WilsonLoop.Irrep.toMatrix'_toRepresentation`: the action is the multiplication by the
  matrix `π(g)`, and the matrix of `π.toRepresentation g` is `π(g)`.
* `CoreLean.WilsonLoop.Irrep.continuous_toRepresentation_apply`: the orbit maps are continuous.
* `CoreLean.WilsonLoop.Irrep.isIntertwiningMap_toLin'_iff`: a matrix `A` intertwines two
  representations `π`, `σ` if and only if `A π(g) = σ(g) A` for every `g`.
* `CoreLean.WilsonLoop.Irrep.intertwiningMapOfMatrix_eq_zero_iff`: the intertwining map of `A` is
  `0` if and only if `A = 0`.
* `CoreLean.WilsonLoop.Irrep.isIrreducible_toRepresentation` (an instance): `π.toRepresentation`
  is irreducible.
* `CoreLean.WilsonLoop.Irrep.character_eq_inv_dim_mul_toRepresentation_character`: the
  normalised character `χ_π = (dim π)⁻¹ Tr π` of [WL] is Mathlib's character of
  `π.toRepresentation` divided by the dimension.

## Implementation notes

* `π.toRepresentation` is `UnitaryRep.toRepresentation` for the continuous unitary
  representation `π.toUnitaryRep` (`GaugeGroup/UnitaryRep.lean`), which also gives the action and
  its continuity; only irreducibility and the intertwining maps are proper to `Irrep`.
* `Representation` rather than `FDRep`: Mathlib's irreducibility, Schur lemma and characters are
  stated for `Representation`, and `FDRep.of π.toRepresentation` gives the categorical form when
  it is needed.  Mathlib relates the simple objects of `FDRep` to `IsIrreducible` only through
  `IsSimpleModule`; the instance `CategoryTheory.Simple (FDRep.of π.toRepresentation)` is not
  provided here.
* Irreducibility is read through the invariant submodules
  (`Representation.IsIrreducible.of_forall_eq_bot_or_eq_top` of
  `ForMathlib/RepresentationTheory/Irreducible.lean`), the form of `Irrep.irreducible`.
* The space is `Fin (dim π) → ℂ`, on which Mathlib's unitary matrices act
  (`Matrix.UnitaryGroup.embeddingGL`); the representation is defined through that action.  The
  unitarity of `π` in the sense of an inner product (`Representation.IsUnitary` of
  `ForMathlib/RepresentationTheory/Unitary.lean`, `IsContinuousUnitary` of upstream's `PeterWeyl`
  library) needs the Euclidean space `EuclideanSpace ℂ (Fin (dim π))`; it is stated for the
  transport of `π.toRepresentation` there, `Irrep.toEuclideanRepresentation`, in
  `GaugeGroup/IrrepUnitary.lean`.
* Schur's lemma for `π`, `Irrep.exists_eq_smul_one_of_commute`, is proved from Mathlib's
  through `Irrep.isIntertwiningMap_toLin'_iff` in `GaugeGroup/Schur.lean`.

## References

* [WL] `def:loop-ensemble`(iii) (the irreducible unitary representations and their normalised
  characters).
-/

namespace CoreLean

namespace WilsonLoop

namespace Irrep

variable {N : ℕ} {G : GaugeGroup N} (π : Irrep G)

/-- An irreducible unitary representation `π` ([WL] `def:loop-ensemble`(iii)) as a representation
in Mathlib's sense: `G` acts on `Fin (dim π) → ℂ` by `v ↦ π(g) v`.  It is
`UnitaryRep.toRepresentation` for `π.toUnitaryRep`. -/
noncomputable def toRepresentation : Representation ℂ G.carrier (Fin π.dim → ℂ) :=
  π.toUnitaryRep.toRepresentation

/-- `π.toRepresentation` is the representation of the continuous unitary representation
`π.toUnitaryRep` (`UnitaryRep.toRepresentation`), so that the `UnitaryRep` API applies to it. -/
theorem toRepresentation_eq : π.toRepresentation = π.toUnitaryRep.toRepresentation :=
  rfl

/-- `π.toRepresentation g` is the linear map `v ↦ π(g) v` of the matrix `π(g)`. -/
theorem toRepresentation_apply (g : G.carrier) :
    π.toRepresentation g = Matrix.toLin' (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) :=
  rfl

/-- `G` acts on `Fin (dim π) → ℂ` by multiplication by the matrices `π(g)`. -/
@[simp]
theorem toRepresentation_apply_apply (g : G.carrier) (v : Fin π.dim → ℂ) :
    π.toRepresentation g v = (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).mulVec v :=
  rfl

/-- The matrix of `π.toRepresentation g` is `π(g)`. -/
@[simp]
theorem toMatrix'_toRepresentation (g : G.carrier) :
    LinearMap.toMatrix' (π.toRepresentation g) = (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) :=
  LinearMap.toMatrix'_toLin' _

/-- The orbit maps `g ↦ π(g) v` are continuous. -/
@[fun_prop]
theorem continuous_toRepresentation_apply (v : Fin π.dim → ℂ) :
    Continuous fun g ↦ π.toRepresentation g v :=
  π.toUnitaryRep.continuous_toRepresentation_apply v

variable {π}

/-- **Intertwining matrices**: the matrix `A` intertwines `π` with `σ`, as the linear map
`v ↦ A v`, if and only if `A π(g) = σ(g) A` for every `g`. -/
theorem isIntertwiningMap_toLin'_iff {σ : Irrep G} {A : Matrix (Fin σ.dim) (Fin π.dim) ℂ} :
    π.toRepresentation.IsIntertwiningMap σ.toRepresentation (Matrix.toLin' A) ↔
      ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
        (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A := by
  simp only [Representation.isIntertwiningMap_iff_comp, toRepresentation_apply,
    ← Matrix.toLin'_mul, (EmbeddingLike.injective Matrix.toLin').eq_iff]

/-- A matrix `A` with `A π(g) = σ(g) A` for every `g`, as the intertwining map `v ↦ A v` from
`π.toRepresentation` to `σ.toRepresentation`. -/
noncomputable def intertwiningMapOfMatrix {σ : Irrep G} {A : Matrix (Fin σ.dim) (Fin π.dim) ℂ}
    (hA : ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
      (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A) :
    π.toRepresentation.IntertwiningMap σ.toRepresentation :=
  (Matrix.toLin' A).intertwiningMap_of_isIntertwiningMap _ _ (isIntertwiningMap_toLin'_iff.2 hA).1

section IntertwiningMapOfMatrix

variable {σ : Irrep G} {A : Matrix (Fin σ.dim) (Fin π.dim) ℂ}
  (hA : ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
    (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A)

@[simp]
theorem toLinearMap_intertwiningMapOfMatrix :
    (intertwiningMapOfMatrix hA).toLinearMap = Matrix.toLin' A :=
  rfl

@[simp]
theorem coe_intertwiningMapOfMatrix : ⇑(intertwiningMapOfMatrix hA) = A.mulVec :=
  rfl

theorem intertwiningMapOfMatrix_apply (v : Fin π.dim → ℂ) :
    intertwiningMapOfMatrix hA v = A.mulVec v :=
  rfl

@[simp]
theorem intertwiningMapOfMatrix_eq_zero_iff : intertwiningMapOfMatrix hA = 0 ↔ A = 0 := by
  rw [← Matrix.toLin'.injective.eq_iff, map_zero, ← toLinearMap_intertwiningMapOfMatrix hA]
  exact ⟨congrArg _, fun h ↦ Representation.IntertwiningMap.ext h⟩

end IntertwiningMapOfMatrix

variable (π)

/-- **An irreducible unitary representation is irreducible in Mathlib's sense**: the space
`Fin (dim π) → ℂ` is nontrivial since `dim π > 0`, and its invariant subspaces are `0` and
everything (`Irrep.irreducible`). -/
instance isIrreducible_toRepresentation : π.toRepresentation.IsIrreducible :=
  have : Nonempty (Fin π.dim) := ⟨⟨0, π.dim_pos⟩⟩
  .of_forall_eq_bot_or_eq_top π.irreducible

/-- Mathlib's character of `π.toRepresentation` is the trace of `π(g)`. -/
@[simp]
theorem character_toRepresentation (g : G.carrier) :
    π.toRepresentation.character g = (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ).trace :=
  Matrix.trace_toLin'_eq _

/-- **The normalised character** `χ_π = (dim π)⁻¹ Tr π` of [WL] `def:loop-ensemble`(iii)
(`Irrep.character`) is Mathlib's character of `π.toRepresentation`, divided by the dimension. -/
theorem character_eq_inv_dim_mul_toRepresentation_character (g : G.carrier) :
    π.character g = (π.dim : ℂ)⁻¹ * π.toRepresentation.character g := by
  rw [character_toRepresentation, character, ntr]

end Irrep

end WilsonLoop

end CoreLean
