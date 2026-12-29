module

public import CoreLean.WilsonLoop.GaugeGroup.Schur

/-!
# The normalised characters of irreducible unitary representations

The normalised character `χ_π = (dim π)⁻¹ Tr π` of an irreducible unitary representation `π`
([WL] `def:loop-ensemble`(iii), `CoreLean.WilsonLoop.Irrep.character`) is Mathlib's character of
`π.toRepresentation` divided by the dimension
(`Irrep.character_eq_inv_dim_mul_toRepresentation_character`).  This file derives its elementary
properties from Mathlib's (`Mathlib/RepresentationTheory/Character.lean`): `χ_π(1) = 1`, the
characters of equivalent representations agree, and so do the characters of two representations
related by a nonzero intertwining matrix (Schur's lemma).  Unitarity gives `χ_π(g⁻¹) = conj χ_π(g)`.

## Main statements

* `CoreLean.WilsonLoop.Irrep.character_one`: `χ_π(1) = 1`, from `Representation.char_one`.
* `CoreLean.WilsonLoop.Irrep.dim_eq_of_equiv`, `CoreLean.WilsonLoop.Irrep.character_eq_of_equiv`:
  equivalent representations have the same dimension and the same normalised character, from
  `Representation.char_iso`.
* `CoreLean.WilsonLoop.Irrep.character_eq_of_intertwining`: if a nonzero matrix `A` satisfies
  `A π(g) = σ(g) A` for every `g`, then `χ_π = χ_σ`.
* `CoreLean.WilsonLoop.Irrep.character_inv`: `χ_π(g⁻¹) = conj χ_π(g)`.

## Implementation notes

`Irrep.character_mul_comm` and `Irrep.character_conj` (`Sanity/Gauge.lean`) are
`Representation.char_mul_comm` and `Representation.char_conj` read through
`Irrep.character_eq_inv_dim_mul_toRepresentation_character`; they are proved there by hand, in a
file which does not import Mathlib's representation theory.  `|χ_π(g)| ≤ 1` is
`Irrep.norm_character_le_one` (`Proof/Observable.lean`).

## References

* [WL] `def:loop-ensemble`(iii) (the normalised characters).
-/

@[expose] public section

open ComplexConjugate

namespace CoreLean

namespace WilsonLoop

namespace Irrep

variable {N : ℕ} {G : GaugeGroup N} (π : Irrep G)

/-- The normalised character of [WL] `def:loop-ensemble`(iii) is `1` at the identity: Mathlib's
character of the identity is the dimension (`Representation.char_one`). -/
@[simp]
theorem character_one : π.character 1 = 1 := by
  have h : (π.dim : ℂ) ≠ 0 := Nat.cast_ne_zero.2 π.dim_pos.ne'
  rw [character_eq_inv_dim_mul_toRepresentation_character, Representation.char_one,
    Module.finrank_fin_fun, inv_mul_cancel₀ h]

/-- `χ_π(g⁻¹)` is the complex conjugate of `χ_π(g)` for the normalised character of
[WL] `def:loop-ensemble`(iii): `π(g⁻¹) = π(g)*` since `π(g)` is unitary. -/
@[simp]
theorem character_inv (g : G.carrier) : π.character g⁻¹ = conj (π.character g) := by
  simp [character, ntr, Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

variable {π}

/-- Equivalent representations have the same dimension. -/
theorem dim_eq_of_equiv {σ : Irrep G} (e : π.toRepresentation.Equiv σ.toRepresentation) :
    π.dim = σ.dim := by
  simpa using e.toLinearEquiv.finrank_eq

/-- **Equivalent representations have the same normalised character**
(`Representation.char_iso`). -/
theorem character_eq_of_equiv {σ : Irrep G} (e : π.toRepresentation.Equiv σ.toRepresentation) :
    π.character = σ.character := by
  ext g
  rw [character_eq_inv_dim_mul_toRepresentation_character,
    character_eq_inv_dim_mul_toRepresentation_character, Representation.char_iso e,
    dim_eq_of_equiv e]

/-- **Schur's lemma for characters**: if a nonzero matrix `A` satisfies `A π(g) = σ(g) A` for
every `g`, then `π` and `σ` are equivalent (`Irrep.equivOfIntertwining`), so that their
normalised characters agree. -/
theorem character_eq_of_intertwining {σ : Irrep G} {A : Matrix (Fin σ.dim) (Fin π.dim) ℂ}
    (hA : ∀ g : G.carrier, A * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) =
      (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A) (hA0 : A ≠ 0) :
    π.character = σ.character :=
  character_eq_of_equiv (π.equivOfIntertwining hA hA0)

end Irrep

end WilsonLoop

end CoreLean
