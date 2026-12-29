module

public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.SchurOrthogonality
public import CoreLean.WilsonLoop.GaugeGroup.IrrepCharacter
public import CoreLean.WilsonLoop.GaugeGroup.IrrepUnitary

/-!
# Schur orthogonality for the irreducible unitary representations of the gauge group

Let `G` be a compact gauge group and `μ` a finite nonzero left-invariant measure on it, such as the
normalised Haar measure `CoreLean.WilsonLoop.haar G` of [WL] (after `eq:lattice-measure`).  For the
irreducible unitary representations `π`, `σ` of [WL] `def:loop-ensemble`(iii)
(`CoreLean.WilsonLoop.Irrep`) this file proves the **Schur orthogonality relations** of the matrix
coefficients,
`∫ π(g)_{ij} conj σ(g)_{kl} dμ(g) = 0` if `π` and `σ` are not equivalent, and
`⨍ π(g)_{ij} conj π(g)_{kl} dμ(g) = δ_{ik} δ_{jl} / dim π`, with their form against the inverse,
`⨍ π(g)_{ij} π(g⁻¹)_{kl} dμ(g) = δ_{il} δ_{jk} / dim π`,
and the **orthogonality of the normalised characters** `χ_π = (dim π)⁻¹ Tr π`:
`∫ χ_π conj χ_σ dμ = 0` if `π` and `σ` are not equivalent, and `1 / (dim π)²` if they are and `μ`
is a probability measure.  With Mathlib's (unnormalised) characters the latter reads
`⨍ Tr π(g) conj Tr σ(g) dμ(g) = 1` or `0`.  For a probability measure, such as `haar G`, the mean
`⨍` is the integral (`MeasureTheory.average_eq_integral`).

## Main statements

* `CoreLean.WilsonLoop.Irrep.integral_toHom_mul_conj_toHom_eq_zero`,
  `CoreLean.WilsonLoop.Irrep.average_toHom_mul_conj_toHom`,
  `CoreLean.WilsonLoop.Irrep.integral_toHom_mul_conj_toHom`: the matrix coefficients.
* `CoreLean.WilsonLoop.Irrep.average_toHom_mul_toHom_inv`,
  `CoreLean.WilsonLoop.Irrep.integral_toHom_mul_toHom_inv`: the matrix coefficients against those
  of the inverse, with no unitarity.
* `CoreLean.WilsonLoop.Irrep.average_character_toRepresentation_mul_conj`,
  `CoreLean.WilsonLoop.Irrep.integral_character_toRepresentation_mul_conj`: Mathlib's characters
  are orthonormal.
* `CoreLean.WilsonLoop.Irrep.integral_character_mul_conj_eq_zero`,
  `CoreLean.WilsonLoop.Irrep.integral_character_mul_conj_of_equiv`,
  `CoreLean.WilsonLoop.Irrep.integral_character_mul_conj_self`: the normalised characters.

## Implementation notes

* The relations are the general ones of `ForMathlib/RepresentationTheory/SchurOrthogonality.lean`
  and `ForMathlib/RepresentationTheory/Average.lean`, applied to the unitary representation
  `Irrep.toEuclideanRepresentation` (matrix coefficients `⟪e_i, π(g) e_j⟫ = π(g)_{ij}`) and to
  `Irrep.toRepresentation` (characters).
* Equivalence is that of Mathlib's representations, `π.toRepresentation.Equiv σ.toRepresentation`,
  and inequivalence is `IsEmpty` of it, as in `Representation.char_orthonormal`; no separate
  relation on `Irrep` is introduced.  A nonzero matrix `A` with `A π(g) = σ(g) A` gives such an
  equivalence (`Irrep.equivOfIntertwining`).
* The measure is any finite left-invariant measure on the compact group `G`, nonzero where the
  result is not `0`, and a probability measure where the normalisation of [WL] is used; on the
  normalised Haar measure `haar G` the instances are those of `Proof/Haar.lean`.

## References

* [WL] `def:loop-ensemble`(iii) (the irreducible unitary representations and their normalised
  characters), `eq:lattice-measure` (the normalised Haar measure).
-/

@[expose] public section

open MeasureTheory Module
open scoped InnerProductSpace ComplexConjugate

namespace CoreLean

namespace WilsonLoop

namespace Irrep

variable {N : ℕ} {G : GaugeGroup N} {π σ : Irrep G}

/-- `π.toEuclideanRepresentation` and `σ.toEuclideanRepresentation` are equivalent exactly when
`π.toRepresentation` and `σ.toRepresentation` are. -/
theorem nonempty_equiv_toEuclideanRepresentation_iff :
    Nonempty (π.toEuclideanRepresentation.Equiv σ.toEuclideanRepresentation) ↔
      Nonempty (π.toRepresentation.Equiv σ.toRepresentation) :=
  (Representation.Equiv.nonempty_congr π.equivToEuclideanRepresentation
    σ.equivToEuclideanRepresentation).symm

/-- Mathlib's character of `π.toRepresentation` at `g⁻¹` is the conjugate of its value at `g`:
`Tr π(g⁻¹) = conj Tr π(g)`, `π(g)` being unitary. -/
theorem character_toRepresentation_inv (π : Irrep G) (g : G.carrier) :
    π.toRepresentation.character g⁻¹ = conj (π.toRepresentation.character g) := by
  simp [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose]

/-- The integral of `χ_π conj χ_σ` is that of `Tr π conj Tr σ` divided by `dim π dim σ`. -/
theorem integral_character_mul_conj {μ : Measure G.carrier} :
    ∫ g, π.character g * conj (σ.character g) ∂μ =
      ((π.dim : ℂ) * σ.dim)⁻¹ *
        ∫ g, π.toRepresentation.character g * conj (σ.toRepresentation.character g) ∂μ := by
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  simp only [character_eq_inv_dim_mul_toRepresentation_character, map_mul, map_inv₀,
    map_natCast]
  ring

variable [CompactSpace G.carrier] {μ : Measure G.carrier} [μ.IsMulLeftInvariant]

/-! ### Matrix coefficients -/

/-- **Schur orthogonality of the matrix coefficients of inequivalent representations**:
`∫ π(g)_{ij} conj σ(g)_{kl} dμ(g) = 0` if `π` and `σ` are not equivalent, for every finite
left-invariant measure. -/
theorem integral_toHom_mul_conj_toHom_eq_zero [IsFiniteMeasure μ]
    (h : IsEmpty (π.toRepresentation.Equiv σ.toRepresentation)) (i j : Fin π.dim)
    (k l : Fin σ.dim) :
    ∫ g, (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) i j *
      conj ((σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) k l) ∂μ = 0 := by
  have h' : IsEmpty (σ.toEuclideanRepresentation.Equiv π.toEuclideanRepresentation) := by
    rwa [← not_nonempty_iff, Representation.Equiv.nonempty_comm,
      nonempty_equiv_toEuclideanRepresentation_iff, not_nonempty_iff]
  simp_rw [← inner_single_toEuclideanRepresentation_single]
  exact σ.isContinuous_toEuclideanRepresentation.integral_inner_mul_conj_inner_eq_zero
    π.isContinuous_toEuclideanRepresentation σ.isUnitary_toEuclideanRepresentation h' _ _ _ _

variable (π) in
/-- **Schur orthogonality of the matrix coefficients of one representation**:
`⨍ π(g)_{ij} conj π(g)_{kl} dμ(g) = δ_{ik} δ_{jl} / dim π`, for every finite nonzero
left-invariant measure. -/
theorem average_toHom_mul_conj_toHom [IsFiniteMeasure μ] [NeZero μ] (i j k l : Fin π.dim) :
    ⨍ g, (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) i j *
      conj ((π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) k l) ∂μ =
        if i = k ∧ j = l then (π.dim : ℂ)⁻¹ else 0 := by
  simp_rw [← inner_single_toEuclideanRepresentation_single]
  rw [π.isContinuous_toEuclideanRepresentation.average_inner_mul_conj_inner
    π.isUnitary_toEuclideanRepresentation, finrank_euclideanSpace_fin]
  simp only [EuclideanSpace.inner_single_left, PiLp.single_apply, map_one, one_mul]
  by_cases hik : i = k <;> by_cases hjl : j = l <;> simp [hik, hjl, eq_comm]

variable (π) in
/-- **Schur orthogonality of the matrix coefficients of one representation**, for a
left-invariant probability measure such as `haar G`:
`∫ π(g)_{ij} conj π(g)_{kl} dμ(g) = δ_{ik} δ_{jl} / dim π`. -/
theorem integral_toHom_mul_conj_toHom [IsProbabilityMeasure μ] (i j k l : Fin π.dim) :
    ∫ g, (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) i j *
      conj ((π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) k l) ∂μ =
        if i = k ∧ j = l then (π.dim : ℂ)⁻¹ else 0 := by
  rw [← average_eq_integral, average_toHom_mul_conj_toHom]

variable (π) in
/-- **The matrix coefficients against those of the inverse**:
`⨍ π(g)_{ij} π(g⁻¹)_{kl} dμ(g) = δ_{il} δ_{jk} / dim π`, for every finite nonzero left-invariant
measure.  No unitarity is used. -/
theorem average_toHom_mul_toHom_inv [IsFiniteMeasure μ] [NeZero μ] (i j k l : Fin π.dim) :
    ⨍ g, (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) i j *
      (π.toHom g⁻¹ : Matrix (Fin π.dim) (Fin π.dim) ℂ) k l ∂μ =
        if i = l ∧ j = k then (π.dim : ℂ)⁻¹ else 0 := by
  have := π.isContinuous_toRepresentation.average_apply_mul_apply_inv (μ := μ)
    (LinearMap.proj i) (LinearMap.proj k) (Pi.single j 1) (Pi.single l 1)
  simp only [toRepresentation_apply_apply, LinearMap.coe_proj, Function.eval,
    Module.finrank_fin_fun, Matrix.mulVec_single_one, Matrix.col_apply] at this
  rw [this]
  by_cases hil : i = l <;> by_cases hjk : j = k <;> simp [hil, hjk, eq_comm]

variable (π) in
/-- **The matrix coefficients against those of the inverse**, for a left-invariant probability
measure such as `haar G`: `∫ π(g)_{ij} π(g⁻¹)_{kl} dμ(g) = δ_{il} δ_{jk} / dim π`. -/
theorem integral_toHom_mul_toHom_inv [IsProbabilityMeasure μ] (i j k l : Fin π.dim) :
    ∫ g, (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) i j *
      (π.toHom g⁻¹ : Matrix (Fin π.dim) (Fin π.dim) ℂ) k l ∂μ =
        if i = l ∧ j = k then (π.dim : ℂ)⁻¹ else 0 := by
  rw [← average_eq_integral, average_toHom_mul_toHom_inv]

/-! ### Characters -/

open scoped Classical in
/-- **Orthogonality of characters** (Mathlib's characters `Tr π`):
`⨍ Tr π(g) conj Tr σ(g) dμ(g)` is `1` if `π` and `σ` are equivalent and `0` otherwise, for every
finite nonzero left-invariant measure. -/
theorem average_character_toRepresentation_mul_conj [IsFiniteMeasure μ] [NeZero μ] :
    ⨍ g, π.toRepresentation.character g * conj (σ.toRepresentation.character g) ∂μ =
      if Nonempty (π.toRepresentation.Equiv σ.toRepresentation) then 1 else 0 := by
  simp_rw [← character_toRepresentation_inv]
  rw [π.isContinuous_toRepresentation.average_char_orthonormal σ.isContinuous_toRepresentation]
  simp_rw [Representation.Equiv.nonempty_comm (ρ := σ.toRepresentation)]

open scoped Classical in
/-- **Orthogonality of characters** (Mathlib's characters `Tr π`), for a left-invariant
probability measure such as `haar G`: `∫ Tr π(g) conj Tr σ(g) dμ(g)` is `1` if `π` and `σ` are
equivalent and `0` otherwise. -/
theorem integral_character_toRepresentation_mul_conj [IsProbabilityMeasure μ] :
    ∫ g, π.toRepresentation.character g * conj (σ.toRepresentation.character g) ∂μ =
      if Nonempty (π.toRepresentation.Equiv σ.toRepresentation) then 1 else 0 := by
  rw [← average_eq_integral, average_character_toRepresentation_mul_conj]

/-- **Orthogonality of the normalised characters of inequivalent representations**:
`∫ χ_π conj χ_σ dμ = 0` if `π` and `σ` are not equivalent, for every finite left-invariant
measure ([WL] `def:loop-ensemble`(iii)). -/
theorem integral_character_mul_conj_eq_zero [IsFiniteMeasure μ]
    (h : IsEmpty (π.toRepresentation.Equiv σ.toRepresentation)) :
    ∫ g, π.character g * conj (σ.character g) ∂μ = 0 := by
  have h' : IsEmpty (σ.toRepresentation.Equiv π.toRepresentation) := by
    rwa [← not_nonempty_iff, Representation.Equiv.nonempty_comm, not_nonempty_iff]
  simp_rw [integral_character_mul_conj, ← character_toRepresentation_inv,
    π.isContinuous_toRepresentation.integral_char_mul_char_inv_eq_zero
      σ.isContinuous_toRepresentation h', mul_zero]

/-- **The normalised characters of equivalent representations**:
`∫ χ_π conj χ_σ dμ = 1 / (dim π)²` if `π` and `σ` are equivalent, for a left-invariant
probability measure such as `haar G` ([WL] `def:loop-ensemble`(iii)). -/
theorem integral_character_mul_conj_of_equiv [IsProbabilityMeasure μ]
    (e : π.toRepresentation.Equiv σ.toRepresentation) :
    ∫ g, π.character g * conj (σ.character g) ∂μ = ((π.dim : ℂ) ^ 2)⁻¹ := by
  classical
  have he : Nonempty (π.toRepresentation.Equiv σ.toRepresentation) := ⟨e⟩
  rw [integral_character_mul_conj, integral_character_toRepresentation_mul_conj]
  simp [he, sq, ← dim_eq_of_equiv e]

variable (π) in
/-- **The normalised character has mean square `1 / (dim π)²`**:
`∫ |χ_π|² dμ = 1 / (dim π)²` for a left-invariant probability measure such as `haar G`
([WL] `def:loop-ensemble`(iii)). -/
theorem integral_character_mul_conj_self [IsProbabilityMeasure μ] :
    ∫ g, π.character g * conj (π.character g) ∂μ = ((π.dim : ℂ) ^ 2)⁻¹ :=
  integral_character_mul_conj_of_equiv (.refl _)

end Irrep

end WilsonLoop

end CoreLean
