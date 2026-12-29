module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.CharacterConvolution
public import CoreLean.WilsonLoop.GaugeGroup.SchurOrthogonality
public import CoreLean.WilsonLoop.Sanity.Gauge

/-!
# The Haar integrals of a link variable which occurs twice

Let `G` be a compact gauge group, `μ` a finite nonzero left-invariant measure on it, such as the
normalised Haar measure `CoreLean.WilsonLoop.haar G` of [WL] (after `eq:lattice-measure`), and
`π`, `σ` irreducible unitary representations ([WL] `def:loop-ensemble`(iii),
`CoreLean.WilsonLoop.Irrep`).  A word of the loops of [WL] is a normalised trace of a product of
the matrices `π(U(b))^{±1}` of the link variables and of insertions.  When one link variable `g`
occurs twice, once forwards and once backwards, it is integrated out by the identities of this
file, in matrix form, with the normalised trace `ntr = (dim π)⁻¹ Tr` and the normalised character
`χ_π = ntr ∘ π`:

* `⨍ π(g) A π(g⁻¹) dμ(g) = ntr(A) 1`, and `∫ σ(g) A π(g⁻¹) dμ(g) = 0` if `π` and `σ` are not
  equivalent;
* `⨍ ntr (X π(g) Y π(g⁻¹)) dμ(g) = ntr X ntr Y` (the link inside one trace), and
  `⨍ ntr (X π(g)) ntr (π(g⁻¹) Y) dμ(g) = ntr (X Y) / (dim π)²` (the link in two traces);
* for the characters: `⨍ χ_π(x g y g⁻¹) dμ(g) = χ_π(x) χ_π(y)`,
  `⨍ χ_π(x g) χ_π(g⁻¹ y) dμ(g) = χ_π(x y) / (dim π)²`, and
  `⨍ χ_π(g x) conj χ_π(g) dμ(g) = χ_π(x) / (dim π)²`, each `0` for inequivalent representations
  in the second and third forms.

For a probability measure, such as `haar G`, the mean `⨍` is the integral
(`MeasureTheory.average_eq_integral`); the integral forms are stated as well.

## Main statements

* `CoreLean.WilsonLoop.Irrep.average_toHom_mul_mul_toHom_inv`,
  `CoreLean.WilsonLoop.Irrep.integral_toHom_mul_mul_toHom_inv_eq_zero`: the conjugation average.
* `CoreLean.WilsonLoop.Irrep.average_ntr_mul_toHom_mul_mul_toHom_inv`,
  `CoreLean.WilsonLoop.Irrep.average_ntr_mul_toHom_mul_ntr_toHom_inv_mul` and their `integral`
  forms: the normalised traces.
* `CoreLean.WilsonLoop.Irrep.average_character_mul_mul_mul_inv`,
  `CoreLean.WilsonLoop.Irrep.average_character_mul_mul_character_inv_mul`,
  `CoreLean.WilsonLoop.Irrep.average_character_mul_mul_conj` and their `integral` and
  `eq_zero` forms: the characters.

## Implementation notes

* Everything is read off the general identities of
  `ForMathlib/RepresentationTheory/CharacterConvolution.lean` and
  `ForMathlib/RepresentationTheory/SchurOrthogonality.lean` for the representations
  `Irrep.toRepresentation` on `Fin (dim π) → ℂ`, through `Matrix.toLin'`.  The matrix-valued
  integrals use the operator norm of `Matrix.Norms.L2Operator`, as the words of the loops do
  (`Core/LoopWordIntegral.lean`); the integral of a matrix does not depend on the norm, and the
  proofs use none: they pass to operators
  (`Irrep.toContinuousLinearMap_toLin'_average_toHom_mul_mul_toHom_inv`).
* Unitarity enters only through `conj χ_π(g) = χ_π(g⁻¹)` (`Irrep.character_inv`) in the forms with
  complex conjugates.
* Equivalence is that of Mathlib's representations, as in `GaugeGroup/SchurOrthogonality.lean`.

## References

* [WL] `def:loop-ensemble`(iii) (the irreducible unitary representations and the normalised
  characters), `eq:lattice-measure` (the normalised Haar measure), `eq:pre-grouping` (the words of
  the loops, integrated over the link variables).
-/

@[expose] public section

open MeasureTheory Module
open scoped ComplexConjugate Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

namespace Irrep

variable {N : ℕ} {G : GaugeGroup N} {π σ : Irrep G} [CompactSpace G.carrier]
  {μ : Measure G.carrier}

/-! ### The conjugation average -/

/-- **The matrix average is the operator average**: the operator `v ↦ Ā v` of
`Ā = ⨍ σ(g) A π(g⁻¹) dμ(g)` is the average of `σ g ∘ A ∘ π g⁻¹` for the representations
`Irrep.toRepresentation`. -/
theorem toContinuousLinearMap_toLin'_average_toHom_mul_mul_toHom_inv
    (A : Matrix (Fin σ.dim) (Fin π.dim) ℂ) :
    LinearMap.toContinuousLinearMap (Matrix.toLin' (⨍ g,
      (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A *
        (π.toHom g⁻¹ : Matrix (Fin π.dim) (Fin π.dim) ℂ) ∂μ)) =
      (π.toRepresentation.linHomCLM σ.toRepresentation).average μ
        (LinearMap.toContinuousLinearMap (Matrix.toLin' A)) := by
  let e : Matrix (Fin σ.dim) (Fin π.dim) ℂ ≃L[ℂ] ((Fin π.dim → ℂ) →L[ℂ] (Fin σ.dim → ℂ)) :=
    (Matrix.toLin'.trans LinearMap.toContinuousLinearMap).toContinuousLinearEquiv
  rw [(π.isContinuous_toRepresentation.linHomCLM σ.isContinuous_toRepresentation).average_apply]
  refine (e.average_comp_comm _).symm.trans ?_
  congr 1
  ext g v : 2
  simp [e, toRepresentation_apply_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]

variable [μ.IsMulLeftInvariant]

/-- **The conjugation average by inequivalent representations vanishes**:
`∫ σ(g) A π(g⁻¹) dμ(g) = 0` if `π` and `σ` are not equivalent, for every finite left-invariant
measure. -/
theorem integral_toHom_mul_mul_toHom_inv_eq_zero [IsFiniteMeasure μ]
    (h : IsEmpty (π.toRepresentation.Equiv σ.toRepresentation))
    (A : Matrix (Fin σ.dim) (Fin π.dim) ℂ) :
    ∫ g, (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * A *
      (π.toHom g⁻¹ : Matrix (Fin π.dim) (Fin π.dim) ℂ) ∂μ = 0 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  rw [← measure_smul_average]
  refine (congrArg _ (Matrix.toLin'.map_eq_zero_iff.1
    (LinearMap.toContinuousLinearMap.map_eq_zero_iff.1 ?_))).trans (smul_zero _)
  rw [toContinuousLinearMap_toLin'_average_toHom_mul_mul_toHom_inv,
    Representation.average_linHomCLM_eq_zero h]

variable (π) in
/-- **The conjugation average**: `⨍ π(g) A π(g⁻¹) dμ(g) = ntr(A) 1` for every matrix `A` and every
finite nonzero left-invariant measure. -/
theorem average_toHom_mul_mul_toHom_inv [IsFiniteMeasure μ] [NeZero μ]
    (A : Matrix (Fin π.dim) (Fin π.dim) ℂ) :
    ⨍ g, (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) * A *
      (π.toHom g⁻¹ : Matrix (Fin π.dim) (Fin π.dim) ℂ) ∂μ = ntr A • 1 := by
  refine Matrix.toLin'.injective (LinearMap.toContinuousLinearMap.injective ?_)
  rw [toContinuousLinearMap_toLin'_average_toHom_mul_mul_toHom_inv,
    π.isContinuous_toRepresentation.average_linHomCLM_self]
  ext v : 1
  simp [ntr, Matrix.trace_toLin'_eq, div_eq_inv_mul]

variable (π) in
/-- **The conjugation average**, for a left-invariant probability measure such as `haar G`:
`∫ π(g) A π(g⁻¹) dμ(g) = ntr(A) 1`. -/
theorem integral_toHom_mul_mul_toHom_inv [IsProbabilityMeasure μ]
    (A : Matrix (Fin π.dim) (Fin π.dim) ℂ) :
    ∫ g, (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) * A *
      (π.toHom g⁻¹ : Matrix (Fin π.dim) (Fin π.dim) ℂ) ∂μ = ntr A • 1 := by
  rw [← average_eq_integral, average_toHom_mul_mul_toHom_inv]

/-! ### The normalised traces -/

/-- **A link inside one trace, by inequivalent representations**:
`∫ ntr (X σ(g) Y π(g⁻¹)) dμ(g) = 0` if `π` and `σ` are not equivalent, for every finite
left-invariant measure. -/
theorem integral_ntr_mul_toHom_mul_mul_toHom_inv_eq_zero [IsFiniteMeasure μ]
    (h : IsEmpty (π.toRepresentation.Equiv σ.toRepresentation))
    (X : Matrix (Fin π.dim) (Fin σ.dim) ℂ) (Y : Matrix (Fin σ.dim) (Fin π.dim) ℂ) :
    ∫ g, ntr (X * (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) * Y *
      (π.toHom g⁻¹ : Matrix (Fin π.dim) (Fin π.dim) ℂ)) ∂μ = 0 := by
  have := π.isContinuous_toRepresentation.integral_trace_comp_comp_comp_inv_eq_zero (μ := μ)
    σ.isContinuous_toRepresentation h (Matrix.toLin' Y) (Matrix.toLin' X)
  simp only [toRepresentation_apply, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq] at this
  simp only [ntr, integral_const_mul, Matrix.mul_assoc, this, mul_zero]

variable (π) in
/-- **A link inside one trace**: `⨍ ntr (X π(g) Y π(g⁻¹)) dμ(g) = ntr X ntr Y` for all matrices
`X`, `Y` and every finite nonzero left-invariant measure. -/
theorem average_ntr_mul_toHom_mul_mul_toHom_inv [IsFiniteMeasure μ] [NeZero μ]
    (X Y : Matrix (Fin π.dim) (Fin π.dim) ℂ) :
    ⨍ g, ntr (X * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) * Y *
      (π.toHom g⁻¹ : Matrix (Fin π.dim) (Fin π.dim) ℂ)) ∂μ = ntr X * ntr Y := by
  have := π.isContinuous_toRepresentation.average_trace_comp_comp_comp_inv (μ := μ)
    (Matrix.toLin' Y) (Matrix.toLin' X)
  simp only [toRepresentation_apply, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
    Module.finrank_fin_fun] at this
  simp only [ntr, average_const_mul, Matrix.mul_assoc, this]
  ring

variable (π) in
/-- **A link inside one trace**, for a left-invariant probability measure such as `haar G`:
`∫ ntr (X π(g) Y π(g⁻¹)) dμ(g) = ntr X ntr Y`. -/
theorem integral_ntr_mul_toHom_mul_mul_toHom_inv [IsProbabilityMeasure μ]
    (X Y : Matrix (Fin π.dim) (Fin π.dim) ℂ) :
    ∫ g, ntr (X * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ) * Y *
      (π.toHom g⁻¹ : Matrix (Fin π.dim) (Fin π.dim) ℂ)) ∂μ = ntr X * ntr Y := by
  rw [← average_eq_integral, average_ntr_mul_toHom_mul_mul_toHom_inv]

/-- **A link in two traces, by inequivalent representations**:
`∫ ntr (X σ(g)) ntr (π(g⁻¹) Y) dμ(g) = 0` if `π` and `σ` are not equivalent, for every finite
left-invariant measure. -/
theorem integral_ntr_mul_toHom_mul_ntr_toHom_inv_mul_eq_zero [IsFiniteMeasure μ]
    (h : IsEmpty (π.toRepresentation.Equiv σ.toRepresentation))
    (X : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) (Y : Matrix (Fin π.dim) (Fin π.dim) ℂ) :
    ∫ g, ntr (X * (σ.toHom g : Matrix (Fin σ.dim) (Fin σ.dim) ℂ)) *
      ntr ((π.toHom g⁻¹ : Matrix (Fin π.dim) (Fin π.dim) ℂ) * Y) ∂μ = 0 := by
  have := π.isContinuous_toRepresentation.integral_trace_comp_mul_trace_comp_eq_zero (μ := μ)
    σ.isContinuous_toRepresentation h (Matrix.toLin' X) (Matrix.toLin' Y)
  simp only [toRepresentation_apply, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq] at this
  simp only [ntr, mul_mul_mul_comm _ (Matrix.trace _), integral_const_mul, this, mul_zero]

variable (π) in
/-- **A link in two traces**: `⨍ ntr (X π(g)) ntr (π(g⁻¹) Y) dμ(g) = ntr (X Y) / (dim π)²` for all
matrices `X`, `Y` and every finite nonzero left-invariant measure. -/
theorem average_ntr_mul_toHom_mul_ntr_toHom_inv_mul [IsFiniteMeasure μ] [NeZero μ]
    (X Y : Matrix (Fin π.dim) (Fin π.dim) ℂ) :
    ⨍ g, ntr (X * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ)) *
      ntr ((π.toHom g⁻¹ : Matrix (Fin π.dim) (Fin π.dim) ℂ) * Y) ∂μ =
        ntr (X * Y) / (π.dim : ℂ) ^ 2 := by
  have := π.isContinuous_toRepresentation.average_trace_comp_mul_trace_comp (μ := μ)
    (Matrix.toLin' X) (Matrix.toLin' Y)
  simp only [toRepresentation_apply, ← Matrix.toLin'_mul, Matrix.trace_toLin'_eq,
    Module.finrank_fin_fun] at this
  simp only [ntr, mul_mul_mul_comm _ (Matrix.trace _), average_const_mul, this]
  ring

variable (π) in
/-- **A link in two traces**, for a left-invariant probability measure such as `haar G`:
`∫ ntr (X π(g)) ntr (π(g⁻¹) Y) dμ(g) = ntr (X Y) / (dim π)²`. -/
theorem integral_ntr_mul_toHom_mul_ntr_toHom_inv_mul [IsProbabilityMeasure μ]
    (X Y : Matrix (Fin π.dim) (Fin π.dim) ℂ) :
    ∫ g, ntr (X * (π.toHom g : Matrix (Fin π.dim) (Fin π.dim) ℂ)) *
      ntr ((π.toHom g⁻¹ : Matrix (Fin π.dim) (Fin π.dim) ℂ) * Y) ∂μ =
        ntr (X * Y) / (π.dim : ℂ) ^ 2 := by
  rw [← average_eq_integral, average_ntr_mul_toHom_mul_ntr_toHom_inv_mul]

/-! ### The normalised characters -/

variable (π) in
/-- **`⨍ χ_π(x g y g⁻¹) dμ(g) = χ_π(x) χ_π(y)`** for the normalised character and every finite
nonzero left-invariant measure. -/
theorem average_character_mul_mul_mul_inv [IsFiniteMeasure μ] [NeZero μ] (x y : G.carrier) :
    ⨍ g, π.character (x * g * y * g⁻¹) ∂μ = π.character x * π.character y := by
  simpa [character] using π.average_ntr_mul_toHom_mul_mul_toHom_inv (μ := μ)
    (π.toHom x : Matrix (Fin π.dim) (Fin π.dim) ℂ) (π.toHom y)

variable (π) in
/-- **`∫ χ_π(x g y g⁻¹) dμ(g) = χ_π(x) χ_π(y)`** for the normalised character and a left-invariant
probability measure such as `haar G`. -/
theorem integral_character_mul_mul_mul_inv [IsProbabilityMeasure μ] (x y : G.carrier) :
    ∫ g, π.character (x * g * y * g⁻¹) ∂μ = π.character x * π.character y := by
  rw [← average_eq_integral, average_character_mul_mul_mul_inv]

/-- **The convolution of the normalised characters of inequivalent representations vanishes**:
`∫ χ_σ(x g) χ_π(g⁻¹ y) dμ(g) = 0` if `π` and `σ` are not equivalent, for every finite
left-invariant measure. -/
theorem integral_character_mul_mul_character_inv_mul_eq_zero [IsFiniteMeasure μ]
    (h : IsEmpty (π.toRepresentation.Equiv σ.toRepresentation)) (x y : G.carrier) :
    ∫ g, σ.character (x * g) * π.character (g⁻¹ * y) ∂μ = 0 := by
  simpa [character] using integral_ntr_mul_toHom_mul_ntr_toHom_inv_mul_eq_zero (μ := μ) h
    (σ.toHom x : Matrix (Fin σ.dim) (Fin σ.dim) ℂ) (π.toHom y)

variable (π) in
/-- **The convolution of a normalised character with itself**:
`⨍ χ_π(x g) χ_π(g⁻¹ y) dμ(g) = χ_π(x y) / (dim π)²` for every finite nonzero left-invariant
measure. -/
theorem average_character_mul_mul_character_inv_mul [IsFiniteMeasure μ] [NeZero μ]
    (x y : G.carrier) :
    ⨍ g, π.character (x * g) * π.character (g⁻¹ * y) ∂μ =
      π.character (x * y) / (π.dim : ℂ) ^ 2 := by
  simpa [character] using π.average_ntr_mul_toHom_mul_ntr_toHom_inv_mul (μ := μ)
    (π.toHom x : Matrix (Fin π.dim) (Fin π.dim) ℂ) (π.toHom y)

variable (π) in
/-- **The convolution of a normalised character with itself**, for a left-invariant probability
measure such as `haar G`: `∫ χ_π(x g) χ_π(g⁻¹ y) dμ(g) = χ_π(x y) / (dim π)²`. -/
theorem integral_character_mul_mul_character_inv_mul [IsProbabilityMeasure μ] (x y : G.carrier) :
    ∫ g, π.character (x * g) * π.character (g⁻¹ * y) ∂μ =
      π.character (x * y) / (π.dim : ℂ) ^ 2 := by
  rw [← average_eq_integral, average_character_mul_mul_character_inv_mul]

/-- **The characters of inequivalent representations against a translate**:
`∫ χ_σ(g x) conj χ_π(g) dμ(g) = 0` if `π` and `σ` are not equivalent, for every finite
left-invariant measure. -/
theorem integral_character_mul_mul_conj_eq_zero [IsFiniteMeasure μ]
    (h : IsEmpty (π.toRepresentation.Equiv σ.toRepresentation)) (x : G.carrier) :
    ∫ g, σ.character (g * x) * conj (π.character g) ∂μ = 0 := by
  simpa [← character_inv, character_mul_comm σ _ x] using
    integral_character_mul_mul_character_inv_mul_eq_zero (μ := μ) h x 1

variable (π) in
/-- **A normalised character against a translate**:
`⨍ χ_π(g x) conj χ_π(g) dμ(g) = χ_π(x) / (dim π)²` for every finite nonzero left-invariant
measure; for `x = 1` and a probability measure this is `Irrep.integral_character_mul_conj_self`. -/
theorem average_character_mul_mul_conj [IsFiniteMeasure μ] [NeZero μ] (x : G.carrier) :
    ⨍ g, π.character (g * x) * conj (π.character g) ∂μ = π.character x / (π.dim : ℂ) ^ 2 := by
  simpa [← character_inv, character_mul_comm π _ x] using
    π.average_character_mul_mul_character_inv_mul (μ := μ) x 1

variable (π) in
/-- **A normalised character against a translate**, for a left-invariant probability measure such
as `haar G`: `∫ χ_π(g x) conj χ_π(g) dμ(g) = χ_π(x) / (dim π)²`. -/
theorem integral_character_mul_mul_conj [IsProbabilityMeasure μ] (x : G.carrier) :
    ∫ g, π.character (g * x) * conj (π.character g) ∂μ = π.character x / (π.dim : ℂ) ^ 2 := by
  rw [← average_eq_integral, average_character_mul_mul_conj]

end Irrep

end WilsonLoop

end CoreLean
