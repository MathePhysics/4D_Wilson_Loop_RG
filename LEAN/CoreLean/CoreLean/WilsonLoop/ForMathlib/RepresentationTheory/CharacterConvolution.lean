module

public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.TraceHom
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.SchurOrthogonality

@[expose] public section

/-!
# Haar integrals of traces: the convolution of characters

Let `ρ`, `σ` be continuous irreducible representations of a compact group `G` on
finite-dimensional complex spaces `V`, `W`, and `μ` a finite nonzero left-invariant measure on `G`
(the Haar measure).  Averaging `σ g ∘ A ∘ ρ g⁻¹` gives `0` if `ρ` and `σ` are not equivalent and
`(Tr A / dim V) 1` if `σ = ρ` (`Representation.average_linHomCLM_eq_zero`,
`Representation.IsContinuous.average_linHomCLM_self`).  This file draws the consequences for the
means of traces in which the group element appears twice, the integrals by which a variable that
occurs twice in a product of representation matrices is integrated out:

* `⨍ Tr (B ρ(g) A ρ(g⁻¹)) dμ(g) = Tr A Tr B / dim V`, and `∫ Tr (B σ(g) A ρ(g⁻¹)) dμ(g) = 0` for
  inequivalent `ρ`, `σ`;
* `⨍ Tr (A ρ(g)) Tr (ρ(g⁻¹) B) dμ(g) = Tr (A B) / dim V`, and
  `∫ Tr (A σ(g)) Tr (ρ(g⁻¹) B) dμ(g) = 0` for inequivalent `ρ`, `σ`;

for all endomorphisms `A`, `B`.  For the characters (`A = ρ x`, `B = ρ y`) these are the
**convolution identities** `⨍ χ(x g y g⁻¹) dμ(g) = χ(x) χ(y) / dim V` and
`⨍ χ(x g) χ(g⁻¹ y) dμ(g) = χ(x y) / dim V`, the latter being `χ * χ = χ / dim V` for the
convolution of class functions, and `0` for the characters of inequivalent representations.

## Main statements

* `Representation.IsContinuous.average_trace_comp_eq_trace_comp_average`,
  `Representation.IsContinuous.average_trace_comp_comp_comp_inv`,
  `Representation.IsContinuous.integral_trace_comp_comp_comp_inv_eq_zero`: the traces of the
  conjugates.
* `Representation.trace_comp_mul_trace_comp`,
  `Representation.IsContinuous.average_trace_comp_mul_trace_comp_eq_trace`,
  `Representation.IsContinuous.average_trace_comp_mul_trace_comp`,
  `Representation.IsContinuous.integral_trace_comp_mul_trace_comp_eq_zero`: the products of
  traces.
* `Representation.IsContinuous.average_char_mul_mul_mul_inv`,
  `Representation.IsContinuous.average_char_mul_mul_char_inv_mul`,
  `Representation.IsContinuous.integral_char_mul_mul_char_inv_mul_eq_zero`: the characters.

## Implementation notes

* A product of two traces is one trace on the space of linear maps,
  `Tr (A σ(g)) Tr (ρ(g⁻¹) B) = Tr (X ↦ A σ(g) X ρ(g⁻¹) B)` (`LinearMap.trace_llcomp_comp_lcomp`),
  that is the trace of `X ↦ A X B` composed with Mathlib's `Representation.linHom ρ σ g`, or
  with its transport `Representation.linHomCLM ρ σ g` to the operators `V →L W`
  (`LinearMap.trace_conj'`); its mean is the trace of `X ↦ A X̄ B` on `V →L W` with the average
  `X̄` of `X` (`Representation.IsContinuous.average_trace_comp_mul_trace_comp_eq_trace`), and
  Schur's lemma evaluates it.  The means of linear functions of `g ↦ ρ g` are the functions of
  the average (`Representation.IsContinuous.map_average`).
* No unitarity is used: the inverse `ρ(g⁻¹)` appears instead of the adjoint `ρ(g)^*`.  For
  unitary representations `χ(g⁻¹) = conj χ(g)`, which gives the forms with complex conjugates.
* The relations which vanish are stated with the integral, for every finite measure; the others
  with the mean `⨍`, for every finite nonzero measure, which is the integral for a probability
  measure (`average_eq_integral`).
* Mathlib candidates, next to `Mathlib/RepresentationTheory/Character.lean`.

## References

* [WL] `def:loop-ensemble`(iii) (the characters of the irreducible unitary representations,
  integrated against the normalised Haar measure of the compact gauge group, after
  `eq:lattice-measure`).
-/

open MeasureTheory Module

namespace Representation

variable {G V W : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [CompactSpace G] [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : Representation ℂ G V} {σ : Representation ℂ G W} {μ : Measure G}

/-! ### The traces of the conjugates -/

section Conjugate

/-- **The mean of `Tr (B σ(g) A ρ(g⁻¹))`** is `Tr (B Ā)` for the average
`Ā = ⨍ σ g ∘ A ∘ ρ g⁻¹ dμ(g)`. -/
theorem IsContinuous.average_trace_comp_eq_trace_comp_average (hρ : ρ.IsContinuous)
    (hσ : σ.IsContinuous) (A : V →L[ℂ] W) (B : W →ₗ[ℂ] V) :
    ⨍ g, LinearMap.trace ℂ V (B ∘ₗ σ g ∘ₗ (A : V →ₗ[ℂ] W) ∘ₗ ρ g⁻¹) ∂μ =
      LinearMap.trace ℂ V (B ∘ₗ ((ρ.linHomCLM σ).average μ A : V →ₗ[ℂ] W)) :=
  ((hρ.linHomCLM hσ).map_average ((LinearMap.trace ℂ V ∘ₗ LinearMap.llcomp ℂ V W V B ∘ₗ
    ContinuousLinearMap.coeLM ℂ) ∘ₗ LinearMap.applyₗ A)).symm

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- **The traces of the conjugates by inequivalent representations average to zero**:
`∫ Tr (B σ(g) A ρ(g⁻¹)) dμ(g) = 0` for inequivalent irreducible continuous representations `ρ`,
`σ` of a compact group and every finite left-invariant measure. -/
theorem IsContinuous.integral_trace_comp_comp_comp_inv_eq_zero [IsFiniteMeasure μ] [IsIrreducible ρ]
    [IsIrreducible σ] (hρ : ρ.IsContinuous) (hσ : σ.IsContinuous) (h : IsEmpty (ρ.Equiv σ))
    (A : V →ₗ[ℂ] W) (B : W →ₗ[ℂ] V) :
    ∫ g, LinearMap.trace ℂ V (B ∘ₗ σ g ∘ₗ A ∘ₗ ρ g⁻¹) ∂μ = 0 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  rw [← measure_smul_average,
    ← LinearMap.coe_toContinuousLinearMap A, hρ.average_trace_comp_eq_trace_comp_average hσ,
    average_linHomCLM_eq_zero h]
  simp

/-- **The mean of the trace of a conjugate**: `⨍ Tr (B ρ(g) A ρ(g⁻¹)) dμ(g) = Tr A Tr B / dim V`
for an irreducible continuous representation `ρ` of a compact group and a finite nonzero
left-invariant measure. -/
theorem IsContinuous.average_trace_comp_comp_comp_inv [IsFiniteMeasure μ] [NeZero μ]
    [IsIrreducible ρ] (hρ : ρ.IsContinuous) (A B : V →ₗ[ℂ] V) :
    ⨍ g, LinearMap.trace ℂ V (B ∘ₗ ρ g ∘ₗ A ∘ₗ ρ g⁻¹) ∂μ =
      LinearMap.trace ℂ V A * LinearMap.trace ℂ V B / finrank ℂ V := by
  rw [← LinearMap.coe_toContinuousLinearMap A, hρ.average_trace_comp_eq_trace_comp_average hρ,
    hρ.average_linHomCLM_self]
  simp only [ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_one,
    LinearMap.comp_smul, Module.End.one_eq_id, LinearMap.comp_id, map_smul, smul_eq_mul]
  ring

end Conjugate

/-! ### The products of two traces -/

section Product

omit [TopologicalSpace G] [ContinuousInv G] [MeasurableSpace G] [OpensMeasurableSpace G]
  [CompactSpace G] in
/-- **A product of two traces is one trace** on the space of linear maps:
`Tr (A σ(g)) Tr (ρ(g⁻¹) B)` is the trace of `X ↦ A (σ(g) X ρ(g⁻¹)) B` on `V →ₗ W`, the
composition of `X ↦ A X B` with Mathlib's `linHom ρ σ g`. -/
theorem trace_comp_mul_trace_comp (A : W →ₗ[ℂ] W) (B : V →ₗ[ℂ] V) (g : G) :
    LinearMap.trace ℂ W (A ∘ₗ σ g) * LinearMap.trace ℂ V (ρ g⁻¹ ∘ₗ B) =
      LinearMap.trace ℂ (V →ₗ[ℂ] W)
        (LinearMap.llcomp ℂ V W W A ∘ₗ LinearMap.lcomp ℂ W B ∘ₗ linHom ρ σ g) := by
  rw [← LinearMap.trace_llcomp_comp_lcomp]
  rfl

/-- **The mean of a product of two traces** is a trace on the space of operators:
`⨍ Tr (A σ(g)) Tr (ρ(g⁻¹) B) dμ(g)` is the trace of `X ↦ A X̄ B` on `V →L W`, `X̄` being the
average of `σ g ∘ X ∘ ρ g⁻¹`. -/
theorem IsContinuous.average_trace_comp_mul_trace_comp_eq_trace (hρ : ρ.IsContinuous)
    (hσ : σ.IsContinuous) (A : W →L[ℂ] W) (B : V →L[ℂ] V) :
    ⨍ g, LinearMap.trace ℂ W (A ∘ₗ σ g) * LinearMap.trace ℂ V (ρ g⁻¹ ∘ₗ B) ∂μ =
      LinearMap.trace ℂ (V →L[ℂ] W)
        ((ContinuousLinearMap.compL ℂ V W W A ∘L (ContinuousLinearMap.compL ℂ V V W).flip B :
          (V →L[ℂ] W) →L[ℂ] V →L[ℂ] W) ∘ₗ (ρ.linHomCLM σ).average μ) := by
  set T : (V →L[ℂ] W) →L[ℂ] V →L[ℂ] W :=
    ContinuousLinearMap.compL ℂ V W W A ∘L (ContinuousLinearMap.compL ℂ V V W).flip B
  have key (g : G) : LinearMap.trace ℂ W (A ∘ₗ σ g) * LinearMap.trace ℂ V (ρ g⁻¹ ∘ₗ B) =
      LinearMap.trace ℂ (V →L[ℂ] W) ((T : (V →L[ℂ] W) →ₗ[ℂ] V →L[ℂ] W) ∘ₗ ρ.linHomCLM σ g) := by
    rw [trace_comp_mul_trace_comp, ← LinearMap.trace_conj' _ LinearMap.toContinuousLinearMap]
    rfl
  simp_rw [key]
  exact ((hρ.linHomCLM hσ).map_average (LinearMap.trace ℂ (V →L[ℂ] W) ∘ₗ
    LinearMap.mulLeft ℂ (T : (V →L[ℂ] W) →ₗ[ℂ] V →L[ℂ] W))).symm

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- **The products of the traces of inequivalent representations average to zero**:
`∫ Tr (A σ(g)) Tr (ρ(g⁻¹) B) dμ(g) = 0` for inequivalent irreducible continuous representations
`ρ`, `σ` of a compact group and every finite left-invariant measure. -/
theorem IsContinuous.integral_trace_comp_mul_trace_comp_eq_zero [IsFiniteMeasure μ]
    [IsIrreducible ρ] [IsIrreducible σ] (hρ : ρ.IsContinuous) (hσ : σ.IsContinuous)
    (h : IsEmpty (ρ.Equiv σ)) (A : W →ₗ[ℂ] W) (B : V →ₗ[ℂ] V) :
    ∫ g, LinearMap.trace ℂ W (A ∘ₗ σ g) * LinearMap.trace ℂ V (ρ g⁻¹ ∘ₗ B) ∂μ = 0 := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  have : NeZero μ := ⟨hμ⟩
  have h0 : (ρ.linHomCLM σ).average μ = 0 := LinearMap.ext (average_linHomCLM_eq_zero h)
  rw [← measure_smul_average, ← LinearMap.coe_toContinuousLinearMap A,
    ← LinearMap.coe_toContinuousLinearMap B, hρ.average_trace_comp_mul_trace_comp_eq_trace hσ, h0]
  simp

/-- **The mean of a product of two traces**: `⨍ Tr (A ρ(g)) Tr (ρ(g⁻¹) B) dμ(g) = Tr (A B) / dim V`
for an irreducible continuous representation `ρ` of a compact group and a finite nonzero
left-invariant measure. -/
theorem IsContinuous.average_trace_comp_mul_trace_comp [IsFiniteMeasure μ] [NeZero μ]
    [IsIrreducible ρ] (hρ : ρ.IsContinuous) (A B : V →ₗ[ℂ] V) :
    ⨍ g, LinearMap.trace ℂ V (A ∘ₗ ρ g) * LinearMap.trace ℂ V (ρ g⁻¹ ∘ₗ B) ∂μ =
      LinearMap.trace ℂ V (A ∘ₗ B) / finrank ℂ V := by
  rw [← LinearMap.coe_toContinuousLinearMap A, ← LinearMap.coe_toContinuousLinearMap B,
    hρ.average_trace_comp_mul_trace_comp_eq_trace hρ]
  set A' := LinearMap.toContinuousLinearMap A
  set B' := LinearMap.toContinuousLinearMap B
  have h : ((ContinuousLinearMap.compL ℂ V V V A' ∘L (ContinuousLinearMap.compL ℂ V V V).flip B' :
      (V →L[ℂ] V) →L[ℂ] V →L[ℂ] V) : (V →L[ℂ] V) →ₗ[ℂ] V →L[ℂ] V) ∘ₗ
        (ρ.linHomCLM ρ).average μ =
      ((finrank ℂ V : ℂ)⁻¹ • (LinearMap.trace ℂ V ∘ₗ ContinuousLinearMap.coeLM ℂ)).smulRight
        (A' ∘L B') := by
    ext X : 1
    simp [hρ.average_linHomCLM_self, div_eq_inv_mul, mul_smul, ContinuousLinearMap.one_def]
  rw [h, LinearMap.trace_smulRight]
  simp [div_eq_inv_mul]

end Product

/-! ### The convolution of characters -/

section Character

variable [MeasurableMul G] [μ.IsMulLeftInvariant]

/-- **`⨍ χ(x g y g⁻¹) dμ(g) = χ(x) χ(y) / dim V`** for the character of an irreducible continuous
representation of a compact group and a finite nonzero left-invariant measure. -/
theorem IsContinuous.average_char_mul_mul_mul_inv [IsFiniteMeasure μ] [NeZero μ]
    [IsIrreducible ρ] (hρ : ρ.IsContinuous) (x y : G) :
    ⨍ g, ρ.character (x * g * y * g⁻¹) ∂μ = ρ.character x * ρ.character y / finrank ℂ V := by
  simpa [character, Module.End.mul_eq_comp, LinearMap.comp_assoc, mul_comm] using
    hρ.average_trace_comp_comp_comp_inv (μ := μ) (ρ y) (ρ x)

/-- **The convolution of a character with itself**: `⨍ χ(x g) χ(g⁻¹ y) dμ(g) = χ(x y) / dim V`
for the character of an irreducible continuous representation of a compact group and a finite
nonzero left-invariant measure. -/
theorem IsContinuous.average_char_mul_mul_char_inv_mul [IsFiniteMeasure μ] [NeZero μ]
    [IsIrreducible ρ] (hρ : ρ.IsContinuous) (x y : G) :
    ⨍ g, ρ.character (x * g) * ρ.character (g⁻¹ * y) ∂μ = ρ.character (x * y) / finrank ℂ V := by
  simpa [character, Module.End.mul_eq_comp] using hρ.average_trace_comp_mul_trace_comp (ρ x) (ρ y)

/-- **The convolution of the characters of inequivalent representations vanishes**:
`∫ χ_σ(x g) χ_ρ(g⁻¹ y) dμ(g) = 0` for inequivalent irreducible continuous representations of a
compact group and every finite left-invariant measure. -/
theorem IsContinuous.integral_char_mul_mul_char_inv_mul_eq_zero [IsFiniteMeasure μ]
    [IsIrreducible ρ] [IsIrreducible σ] (hρ : ρ.IsContinuous) (hσ : σ.IsContinuous)
    (h : IsEmpty (ρ.Equiv σ)) (x y : G) :
    ∫ g, σ.character (x * g) * ρ.character (g⁻¹ * y) ∂μ = 0 := by
  simpa [character, Module.End.mul_eq_comp] using
    hρ.integral_trace_comp_mul_trace_comp_eq_zero hσ h (σ x) (ρ y)

end Character

end Representation
