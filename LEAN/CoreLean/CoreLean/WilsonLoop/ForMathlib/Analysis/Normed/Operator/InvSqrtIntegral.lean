module

public import CoreLean.SquareRootIntegral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.InverseOn
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# The inverse square root as an integral of resolvents

For a symmetric positive definite operator `A` on a Euclidean space,
`A^{-1/2} = π^{-1}∫_0^∞ x^{-1/2}(x + A)^{-1} dx`, by the spectral decomposition and
`π^{-1}∫_0^∞ x^{-1/2}(x + t)^{-1} dx = t^{-1/2}` for `t > 0` (upstream's `inv_sqrt_integral` in
`CoreLean/SquareRootIntegral.lean`).  Here `A` is symmetric and positive definite on the real
elements `W ∩ Fix R` of the range of a projection `R` (`ContinuousLinearMap.IsSymmPosDefOn`), the
resolvents are inverses of `x R + A` on a set `V ⊇ W ∩ Fix R` (`ContinuousLinearMap.IsInverseOn`),
and the integral is an inverse square root of `A` there (`ContinuousLinearMap.IsInvSqrtOn`).

In the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) this is the last step of the proof of
`lem:square-root-walks`: "at a quadruple at which `Γ` is symmetric and positive definite, its
spectrum lies in `(0, ∞)`, and `Γ^{-1/2} = π^{-1}∫_0^∞ x^{-1/2}(x + Γ)^{-1} dx`, by the spectral
decomposition".

## Main statements

* `Real.integral_Ioi_inv_pi_mul_rpow_mul_inv_add`:
  `π^{-1}∫_0^∞ x^{-1/2}(x + t)^{-1} dx = t^{-1/2}`.
* `ContinuousLinearMap.IsSymmPosDefOn.isInvSqrtOn_integral`: the integral of the resolvents
  against `π^{-1}x^{-1/2}` is an inverse square root.

## Implementation notes

The resolvents are given as a function `X` of `x`, which is integrable against `π^{-1}x^{-1/2}` on
`(0, ∞)` by hypothesis: on `W ∩ Fix R` the resolvents are determined and bounded by `x^{-1}` times
a constant for large `x`, but off `V` they are arbitrary, so that the integral of `X` is not
determined by the other hypotheses.

The proof is the spectral decomposition: `A` has an eigenbasis `vᵢ` of `W ∩ Fix R` orthonormal for
`re B`, with eigenvalues `tᵢ > 0` (`IsSymmPosDefOn.exists_isOrthonormalEigenbasisOn`); on it the
resolvents are `X(x) vᵢ = (x + tᵢ)^{-1} vᵢ` (`IsInverseOn.apply_eq_inv_add_smul`), so that the
integral maps `vᵢ` to `tᵢ^{-1/2} vᵢ` (`ContinuousLinearMap.integral_apply_eq_smul_of_ae`), and it is
the function `t ↦ t^{-1/2}` of `A` there (`IsOrthonormalEigenbasisOn.isSymmPosDefOn`,
`IsOrthonormalEigenbasisOn.eqOn_of_forall_apply_eq`).  `X = R X R` passes to the integral
(`ContinuousLinearMap.integral_comp_comp`).  Upstream's `CoreLean.SquareRootMatrix.inv_sqrt_matrix`
proves the same entrywise for a positive definite real matrix; the operator form here needs no
matrix of `A`.

The identity of numbers rests on upstream's `CoreLean.SquareRootIntegral.inv_sqrt_integral`
(`CoreLean/SquareRootIntegral.lean`), which this file imports: offered to Mathlib, this file has to
go with it.

The statements are over `𝕜 = ℝ` or `ℂ` (`RCLike`), with the real structure of `E` given
compatibly (`IsScalarTower ℝ 𝕜 E`) for the integrals; for `𝕜 = ℂ` it is the one of
`NormedSpace.complexToReal`.
-/

@[expose] public section

open MeasureTheory Set Real
open Function (fixedPoints)

/-- **`t^{-1/2} = π^{-1}∫_0^∞ x^{-1/2}(x + t)^{-1} dx`** for `t > 0`: upstream's
`CoreLean.SquareRootIntegral.inv_sqrt_integral` with the powers of `x` and `t` written as real
powers. -/
theorem Real.integral_Ioi_inv_pi_mul_rpow_mul_inv_add {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), π⁻¹ * x ^ (-(1 / 2) : ℝ) * (x + t)⁻¹ = t ^ (-(1 / 2) : ℝ) := by
  have h := CoreLean.SquareRootIntegral.inv_sqrt_integral ht
  rw [← integral_const_mul] at h
  rw [rpow_neg ht.le, ← sqrt_eq_rpow, inv_eq_one_div √t, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [rpow_neg (le_of_lt hx), ← sqrt_eq_rpow]
  field_simp

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [IsScalarTower ℝ 𝕜 E] {R : E →L[𝕜] E} {V W : Set E} {B : LinearMap.BilinForm 𝕜 E}

/-- **`A^{-1/2} = π^{-1}∫_0^∞ x^{-1/2}(x + A)^{-1} dx`** (Core, proof of `lem:square-root-walks`):
in finite dimension, for a form `B` whose real part is a scalar product on the elements of `W` fixed
by `R` (`IsRealFormOn`) and an operator `A` symmetric and positive definite there, if `X(x)` is an
inverse of `x R + A` on a set `V ⊇ W ∩ Fix R` for every `x > 0` and `π^{-1}x^{-1/2}X(x)` is
integrable on `(0, ∞)`, then `∫_0^∞ π^{-1}x^{-1/2}X(x) dx` is an inverse square root of `A` on
`W ∩ Fix R`.  Over `𝕜 = ℝ` or `ℂ`; the Core's case is `𝕜 = ℂ`. -/
theorem IsSymmPosDefOn.isInvSqrtOn_integral [FiniteDimensional 𝕜 E] (hB : IsRealFormOn R W B)
    {A : E →L[𝕜] E} (hA : IsSymmPosDefOn R W B A) (hWV : W ∩ fixedPoints R ⊆ V) {X : ℝ → E →L[𝕜] E}
    (hX : ∀ x ∈ Ioi (0 : ℝ), IsInverseOn R V ((x : 𝕜) • R + A) (X x))
    (hint : IntegrableOn (fun x : ℝ ↦ ((π⁻¹ * x ^ (-(1 / 2) : ℝ) : ℝ) : 𝕜) • X x) (Ioi 0)) :
    IsInvSqrtOn R W B A (∫ x in Ioi (0 : ℝ), ((π⁻¹ * x ^ (-(1 / 2) : ℝ) : ℝ) : 𝕜) • X x) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  set Y := ∫ x in Ioi (0 : ℝ), ((π⁻¹ * x ^ (-(1 / 2) : ℝ) : ℝ) : 𝕜) • X x
  obtain ⟨n, v, t, hv, ht⟩ := hA.exists_isOrthonormalEigenbasisOn hB
  -- `Y` on the eigenvectors of `A`: `Y (v i) = (t i)^{-1/2} • v i`
  have hY (i : Fin n) : Y (v i) = ((t i ^ (-(1 / 2) : ℝ) : ℝ) : 𝕜) • v i := by
    rw [integral_apply_eq_smul_of_ae hint (w := v i) (f := fun x ↦ ((π⁻¹ * x ^ (-(1 / 2) : ℝ) *
      (x + t i)⁻¹ : ℝ) : 𝕜)), integral_ofReal, Real.integral_Ioi_inv_pi_mul_rpow_mul_inv_add (ht i)]
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
    rw [smul_apply, (hX x hx).apply_eq_inv_add_smul ⟨hWV (hv.mem i), (hv.mem i).2⟩ (hv.apply_eq i)
      (add_pos (mem_Ioi.1 hx) (ht i)).ne', smul_smul, ← RCLike.ofReal_mul]
  refine ⟨?_, hv.isSymmPosDefOn hB hA.symm (f := fun s ↦ s ^ (-(1 / 2) : ℝ)) hY
    fun i ↦ rpow_pos_of_pos (ht i) _, fun μ hμ ↦ ?_⟩
  · -- `Y = R Y R`, since `X(x) = R X(x) R` for `x > 0`
    rw [← integral_comp_comp R hint R]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    simp only [comp_smul, smul_comp, ← (hX x hx).eq_compress]
  · -- `Y Y A = 1` on the eigenvectors of `A`, hence on `W ∩ Fix R`
    refine hv.eqOn_of_forall_apply_eq (T := Y ∘L Y ∘L A) (T' := .id 𝕜 E) (fun i ↦ ?_) hμ
    simp only [comp_apply, hv.apply_eq, map_smul, hY, smul_smul, id_apply]
    convert one_smul 𝕜 (v i)
    rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul, mul_assoc, ← rpow_add (ht i),
      ← RCLike.ofReal_one]
    norm_num [rpow_neg_one, (ht i).ne']

end ContinuousLinearMap
