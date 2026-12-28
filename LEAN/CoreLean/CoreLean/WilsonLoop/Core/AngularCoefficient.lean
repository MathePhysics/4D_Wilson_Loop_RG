module

public import CoreLean.WilsonLoop.Core.BubbleIntegrand
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.SphereMomentsBilinear
public import CoreLean.WilsonLoop.GaugeGroup.Killing

/-!
# The angular averages of the bubble integrand and the coefficient of the logarithm

By the Balaban supplement, `lem:infrared` (`eq:infrared-expansion`), the coefficient of
`ln(1/|ξ|)` of a lattice bubble in dimension `4` is `Σ(ξ) = (2π)⁻⁴ ∫_{S³} f₂(ω, ξ) dσ(ω)`, with the
part `f₂` of second order in `ξ` of the homogeneous integrand
(`CoreLean/WilsonLoop/Core/BubbleIntegrand.lean`).  The supplement's `lem:angular-coefficient`
computes it for the numerators of the Feynman functional `B_F`, by the moments of the sphere, and
finds the coefficient `c = 11κ/(48π²)` of the one-loop running.  This file formalises the steps
"Angular averages" and "Sum" of its proof, given the numerators of its step "Traces":

* the integral of `f₂(·, ξ)` over the unit sphere for every numerator, in any dimension `d`;
* the convective numerator `(2ℓ + ξ)_μ (2ℓ + ξ)_ν B_μν`, with `⟨f₂⟩ = -⅓ (|ξ|² δ - ξξ) B` in
  dimension `4` (`eq:convective-average`), and the magnetic numerator
  `8 (|ξ|² δ - ξξ) B`, for which `f₂ = N₂` on the sphere;
* `(2π)⁻⁴ |S³| = 1/(8π²)` and the sum `¼ [4 (-⅓) + 8] - ½ (-⅓) = 11/6`: for the vector bubble,
  with numerator `4 · conv + mag`, and the ghost bubble, with numerator `conv`,
  `κ (¼ Σ_{4 conv + mag} - ½ Σ_conv) = c (|ξ|² δ - ξξ) B` with `c = G.oneLoopCoefficient`, and
  the form `c ln(1/|ξ|²) · ½ (|ξ|² δ - ξξ) B` of `eq:angular-coefficient`.

The form `B_μν = ⟨b̄_μ, b_ν⟩` of a mode of the background is any continuous bilinear map
`B : E →L[ℝ] E →L[ℝ] V` with values in a real normed space (`V = ℂ` for the supplement; a matrix
`B_μν` gives one by `Matrix.toEuclideanBilin`), `δ_μν B_μν` is its trace
`ContinuousLinearMap.bilinTrace` with respect to the inner product, and
`(|ξ|² δ_μν - ξ_μ ξ_ν) B_μν` is `transverseForm B ξ ξ`.

## Main definitions

* `BubbleNumerator.convective B`, `BubbleNumerator.ofSnd M`, `BubbleNumerator.magnetic B`:
  the numerators of the step "Traces".
* `CoreLean.WilsonLoop.transverseForm B`: `(x, y) ↦ ⟪x, y⟫ tr B - B(x, y)`, the form
  `(|ξ|² δ_μν - ξ_μ ξ_ν) B_μν`.
* `BubbleNumerator.logCoefficient N ξ`: `Σ(ξ) = (2π)^{-d} ∫_{S^{d-1}} f₂(ω, ξ) dσ(ω)`, and
  `BubbleNumerator.logCoefficientₗ`: as a linear map in `N`.
* `CoreLean.WilsonLoop.feynmanLogCoefficient B ξ`: `¼ Σ_{4 conv + mag} - ½ Σ_conv`.

## Main statements

* `BubbleNumerator.integral_quadraticPart_toSphere`: `∫_S f₂ dσ` for every numerator.
* `BubbleNumerator.integral_convective_quadraticPart_toSphere`,
  `BubbleNumerator.average_convective_quadraticPart_toSphere_of_finrank_eq_four`:
  `eq:convective-average`.
* `BubbleNumerator.norm_logCoefficient_le`, `BubbleNumerator.isBigO_logCoefficient`:
  `Σ(ξ) = O(|ξ|²)`.
* `BubbleNumerator.logCoefficient_eq_inv_smul_average`: `Σ = (8π²)⁻¹ ⟨f₂⟩` in dimension `4`.
* `BubbleNumerator.logCoefficient_convective`, `BubbleNumerator.logCoefficient_magnetic`.
* `CoreLean.WilsonLoop.feynmanLogCoefficient_eq`: the sum `11/6`.
* `CoreLean.WilsonLoop.killingConstant_smul_feynmanLogCoefficient`,
  `CoreLean.WilsonLoop.log_smul_killingConstant_smul_feynmanLogCoefficient`: the coefficient
  `c = 11κ/(48π²)`, in the form of `eq:angular-coefficient`.

## Implementation notes

The factors: `Σ(ξ)` is the coefficient of `ln(1/|ξ|)` in `eq:infrared-expansion`; the supplement
writes the logarithmic part as `Σ(ξ) ln(1/|ξ|) = (16π²)⁻¹ ⟨f₂⟩ ln(1/|ξ|²)`, so that
`κ (¼ Σ_{4 conv + mag} - ½ Σ_conv) = c (|ξ|² δ - ξξ) B` is the coefficient of `ln(1/|ξ|)` and
`c · ½ (|ξ|² δ - ξξ) B` that of `ln(1/|ξ|²)`, as in `eq:angular-coefficient`.

Not formalised here, and owed:
* `lem:angular-coefficient` itself, the statement about `B_F` and the Wilson-action mode, and its
  steps "Expansion" (`log det` to second order, with `eq:chart-change`) and "Continuum vertices"
  (from `lem:naive-continuum`);
* the step "Traces", which derives the numerators from the vertices: (a) the ghost numerator
  `(2ℓ + ξ)_μ (2ℓ + ξ)_ν κ B_μν`, from `Tr(ad b̂_μ(-ξ) ad b̂_ν(ξ)) = κ B_μν` and
  `b̂(-ξ) = conj b̂(ξ)`; (b) the convective part of the vector field, four times the ghost one;
  (c) the vanishing of the mixed part; (d) `4 Σ |ξ_μ b̂_ν - ξ_ν b̂_μ|² = 8 (|ξ|² δ - ξξ) B`;
  `convective` and `magnetic` are definitions here;
* `lem:infrared`, which identifies `Σ(ξ)` as the coefficient of the logarithm of the lattice
  bubble.

The computation is a generalisation of `poleVec` and `poleSpin`
(`YM/Next/STATIONARY/OneLoop/Bubbles.lean`, `MomentumIntegral.lean` of OpenAI's Yang–Mills
release), which evaluate the same continuum one-loop integral in coordinates of `ℝ⁴`, in the
normalisation `slopeConstant = 11 casimir/(24π²) = 2c`.

## References

* Balaban supplement (`BALABAN_SUPPLEMENT.tex`), `lem:angular-coefficient` and its proof, steps
  "Traces", "Angular averages", "Sum"; `eq:convective-average`, `eq:angular-coefficient`;
  `lem:infrared`, `eq:infrared-expansion`.
-/

@[expose] public section

open Set Metric Filter MeasureTheory Measure Module Real
open scoped RealInnerProductSpace

noncomputable section

namespace CoreLean.WilsonLoop

variable {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup V]
  [NormedSpace ℝ V]

namespace BubbleNumerator

variable (N : BubbleNumerator E V)

/-! ### The integral of `f₂` over the sphere -/

/-- `f₂(·, ξ)` is continuous on the unit sphere. -/
theorem continuous_quadraticPart_sphere (ξ : E) :
    Continuous fun ω : sphere (0 : E) 1 ↦ N.quadraticPart ω ξ := by
  have hf : Continuous fun ω : sphere (0 : E) 1 ↦ ((ω : E), ξ) := by fun_prop
  have hg := N.continuousOn_quadraticPart.comp_continuous hf
    fun ω ↦ ne_zero_of_mem_unit_sphere ω
  exact hg

section Sphere

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E)
  [μ.IsAddHaarMeasure] [CompleteSpace V]

/-- **The integral of `f₂` over the unit sphere** (Supplement, `lem:angular-coefficient`, step
"Angular averages", in any dimension `d`): with the moments `⟨ω_μ ω_ν⟩ = δ_μν / d` and
`⟨ω_μ ω_ν ω_ϱ ω_σ⟩ = (δδ + δδ + δδ) / (d (d + 2))`,
`∫_S f₂(ω, ξ) dσ = |S| (n₂(ξ, ξ) - (2/d) n₁(ξ, ξ) + 8/(d (d + 2)) n₀(ξ, ξ)
  - (d - 2)/(d (d + 2)) |ξ|² tr n₀)`. -/
theorem integral_quadraticPart_toSphere (ξ : E) :
    ∫ ω, N.quadraticPart ω ξ ∂μ.toSphere =
      μ.toSphere.real univ • (N.n₂ ξ ξ - (2 / finrank ℝ E : ℝ) • N.n₁ ξ ξ +
        (8 / (finrank ℝ E * (finrank ℝ E + 2)) : ℝ) • N.n₀ ξ ξ -
        ((finrank ℝ E - 2) / (finrank ℝ E * (finrank ℝ E + 2)) * ‖ξ‖ ^ 2 : ℝ) •
          N.n₀.bilinTrace) := by
  rcases (finrank ℝ E).eq_zero_or_pos with h0 | hpos
  · simp [(toSphere_eq_zero_iff_finrank μ).2 h0]
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by positivity
  have hd2 : (finrank ℝ E : ℝ) + 2 ≠ 0 := by positivity
  have h (ω : sphere (0 : E) 1) : N.quadraticPart ω ξ = N.n₂ ξ ξ -
      (2 : ℝ) • (⟪ξ, (ω : E)⟫ • N.n₁.flip ξ ω) - ‖ξ‖ ^ 2 • N.n₀ ω ω +
      (4 : ℝ) • ((⟪ξ, (ω : E)⟫ * ⟪ξ, (ω : E)⟫) • N.n₀ ω ω) := by
    rw [quadraticPart_of_norm_eq_one _ (mem_sphere_zero_iff_norm.1 ω.2), real_inner_comm]
    simp only [ContinuousLinearMap.flip_apply, smul_smul]
    module
  simp_rw [h]
  rw [integral_add (Continuous.integrable_toSphere μ (by fun_prop))
      (Continuous.integrable_toSphere μ (by fun_prop)),
    integral_sub (Continuous.integrable_toSphere μ (by fun_prop))
      (Continuous.integrable_toSphere μ (by fun_prop)),
    integral_sub (Continuous.integrable_toSphere μ (by fun_prop))
      (Continuous.integrable_toSphere μ (by fun_prop)),
    integral_const, integral_smul, integral_smul, integral_smul,
    integral_inner_smul_apply_toSphere, integral_apply_apply_toSphere,
    integral_inner_mul_inner_smul_apply_apply_toSphere]
  simp only [ContinuousLinearMap.flip_apply, real_inner_self_eq_norm_sq]
  match_scalars <;> field_simp <;> ring

end Sphere

/-! ### The numerators of `lem:angular-coefficient` -/

/-- **The convective numerator** `N₂(ℓ, ξ) = (2ℓ + ξ)_μ (2ℓ + ξ)_ν B_μν` of the ghost bubble
(Supplement, `lem:angular-coefficient`, step "Traces"; four times it for the convective part of
the vector field): `n₀ = 4B`, `n₁ = 2(B + Bᵀ)`, `n₂ = B`. -/
def convective (B : E →L[ℝ] E →L[ℝ] V) : BubbleNumerator E V where
  n₀ := (4 : ℝ) • B
  n₁ := (2 : ℝ) • (B + B.flip)
  n₂ := B

theorem convective_apply (B : E →L[ℝ] E →L[ℝ] V) (ℓ ξ : E) :
    convective B ℓ ξ = B ((2 : ℝ) • ℓ + ξ) ((2 : ℝ) • ℓ + ξ) := by
  simp only [convective, apply_eq, map_add, map_smul, add_apply, smul_apply,
    ContinuousLinearMap.flip_apply]
  module

/-- **A numerator which depends on `ξ` only**, `N₂(ℓ, ξ) = M(ξ, ξ)`, like the magnetic numerator
of `lem:angular-coefficient`: `n₀ = n₁ = 0`, `n₂ = M`. -/
def ofSnd (M : E →L[ℝ] E →L[ℝ] V) : BubbleNumerator E V where
  n₀ := 0
  n₁ := 0
  n₂ := M

@[simp]
theorem ofSnd_apply (M : E →L[ℝ] E →L[ℝ] V) (ℓ ξ : E) : ofSnd M ℓ ξ = M ξ ξ := by
  simp [ofSnd, apply_eq]

/-- For a numerator which depends on `ξ` only, `f₂(ℓ, ξ) = M(ξ, ξ) / |ℓ|⁴`; on the unit sphere
`f₂ = N₂` (Supplement, `lem:angular-coefficient`, step "Angular averages"). -/
theorem quadraticPart_ofSnd (M : E →L[ℝ] E →L[ℝ] V) (ℓ ξ : E) :
    (ofSnd M).quadraticPart ℓ ξ = (‖ℓ‖ ^ 4)⁻¹ • M ξ ξ := by
  simp [quadraticPart, ofSnd]

end BubbleNumerator

variable [FiniteDimensional ℝ E]

/-- **The transverse form** `(|ξ|² δ_μν - ξ_μ ξ_ν) B_μν` of a bilinear map `B` (Supplement,
`lem:angular-coefficient`): `(x, y) ↦ ⟪x, y⟫ tr B - B(x, y)`, the trace `tr B = δ_μν B_μν` being
`ContinuousLinearMap.bilinTrace`. -/
def transverseForm (B : E →L[ℝ] E →L[ℝ] V) : E →L[ℝ] E →L[ℝ] V :=
  ((ContinuousLinearMap.smulRightL ℝ E V).flip B.bilinTrace).comp
    (show E →L[ℝ] E →L[ℝ] ℝ from innerSL ℝ) - B

@[simp]
theorem transverseForm_apply (B : E →L[ℝ] E →L[ℝ] V) (x y : E) :
    transverseForm B x y = ⟪x, y⟫ • B.bilinTrace - B x y := by
  simp only [transverseForm, _root_.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, sub_left_inj]
  rfl

/-- `(|ξ|² δ_μν - ξ_μ ξ_ν) B_μν = |ξ|² tr B - B(ξ, ξ)`. -/
theorem transverseForm_apply_self (B : E →L[ℝ] E →L[ℝ] V) (x : E) :
    transverseForm B x x = ‖x‖ ^ 2 • B.bilinTrace - B x x := by
  rw [transverseForm_apply, real_inner_self_eq_norm_sq]

/-- **The transverse form in coordinates**: for a matrix `M_μν`,
`(⟪x, y⟫ δ_μν - x_μ y_ν) M_μν = ⟪x, y⟫ ∑_μ M_μμ - ∑_μν x_μ y_ν M_μν`. -/
theorem transverseForm_toEuclideanBilin_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι V)
    (x y : EuclideanSpace ℝ ι) :
    transverseForm M.toEuclideanBilin x y =
      ⟪x, y⟫ • M.trace - ∑ μ, ∑ ν, (x μ * y ν) • M μ ν := by
  rw [transverseForm_apply, Matrix.bilinTrace_toEuclideanBilin, Matrix.toEuclideanBilin_apply]

namespace BubbleNumerator

/-- **The magnetic numerator** `8 (|ξ|² δ_μν - ξ_μ ξ_ν) B_μν` of the vector bubble (Supplement,
`lem:angular-coefficient`, step "Traces", where it is computed as
`4 Σ_μν |ξ_μ b̂_ν - ξ_ν b̂_μ|²` for `B_μν = ⟨b̄_μ, b_ν⟩`). -/
def magnetic (B : E →L[ℝ] E →L[ℝ] V) : BubbleNumerator E V :=
  ofSnd ((8 : ℝ) • transverseForm B)

theorem magnetic_apply (B : E →L[ℝ] E →L[ℝ] V) (ℓ ξ : E) :
    magnetic B ℓ ξ = (8 : ℝ) • transverseForm B ξ ξ := by
  simp [magnetic]

/-! ### The angular averages of the numerators -/

section Sphere

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] [CompleteSpace V]

/-- **The integral of `f₂` of a numerator which depends on `ξ` only**: `∫_S f₂ dσ = |S| M(ξ, ξ)`
(Supplement, `lem:angular-coefficient`: "`f₂ = N₂` on `S³`"). -/
theorem integral_ofSnd_quadraticPart_toSphere (M : E →L[ℝ] E →L[ℝ] V) (ξ : E) :
    ∫ ω, (ofSnd M).quadraticPart ω ξ ∂μ.toSphere = μ.toSphere.real univ • M ξ ξ := by
  simp [integral_quadraticPart_toSphere, ofSnd]

/-- **The integral of `f₂` of the convective numerator** `(2ℓ + ξ)_μ (2ℓ + ξ)_ν B_μν` in dimension
`d`: `∫_S f₂ dσ = |S| ((d² - 6d + 16)/(d (d + 2)) B(ξ, ξ) - 4 (d - 2)/(d (d + 2)) |ξ|² tr B)`. -/
theorem integral_convective_quadraticPart_toSphere (B : E →L[ℝ] E →L[ℝ] V) (ξ : E) :
    ∫ ω, (convective B).quadraticPart ω ξ ∂μ.toSphere =
      μ.toSphere.real univ •
        (((finrank ℝ E ^ 2 - 6 * finrank ℝ E + 16) / (finrank ℝ E * (finrank ℝ E + 2)) : ℝ) •
            B ξ ξ -
          (4 * (finrank ℝ E - 2) / (finrank ℝ E * (finrank ℝ E + 2)) * ‖ξ‖ ^ 2 : ℝ) •
            B.bilinTrace) := by
  rw [integral_quadraticPart_toSphere]
  rcases (finrank ℝ E).eq_zero_or_pos with h0 | hpos
  · simp [toSphere_real_apply_univ, h0]
  have hd : (finrank ℝ E : ℝ) ≠ 0 := by positivity
  have hd2 : (finrank ℝ E : ℝ) + 2 ≠ 0 := by positivity
  simp only [convective, smul_apply, add_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.bilinTrace_smul]
  match_scalars <;> field_simp
  ring

/-- **Supplement `eq:convective-average`**, as an integral: in dimension `4`,
`∫_{S³} f₂ dσ = -⅓ |S³| (|ξ|² δ_μν - ξ_μ ξ_ν) B_μν` for the convective numerator. -/
theorem integral_convective_quadraticPart_toSphere_of_finrank_eq_four (hE : finrank ℝ E = 4)
    (B : E →L[ℝ] E →L[ℝ] V) (ξ : E) :
    ∫ ω, (convective B).quadraticPart ω ξ ∂μ.toSphere =
      μ.toSphere.real univ • (-(3 : ℝ)⁻¹ • transverseForm B ξ ξ) := by
  rw [integral_convective_quadraticPart_toSphere, hE, transverseForm_apply_self]
  congr 1
  match_scalars <;> norm_num

/-- **Supplement `eq:convective-average`**: in dimension `4` the average over `S³` of `f₂` of the
convective numerator `(2ℓ + ξ)_μ (2ℓ + ξ)_ν B_μν` is `⟨f₂⟩ = -⅓ (|ξ|² δ_μν - ξ_μ ξ_ν) B_μν`. -/
theorem average_convective_quadraticPart_toSphere_of_finrank_eq_four (hE : finrank ℝ E = 4)
    (B : E →L[ℝ] E →L[ℝ] V) (ξ : E) :
    ⨍ ω, (convective B).quadraticPart ω ξ ∂μ.toSphere = -(3 : ℝ)⁻¹ • transverseForm B ξ ξ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [average_eq, integral_convective_quadraticPart_toSphere_of_finrank_eq_four μ hE, smul_smul,
    inv_mul_cancel₀ μ.toSphere_real_univ_ne_zero, one_smul]

end Sphere

/-! ### The coefficient of the logarithm -/

variable [MeasurableSpace E] [BorelSpace E] (N M : BubbleNumerator E V)

/-- **The coefficient `Σ(ξ)` of the logarithm** of a bubble (Supplement `eq:infrared-expansion`):
`Σ(ξ) = (2π)^{-d} ∫_{S^{d-1}} f₂(ω, ξ) dσ(ω)`, with the surface measure `σ` of the unit sphere and
the normalisation `(2π)^{-d}` of `d^dℓ / (2π)^d`.  In dimension `d = 4`, where `f₂(·, ξ)` is
homogeneous of degree `-4 = -d`, `lem:infrared` states that it is the coefficient of `ln(1/|ξ|)`
in the lattice bubble, `I(ξ) = I(0) + Σ(ξ) ln(1/|ξ|) + O(|ξ|²)`; that identification is not
formalised.  For `d ≠ 4` the formula is not the coefficient of a logarithm. -/
def logCoefficient (N : BubbleNumerator E V) (ξ : E) : V :=
  ((2 * π) ^ finrank ℝ E)⁻¹ • ∫ ω, N.quadraticPart ω ξ ∂(volume : Measure E).toSphere

variable (E V) in
/-- **`Σ(ξ)` is linear in the numerator**, as a linear map. -/
def logCoefficientₗ (ξ : E) : BubbleNumerator E V →ₗ[ℝ] V where
  toFun N := N.logCoefficient ξ
  map_add' N M := by
    simp only [logCoefficient, quadraticPart_add]
    rw [integral_add ((N.continuous_quadraticPart_sphere ξ).integrable_toSphere _)
      ((M.continuous_quadraticPart_sphere ξ).integrable_toSphere _), smul_add]
  map_smul' r N := by
    simp only [logCoefficient, quadraticPart_smul, integral_smul, RingHom.id_apply, smul_comm r]

@[simp]
theorem logCoefficientₗ_apply (ξ : E) : logCoefficientₗ E V ξ N = N.logCoefficient ξ :=
  rfl

@[simp]
theorem logCoefficient_zero (ξ : E) : (0 : BubbleNumerator E V).logCoefficient ξ = 0 :=
  map_zero (logCoefficientₗ E V ξ)

@[simp]
theorem logCoefficient_add (ξ : E) :
    (N + M).logCoefficient ξ = N.logCoefficient ξ + M.logCoefficient ξ :=
  map_add (logCoefficientₗ E V ξ) N M

@[simp]
theorem logCoefficient_smul (r : ℝ) (ξ : E) :
    (r • N).logCoefficient ξ = r • N.logCoefficient ξ :=
  map_smul (logCoefficientₗ E V ξ) r N

@[simp]
theorem logCoefficient_neg (ξ : E) : (-N).logCoefficient ξ = -N.logCoefficient ξ :=
  map_neg (logCoefficientₗ E V ξ) N

@[simp]
theorem logCoefficient_sub (ξ : E) :
    (N - M).logCoefficient ξ = N.logCoefficient ξ - M.logCoefficient ξ :=
  map_sub (logCoefficientₗ E V ξ) N M

theorem logCoefficient_sum {ι : Type*} (s : Finset ι) (N : ι → BubbleNumerator E V) (ξ : E) :
    (∑ i ∈ s, N i).logCoefficient ξ = ∑ i ∈ s, (N i).logCoefficient ξ :=
  map_sum (logCoefficientₗ E V ξ) N s

/-- **`Σ` depends only on the function `N₂`**, not on its splitting. -/
theorem logCoefficient_congr {N M : BubbleNumerator E V} (h : ∀ ℓ ξ, N ℓ ξ = M ℓ ξ) :
    N.logCoefficient = M.logCoefficient := by
  ext ξ
  rw [logCoefficient, logCoefficient, quadraticPart_congr h]

/-- `Σ(0) = 0`. -/
@[simp]
theorem logCoefficient_zero_right : N.logCoefficient 0 = 0 := by
  simp [logCoefficient, quadraticPart]

/-- **`Σ(ξ) = O(|ξ|²)`** (Supplement, proof of `lem:infrared`):
`|Σ(ξ)| ≤ (2π)^{-d} σ(S) (5 ‖n₀‖ + 2 ‖n₁‖ + ‖n₂‖) |ξ|²`, from the bound of `f₂` on the unit
sphere (`BubbleNumerator.norm_quadraticPart_le`). -/
theorem norm_logCoefficient_le (ξ : E) :
    ‖N.logCoefficient ξ‖ ≤ ((2 * π) ^ finrank ℝ E)⁻¹ *
      ((volume : Measure E).toSphere.real univ *
        ((5 * ‖N.n₀‖ + 2 * ‖N.n₁‖ + ‖N.n₂‖) * ‖ξ‖ ^ 2)) := by
  rw [logCoefficient, norm_smul, norm_inv, Real.norm_of_nonneg (by positivity)]
  gcongr
  refine (norm_integral_le_of_norm_le_const (.of_forall fun ω ↦ ?_)).trans_eq (mul_comm _ _)
  refine (N.norm_quadraticPart_le ω ξ).trans_eq ?_
  rw [norm_eq_of_mem_sphere ω, one_pow, div_one]

/-- **`Σ(ξ) = O(|ξ|²)`** along every filter (`BubbleNumerator.norm_logCoefficient_le`). -/
theorem isBigO_logCoefficient (l : Filter E) : N.logCoefficient =O[l] fun ξ ↦ ‖ξ‖ ^ 2 :=
  .of_bound _ <| .of_forall fun ξ ↦ (N.norm_logCoefficient_le ξ).trans_eq <| by
    rw [norm_pow, norm_norm, mul_assoc, mul_assoc]

/-- **`Σ(ξ) = (8π²)⁻¹ ⟨f₂(·, ξ)⟩` in dimension `4`** (Supplement, `lem:angular-coefficient`, step
"Angular averages": `(2π)^{-4} |S³| = 1/(8π²)`), with the average `⟨·⟩` over `S³`. -/
theorem logCoefficient_eq_inv_smul_average (hE : finrank ℝ E = 4) (ξ : E) :
    N.logCoefficient ξ =
      (8 * π ^ 2)⁻¹ • ⨍ ω, N.quadraticPart ω ξ ∂(volume : Measure E).toSphere := by
  rw [logCoefficient, average_eq,
    InnerProductSpace.volume_toSphere_real_univ_of_finrank_eq_four hE, hE, smul_smul]
  congr 1
  field_simp
  ring

variable [CompleteSpace V]

/-- **`Σ` of the convective numerator** in dimension `4`:
`Σ(ξ) = -(24π²)⁻¹ (|ξ|² δ_μν - ξ_μ ξ_ν) B_μν`. -/
theorem logCoefficient_convective (hE : finrank ℝ E = 4) (B : E →L[ℝ] E →L[ℝ] V) (ξ : E) :
    (convective B).logCoefficient ξ = -(24 * π ^ 2)⁻¹ • transverseForm B ξ ξ := by
  rw [logCoefficient, integral_convective_quadraticPart_toSphere_of_finrank_eq_four _ hE,
    InnerProductSpace.volume_toSphere_real_univ_of_finrank_eq_four hE, hE, smul_smul, smul_smul]
  congr 1
  field_simp
  ring

/-- **`Σ` of the magnetic numerator** `8 (|ξ|² δ_μν - ξ_μ ξ_ν) B_μν` in dimension `4`:
`Σ(ξ) = (π²)⁻¹ (|ξ|² δ_μν - ξ_μ ξ_ν) B_μν`. -/
theorem logCoefficient_magnetic (hE : finrank ℝ E = 4) (B : E →L[ℝ] E →L[ℝ] V) (ξ : E) :
    (magnetic B).logCoefficient ξ = (π ^ 2)⁻¹ • transverseForm B ξ ξ := by
  rw [logCoefficient, magnetic, integral_ofSnd_quadraticPart_toSphere,
    InnerProductSpace.volume_toSphere_real_univ_of_finrank_eq_four hE, hE, smul_apply, smul_apply,
    smul_smul, smul_smul]
  congr 1
  field_simp
  ring

end BubbleNumerator

open BubbleNumerator

variable [MeasurableSpace E] [BorelSpace E]

/-- **The combination of the step "Sum"** of the proof of `lem:angular-coefficient`, in units of
`κ |Λ|⁻¹`, for the form `B` of a mode of the background, given the numerators of the step
"Traces" (not formalised): the vector field contributes `¼ Tr(G V¹_v G V¹_v)`, a bubble with the
numerator `4 · conv + mag` (four times the convective numerator and the magnetic one), and the
ghost `-½ Tr(G V¹_gh G V¹_gh)`, a bubble with the convective numerator, so that the combination
of the coefficients `Σ` is `¼ Σ_{4 conv + mag} - ½ Σ_conv`.  By `lem:infrared` and the steps
"Expansion" and "Traces" (not formalised) it is the coefficient of `ln(1/|ξ|)` in the second order
of `B_F` in the mode. -/
def feynmanLogCoefficient (B : E →L[ℝ] E →L[ℝ] V) (ξ : E) : V :=
  (4 : ℝ)⁻¹ • ((4 : ℝ) • convective B + magnetic B).logCoefficient ξ -
    (2 : ℝ)⁻¹ • (convective B).logCoefficient ξ

/-- The combination of the step "Sum" as a combination of the coefficients `Σ`:
`¼ (4 Σ_conv + Σ_mag) - ½ Σ_conv`, by the linearity of `Σ` in the numerator. -/
theorem feynmanLogCoefficient_eq_sum (B : E →L[ℝ] E →L[ℝ] V) (ξ : E) :
    feynmanLogCoefficient B ξ =
      (4 : ℝ)⁻¹ • ((4 : ℝ) • (convective B).logCoefficient ξ + (magnetic B).logCoefficient ξ) -
        (2 : ℝ)⁻¹ • (convective B).logCoefficient ξ := by
  rw [feynmanLogCoefficient, logCoefficient_add, logCoefficient_smul]

variable [CompleteSpace V]

/-- **The sum `¼ [4 (-⅓) + 8] - ½ (-⅓) = 11/6`** (Supplement, `lem:angular-coefficient`, step
"Sum"): in dimension `4`, `¼ Σ_{4 conv + mag} - ½ Σ_conv = 11/(48π²) (|ξ|² δ - ξξ) B`, that is
`11/6` in units of `(8π²)⁻¹ (|ξ|² δ - ξξ) B`. -/
theorem feynmanLogCoefficient_eq (hE : finrank ℝ E = 4) (B : E →L[ℝ] E →L[ℝ] V) (ξ : E) :
    feynmanLogCoefficient B ξ = (11 / (48 * π ^ 2)) • transverseForm B ξ ξ := by
  rw [feynmanLogCoefficient_eq_sum, logCoefficient_convective hE, logCoefficient_magnetic hE]
  match_scalars
  ring

/-- **The coefficient `c = 11κ/(48π²)` of the logarithm** (Supplement, `lem:angular-coefficient`,
step "Sum"): for a compact gauge group `G`, with the constant `κ` of its Killing form
(`GaugeGroup.killingConstant`), `κ (¼ Σ_{4 conv + mag} - ½ Σ_conv) = c (|ξ|² δ - ξξ) B`, with
`c = G.oneLoopCoefficient`. -/
theorem killingConstant_smul_feynmanLogCoefficient {n : ℕ} (G : GaugeGroup n)
    [CompactSpace G.carrier] (hG : G.LieInput) (hE : finrank ℝ E = 4) (B : E →L[ℝ] E →L[ℝ] V)
    (ξ : E) :
    GaugeGroup.killingConstant hG • feynmanLogCoefficient B ξ =
      G.oneLoopCoefficient • transverseForm B ξ ξ := by
  rw [feynmanLogCoefficient_eq hE, smul_smul, G.oneLoopCoefficient_eq hG]
  congr 1
  ring

/-- **The form of `eq:angular-coefficient`** (Supplement, `lem:angular-coefficient`, step "Sum"):
`κ (¼ Σ_{4 conv + mag} - ½ Σ_conv) ln(1/|ξ|) = c ln(1/|ξ|²) · ½ (|ξ|² δ_μν - ξ_μ ξ_ν) B_μν`, by
`ln(1/|ξ|) = ½ ln(1/|ξ|²)`.  That this is the logarithmic part of the second order of `B_F` in
the mode rests on `lem:infrared` and the steps "Expansion" and "Traces", not formalised. -/
theorem log_smul_killingConstant_smul_feynmanLogCoefficient {n : ℕ} (G : GaugeGroup n)
    [CompactSpace G.carrier] (hG : G.LieInput) (hE : finrank ℝ E = 4) (B : E →L[ℝ] E →L[ℝ] V)
    (ξ : E) :
    Real.log (1 / ‖ξ‖) • (GaugeGroup.killingConstant hG • feynmanLogCoefficient B ξ) =
      (G.oneLoopCoefficient * Real.log (1 / ‖ξ‖ ^ 2)) • ((2 : ℝ)⁻¹ • transverseForm B ξ ξ) := by
  rw [killingConstant_smul_feynmanLogCoefficient G hG hE, ← one_div_pow, Real.log_pow, smul_smul,
    smul_smul]
  congr 1
  push_cast
  ring

end CoreLean.WilsonLoop
