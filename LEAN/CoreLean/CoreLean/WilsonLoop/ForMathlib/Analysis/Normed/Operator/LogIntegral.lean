module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Operator.InverseOn
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# The logarithm as an integral of resolvents

For a symmetric positive definite operator `A` on a Euclidean space and a number `γ > 0`,
`log(A/γ) = -∫_0^γ (x + A)^{-1} dx - ∫_γ^∞ ((x + A)^{-1} - x^{-1}) dx`, by the spectral
decomposition and the identity of numbers (Core, `eq:logarithm-resolvent`)
`log(t/γ) = -∫_0^γ (x + t)^{-1} dx - ∫_γ^∞ ((x + t)^{-1} - x^{-1}) dx` for `t > 0`: the first
integral is `log((γ + t)/t)`, the second `-log((γ + t)/γ)`.  On `[γ, ∞)` the identity is
subtracted from the resolvent so that the integrand decreases like `x^{-2}`.

Here, as for the inverse square root (`InvSqrtIntegral.lean`), `A` is symmetric and positive
definite on the real elements `W ∩ Fix R` of the range of a projection `R`
(`ContinuousLinearMap.IsSymmPosDefOn`), the resolvents are inverses of `x R + A` on a set
`V ⊇ W ∩ Fix R` (`ContinuousLinearMap.IsInverseOn`), the identity is `R`, and the integral is a
logarithm of `A/γ` there (`ContinuousLinearMap.IsLogOn`).

In the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) this is the last step of the proof of
`lem:logarithm-walks`: "at a quadruple at which `Γ` is symmetric and positive definite, its
spectrum lies in `(0, ∞)`, and by the spectral decomposition and `eq:logarithm-resolvent` with
`γ = γ_r`, `log(Γ/γ_r) = -∫_0^{γ_r}(x + Γ)^{-1} dx - ∫_{γ_r}^∞((x + Γ)^{-1} - x^{-1}I) dx`".

## Main statements

* `Real.log_div_eq_neg_integral_sub_integral`: the identity of numbers `eq:logarithm-resolvent`,
  from `Real.integral_Ioc_inv_add` and `Real.integral_Ioi_inv_add_sub_inv`.
* `ContinuousLinearMap.IsSymmPosDefOn.isLogOn_of_forall_apply_eq_smul`: an operator which acts on
  the eigenvectors of `A` by `log(t/γ)` is a logarithm of `A/γ`.
* `ContinuousLinearMap.IsSymmPosDefOn.isLogOn_integral`: the integral of the resolvents is a
  logarithm.

## Implementation notes

The resolvents are given as a function `X` of `x`, integrable on `(0, γ]`, and less `x^{-1}R`
integrable on `(γ, ∞)`, by hypothesis, as in `IsSymmPosDefOn.isInvSqrtOn_integral`: off `V` they
are arbitrary, so that their integrals are not determined by the other hypotheses.  No
idempotence of `R` is assumed: the integrability of `X(x) - x^{-1}R` on `(γ, ∞)` with
`X(x) = R X(x) R` forces `R^3 = R`
(`ContinuousLinearMap.comp_comp_eq_of_integrableOn_sub_inv_smul`), which is what `X = R X R` needs
to pass to the integral.

The proof is the one of `IsSymmPosDefOn.isInvSqrtOn_integral`, with another function of the
eigenvalues: `A` has an eigenbasis `vᵢ` of `W ∩ Fix R` orthonormal for `re B`, with eigenvalues
`tᵢ > 0` (`IsSymmPosDefOn.exists_isOrthonormalEigenbasisOn`); on it `X(x)vᵢ = (x + tᵢ)^{-1}vᵢ`
(`IsInverseOn.apply_eq_inv_add_smul`), so that the integral maps `vᵢ` to `log(tᵢ/γ)vᵢ`
(`eq:logarithm-resolvent`); it is then the function `t ↦ log(t/γ)` of `A` on `W ∩ Fix R`
(`IsOrthonormalEigenbasisOn.mapsTo_of_apply_eq_smul`,
`IsOrthonormalEigenbasisOn.apply_apply_eq_of_apply_eq_smul`), and its exponential is `γ^{-1}A`
there, both agreeing on the eigenbasis (`IsOrthonormalEigenbasisOn.eqOn_of_forall_apply_eq`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open Function (fixedPoints)

/-! ### The identity of numbers -/

namespace Real

/-- **`∫_0^γ (x + t)^{-1} dx = log((γ + t)/t)`** for `γ ≥ 0` and `t > 0`. -/
theorem integral_Ioc_inv_add {γ t : ℝ} (hγ : 0 ≤ γ) (ht : 0 < t) :
    ∫ x in Ioc 0 γ, (x + t)⁻¹ = log ((γ + t) / t) := by
  rw [← intervalIntegral.integral_of_le hγ,
    intervalIntegral.integral_comp_add_right (fun x ↦ x⁻¹), zero_add,
    integral_inv_of_pos ht (by linarith)]

/-- **`∫_γ^∞ ((x + t)^{-1} - x^{-1}) dx = log(γ/(γ + t))`** for `γ > 0` and `t ≥ 0`: the
integrand is `≤ 0`, with the antiderivative `log(x + t) - log x`, which tends to `0`.  After the
substitution `x = γ + λ` and a change of sign, this is upstream's
`CoreLean.DetResolvent.log_ratio_integral`
(`∫_0^∞ (γ' - λ₀)/((λ₀ + λ)(γ' + λ)) dλ = log(γ'/λ₀)`, with `λ₀ = γ` and `γ' = γ + t`): the same
identity in another form. -/
theorem integral_Ioi_inv_add_sub_inv {γ t : ℝ} (hγ : 0 < γ) (ht : 0 ≤ t) :
    ∫ x in Ioi γ, ((x + t)⁻¹ - x⁻¹) = log (γ / (γ + t)) := by
  have hγt : 0 < γ + t := add_pos_of_pos_of_nonneg hγ ht
  have hderiv : ∀ x ∈ Ioi γ, HasDerivAt (fun x ↦ log (x + t) - log x) ((x + t)⁻¹ - x⁻¹) x :=
    fun x hx ↦ by
      have hx : 0 < x := hγ.trans hx
      have h := (((hasDerivAt_id x).add_const t).log
        (add_pos_of_pos_of_nonneg hx ht).ne').fun_sub ((hasDerivAt_id x).log hx.ne')
      simp only [id, one_div] at h
      exact h
  have hcont : ContinuousWithinAt (fun x ↦ log (x + t) - log x) (Ici γ) γ :=
    ((continuousAt_id.add continuousAt_const).log hγt.ne').sub
      (continuousAt_id.log hγ.ne') |>.continuousWithinAt
  have hlim : Tendsto (fun x ↦ log (x + t) - log x) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun x : ℝ ↦ 1 + t * x⁻¹) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul t)
    have h₂ := (continuousAt_log one_ne_zero).tendsto.comp h₁
    rw [log_one] at h₂
    refine h₂.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [Function.comp_apply, ← log_div (add_pos_of_pos_of_nonneg hx ht).ne' hx.ne']
    congr 1
    field_simp
  rw [integral_Ioi_of_hasDerivAt_of_nonpos hcont hderiv (fun x hx ↦ sub_nonpos.2
    (inv_anti₀ (hγ.trans hx) (le_add_of_nonneg_right ht))) hlim, log_div hγ.ne' hγt.ne']
  ring

/-- **The logarithm as an integral of resolvents of numbers** (Core, `eq:logarithm-resolvent`):
`log(t/γ) = -∫_0^γ (x + t)^{-1} dx - ∫_γ^∞ ((x + t)^{-1} - x^{-1}) dx` for `γ, t > 0`. -/
theorem log_div_eq_neg_integral_sub_integral {γ t : ℝ} (hγ : 0 < γ) (ht : 0 < t) :
    log (t / γ) = -(∫ x in Ioc 0 γ, (x + t)⁻¹) - ∫ x in Ioi γ, ((x + t)⁻¹ - x⁻¹) := by
  have hγt : γ + t ≠ 0 := (add_pos hγ ht).ne'
  rw [integral_Ioc_inv_add hγ.le ht, integral_Ioi_inv_add_sub_inv hγ ht.le, log_div hγt ht.ne',
    log_div hγ.ne' hγt, log_div ht.ne' hγ.ne']
  ring

end Real

/-! ### The logarithm of an operator -/

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
  [IsScalarTower ℝ 𝕜 E] {R : E →L[𝕜] E} {V W : Set E} {B : LinearMap.BilinForm 𝕜 E}

/-- **The subtracted identity forces `R³ = R`**: if `X(x) = R X(x) R` for `x > γ` and
`X(x) - x^{-1}R` is integrable on `(γ, ∞)`, then `R³ = R`.  Indeed `R (X(x) - x^{-1}R) R =
X(x) - x^{-1}R³` is integrable as well, hence so is the difference `x^{-1}(R - R³)`, while `x^{-1}`
is not integrable on `(γ, ∞)`. -/
theorem comp_comp_eq_of_integrableOn_sub_inv_smul {X : ℝ → E →L[𝕜] E} {γ : ℝ}
    (hX : ∀ x ∈ Ioi γ, X x = R ∘L X x ∘L R)
    (hint : IntegrableOn (fun x : ℝ ↦ X x - (x : 𝕜)⁻¹ • R) (Ioi γ)) : R ∘L R ∘L R = R := by
  by_contra h
  have h' : IntegrableOn (fun x : ℝ ↦ R ∘L (X x - (x : 𝕜)⁻¹ • R) ∘L R - (X x - (x : 𝕜)⁻¹ • R))
      (Ioi γ) := (integrable_comp_comp R hint R).sub hint
  refine not_integrableOn_Ioi_inv (a := γ) <|
    (integrable_smul_const (sub_ne_zero.2 (Ne.symm h))).1 <| h'.congr_fun (fun x hx ↦ ?_)
      measurableSet_Ioi
  simp only [sub_comp, comp_sub, smul_comp, comp_smul, ← hX x hx, ← RCLike.ofReal_inv,
    ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
  module

omit [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] in
/-- **The logarithm from its values on the eigenvectors**: in finite dimension, for a form `B` whose
real part is a scalar product on the elements of `W` fixed by `R` (`IsRealFormOn`), an operator `A`
symmetric and positive definite there and a number `γ > 0`, an operator `X = R X R` with
`X μ = log(t/γ) μ` at every `μ` there with `A μ = t μ`, `t > 0`, is a logarithm of `γ^{-1}A` on
`W ∩ Fix R`. -/
theorem IsSymmPosDefOn.isLogOn_of_forall_apply_eq_smul [FiniteDimensional 𝕜 E]
    (hB : IsRealFormOn R W B) {A X : E →L[𝕜] E} (hA : IsSymmPosDefOn R W B A) {γ : ℝ} (hγ : 0 < γ)
    (hXR : X = R ∘L X ∘L R) (hX : ∀ μ ∈ W ∩ fixedPoints R, ∀ t : ℝ, 0 < t → A μ = (t : 𝕜) • μ →
      X μ = ((Real.log (t / γ) : ℝ) : 𝕜) • μ) : IsLogOn R W B ((γ : 𝕜)⁻¹ • A) X := by
  have := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨n, v, t, hv, ht⟩ := hA.exists_isOrthonormalEigenbasisOn hB
  have hXv (i : Fin n) : X (v i) = ((Real.log (t i / γ) : ℝ) : 𝕜) • v i :=
    hX _ (hv.mem i) _ (ht i) (hv.apply_eq i)
  refine ⟨hXR, hv.mapsTo_of_apply_eq_smul (hB.isRealSpanClosed.inter_fixedPoints R) hXv,
    hv.apply_apply_eq_of_apply_eq_smul hA.symm (f := fun s ↦ ((Real.log (s / γ) : ℝ) : 𝕜)) hXv,
    fun μ hμ ↦ ?_⟩
  -- `exp X = γ⁻¹ A` on the eigenvectors of `A`, hence on `W ∩ Fix R`
  refine hv.eqOn_of_forall_apply_eq (T := NormedSpace.exp X) (T' := (γ : 𝕜)⁻¹ • A) (fun i ↦ ?_) hμ
  rw [exp_apply_of_apply_eq_smul (hXv i), smul_apply, hv.apply_eq i, smul_smul,
    ← RCLike.ofReal_exp, Real.exp_log (div_pos (ht i) hγ), RCLike.ofReal_div, div_eq_inv_mul]

/-- **`log(A/γ) = -∫_0^γ (x + A)^{-1} dx - ∫_γ^∞ ((x + A)^{-1} - x^{-1}) dx`** (Core,
`eq:logarithm-resolvent` and the proof of `lem:logarithm-walks`): in finite dimension, for a form
`B` whose real part is a scalar product on the elements of `W` fixed by `R` (`IsRealFormOn`), an
operator `A` symmetric and positive definite there and a number `γ > 0`, if `X(x)` is an inverse
of `x R + A` on a set `V ⊇ W ∩ Fix R` for every `x > 0`, `X` is integrable on `(0, γ]` and
`X(x) - x^{-1}R` is integrable on `(γ, ∞)`, then
`-∫_0^γ X(x) dx - ∫_γ^∞ (X(x) - x^{-1}R) dx` is a logarithm of `γ^{-1}A` on `W ∩ Fix R`.  Over
`𝕜 = ℝ` or `ℂ`; the Core's case is `𝕜 = ℂ`. -/
theorem IsSymmPosDefOn.isLogOn_integral [FiniteDimensional 𝕜 E] (hB : IsRealFormOn R W B)
    {A : E →L[𝕜] E} (hA : IsSymmPosDefOn R W B A) (hWV : W ∩ fixedPoints R ⊆ V) {X : ℝ → E →L[𝕜] E}
    (hX : ∀ x ∈ Ioi (0 : ℝ), IsInverseOn R V ((x : 𝕜) • R + A) (X x)) {γ : ℝ} (hγ : 0 < γ)
    (hint₀ : IntegrableOn X (Ioc 0 γ))
    (hint₁ : IntegrableOn (fun x : ℝ ↦ X x - (x : 𝕜)⁻¹ • R) (Ioi γ)) :
    IsLogOn R W B ((γ : 𝕜)⁻¹ • A)
      (-(∫ x in Ioc 0 γ, X x) - ∫ x in Ioi γ, X x - (x : 𝕜)⁻¹ • R) := by
  have := FiniteDimensional.completeSpace 𝕜 E
  have hR : R ∘L R ∘L R = R := comp_comp_eq_of_integrableOn_sub_inv_smul
    (fun x hx ↦ (hX x (hγ.trans hx)).eq_compress) hint₁
  refine hA.isLogOn_of_forall_apply_eq_smul hB hγ ?_ fun μ hμ t ht hμt ↦ ?_
  · -- `Y = R Y R`, since `X(x) = R X(x) R` for `x > 0`, and `R³ = R`
    have h₀ : ∫ x in Ioc 0 γ, X x = R ∘L (∫ x in Ioc 0 γ, X x) ∘L R := by
      rw [← integral_comp_comp R hint₀ R]
      exact setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ (hX x hx.1).eq_compress
    have h₁ : ∫ x in Ioi γ, X x - (x : 𝕜)⁻¹ • R =
        R ∘L (∫ x in Ioi γ, X x - (x : 𝕜)⁻¹ • R) ∘L R := by
      rw [← integral_comp_comp R hint₁ R]
      refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
      simp only [sub_comp, comp_sub, smul_comp, comp_smul, ← (hX x (hγ.trans hx)).eq_compress,
        hR]
    rw [sub_comp, comp_sub, neg_comp, comp_neg, ← h₀, ← h₁]
  · -- the resolvents and the integral on the eigenvectors of `A`
    have hXv {x : ℝ} (hx : 0 < x) : X x μ = (((x + t)⁻¹ : ℝ) : 𝕜) • μ :=
      (hX x hx).apply_eq_inv_add_smul ⟨hWV hμ, hμ.2⟩ hμt (add_pos hx ht).ne'
    rw [sub_apply, neg_apply,
      integral_apply_eq_smul_of_ae hint₀ (w := μ) (f := fun x ↦ (((x + t)⁻¹ : ℝ) : 𝕜)) ?_,
      integral_apply_eq_smul_of_ae hint₁ (w := μ)
        (f := fun x ↦ (((x + t)⁻¹ - x⁻¹ : ℝ) : 𝕜)) ?_,
      integral_ofReal, integral_ofReal, ← neg_smul, ← sub_smul,
      Real.log_div_eq_neg_integral_sub_integral hγ ht, RCLike.ofReal_sub, RCLike.ofReal_neg]
    · refine ae_restrict_of_forall_mem measurableSet_Ioi fun x hx ↦ ?_
      rw [sub_apply, smul_apply, hXv (hγ.trans hx), hμ.2, RCLike.ofReal_sub,
        RCLike.ofReal_inv x, sub_smul]
    · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hXv hx.1

end ContinuousLinearMap
