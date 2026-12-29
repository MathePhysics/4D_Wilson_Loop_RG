module

public import CoreLean.WilsonLoop.Core.LoopWordContinuity
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.MultilinearApply
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.ParametricIntegral
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.FiniteDimensional

/-!
# Holomorphy of the words of the loops and of their integrals in parameters

In the large-field step of [WL] (`sec:large-field-step`) two kinds of holomorphy in complex
parameters are used.

* At a fixed field, the tensor `Φ(s, t)` of `lem:tensor-size` and `lem:tensor-members` is formed
  with the transports of the complexified configurations `e^{iη H(s,t)} e^{iηa'} U` and, in
  `lem:tensor-members`, with insertions of the members which depend on the parameters; it is
  analytic in `(s, t)`, and the Cauchy estimates and the lemma of Schwarz bound it pointwise in
  the field.  This is the analyticity of a word in its transports and insertions.
* The insertions made at the step are integrals over the fields, and they must be holomorphic in
  the outer fields and the configuration: `prop:old-regions`(iii), (iv) ("the new insertions are
  holomorphic in the outer fields"), with Core `C-thm:fluctuation-integral`(ii) for the activities
  of the fluctuation integral.  There the measure itself depends on the parameter, through the
  potentials and the mean; the integral lemmas here fix the measure, and a density depending on
  the parameter is folded into the integrand through the general
  `differentiableOn_integral_of_dominated`.

This file proves both at the generality of the words of `Core/LoopWord.lean`: for transports
`T z x` and insertions `Y z x` depending on a parameter `z` and on a point `x` of a measure space,

* the word `w_{T z x}(Y z x)` is differentiable, resp. analytic, in `z` where `T · x` and `Y · x`
  are (over any nontrivially normed field);
* for a parameter in a complex normed space, `T · x` and `Y · x` holomorphic on an open set `U` for
  almost every `x`, measurable in `x`, and bounded locally uniformly in `z` by functions of `x`
  whose products are integrable, the integral `z ↦ ∫ w_{T z x}(Y z x) dμ(x)` is holomorphic on `U`,
  and analytic if the space has finite dimension; over a finite measure constant bounds suffice, and
  the derivative is the integral of the derivatives.

No bound on the derivatives is asked: the Cauchy estimate of order one bounds them by the bound
of the word (`hasFDerivAt_integral_of_dominated_of_differentiableOn`).

## Main statements

* `DifferentiableAt.familyLoopsWord_apply`, `DifferentiableOn.familyLoopsWord_apply`,
  `AnalyticAt.familyLoopsWord_apply`, `AnalyticOnNhd.familyLoopsWord_apply`: the word at
  differentiable, resp. analytic, transports and insertions.
* `CoreLean.WilsonLoop.hasFDerivAt_integral_familyLoopsWord_apply`: differentiation under the
  integral sign at a point.
* `CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_apply_of_dominated`,
  `CoreLean.WilsonLoop.analyticOnNhd_integral_familyLoopsWord_apply_of_dominated`: the integral is
  holomorphic and analytic, under a dominating function.
* `CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_apply`,
  `CoreLean.WilsonLoop.analyticOnNhd_integral_familyLoopsWord_apply`: the same over a finite
  measure with constant bounds.

## Implementation notes

The transports at the complexified configurations `e^{iB¹}⋯e^{iBᵐ}V` of [WL] are
`CoreLean.WilsonLoop.UnitaryRep.transportC` (`Lattice/ComplexTransport.lean`), and these
statements are read at them in `Core/LoopWordTransportC.lean`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

open scoped ContDiff TensorProduct

namespace CoreLean.WilsonLoop

section Differentiable

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {κ : Type*} [Fintype κ]
  [DecidableEq κ] {n : κ → ℕ} {𝒜 : κ → Type*} [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra 𝕜 (𝒜 c)]
  [∀ c, FiniteDimensional 𝕜 (𝒜 c)] {α : Type*}
  {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] {T : E → ∀ c, Fin (n c + 1) → 𝒜 c}
  {Y : E → ∀ a : 𝔐, ⨂[𝕜] p : b a, 𝒜 p.1.1} {z : E} {s : Set E}

/-- **The word of a family at differentiable transports and insertions is differentiable**: the
word is smooth in the transports (`CoreLean.WilsonLoop.contDiff_familyLoopsWord`) and multilinear
in the insertions. -/
theorem _root_.DifferentiableAt.familyLoopsWord_apply (hT : DifferentiableAt 𝕜 T z)
    (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (hY : DifferentiableAt 𝕜 Y z) :
    DifferentiableAt 𝕜 (fun z ↦ familyLoopsWord τ (T z) b 𝔐 (Y z)) z :=
  (((contDiff_familyLoopsWord τ b 𝔐 (m := 1)).differentiable one_ne_zero _).comp z
    hT).continuousMultilinearMap_apply (g := fun a z ↦ Y z a) (differentiableAt_pi.1 hY)

/-- **The word of a family at differentiable transports and insertions is differentiable** on a
set: the word is smooth in the transports (`CoreLean.WilsonLoop.contDiff_familyLoopsWord`) and
multilinear in the insertions. -/
theorem _root_.DifferentiableOn.familyLoopsWord_apply (hT : DifferentiableOn 𝕜 T s)
    (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (hY : DifferentiableOn 𝕜 Y s) :
    DifferentiableOn 𝕜 (fun z ↦ familyLoopsWord τ (T z) b 𝔐 (Y z)) s :=
  (((contDiff_familyLoopsWord τ b 𝔐 (m := 1)).differentiable one_ne_zero).comp_differentiableOn
    hT).continuousMultilinearMap_apply (g := fun a z ↦ Y z a) (differentiableOn_pi.1 hY)

/-- **The word of a family at analytic transports and insertions is analytic** (the analyticity of
the tensor `Φ(s, t)` in the parameters at a fixed field, in the proofs of [WL] `lem:tensor-size`
and `lem:tensor-members`): the word is analytic in the transports
(`CoreLean.WilsonLoop.contDiff_familyLoopsWord` with `m = ω`), and the evaluation of a continuous
multilinear map is analytic jointly in the map and its arguments
(`ContinuousLinearMap.analyticAt_uncurry_of_multilinear`). -/
theorem _root_.AnalyticAt.familyLoopsWord_apply (hT : AnalyticAt 𝕜 T z) (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜)
    (hY : AnalyticAt 𝕜 Y z) : AnalyticAt 𝕜 (fun z ↦ familyLoopsWord τ (T z) b 𝔐 (Y z)) z :=
  (ContinuousLinearMap.id 𝕜 (ContinuousMultilinearMap 𝕜 (fun a : 𝔐 ↦ ⨂[𝕜] p : b a, 𝒜 p.1.1)
    𝕜)).analyticAt_uncurry_of_multilinear.comp
    ((((contDiff_familyLoopsWord τ b 𝔐 (m := ω)).analyticOnNhd (s := univ) _
      (mem_univ _)).comp hT).prod hY)

/-- **The word of a family at analytic transports and insertions is analytic** on a set
(`AnalyticAt.familyLoopsWord_apply`; [WL] `lem:tensor-size`, `lem:tensor-members`). -/
theorem _root_.AnalyticOnNhd.familyLoopsWord_apply (hT : AnalyticOnNhd 𝕜 T s)
    (τ : ∀ c, 𝒜 c →L[𝕜] 𝕜) (hY : AnalyticOnNhd 𝕜 Y s) :
    AnalyticOnNhd 𝕜 (fun z ↦ familyLoopsWord τ (T z) b 𝔐 (Y z)) s :=
  fun z hz ↦ (hT z hz).familyLoopsWord_apply τ (hY z hz)

end Differentiable

section Integral

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {n : κ → ℕ} {𝒜 : κ → Type*}
  [∀ c, NormedRing (𝒜 c)] [∀ c, NormedAlgebra ℂ (𝒜 c)] [∀ c, FiniteDimensional ℂ (𝒜 c)] {α : Type*}
  {b : α → Finset (Σ c, Fin (n c))} {𝔐 : Finset α} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℂ E] [FiniteDimensional ℂ E] {X : Type*} [MeasurableSpace X] {μ : Measure X}
  {T : E → X → ∀ c, Fin (n c + 1) → 𝒜 c}
  {Y : E → X → ∀ a : 𝔐, ⨂[ℂ] p : b a, 𝒜 p.1.1} {z₀ : E} {s U : Set E}

/-- **Differentiation under the integral sign of the words of the loops** (towards [WL]
`prop:old-regions`(iii), (iv), where the measure also depends on the parameter): for
transports `T z x` and insertions `Y z x` almost everywhere strongly measurable in `x` for `z`
near `z₀`, holomorphic in `z` on a neighbourhood `s` of `z₀` for almost every `x`, and bounded
there by `‖T_{c,j}‖ ≤ K_{c,j}` and `‖Y_a‖ ≤ C_a`, the derivatives of the words are integrable for
the finite measure `μ` and `z ↦ ∫ w_{T z x}(Y z x) dμ(x)` has the derivative
`∫ D_z w_{T z x}(Y z x) dμ(x)` at `z₀` (`hasFDerivAt_integral_of_dominated_of_differentiableOn`). -/
theorem hasFDerivAt_integral_familyLoopsWord_apply [IsFiniteMeasure μ] (τ : ∀ c, 𝒜 c →L[ℂ] ℂ)
    (hs : s ∈ 𝓝 z₀)
    (hT_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (T z) μ)
    (hY_meas : ∀ᶠ z in 𝓝 z₀, AEStronglyMeasurable (Y z) μ)
    {K : ∀ c, Fin (n c + 1) → ℝ} (hTK : ∀ᵐ x ∂μ, ∀ z ∈ s, ∀ c j, ‖T z x c j‖ ≤ K c j)
    {C : 𝔐 → ℝ} (hYC : ∀ᵐ x ∂μ, ∀ z ∈ s, ∀ a, ‖Y z x a‖ ≤ C a)
    (hT_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (T · x) s)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) s) :
    Integrable (fun x ↦ fderiv ℂ (fun z ↦ familyLoopsWord τ (T z x) b 𝔐 (Y z x)) z₀) μ ∧
      HasFDerivAt (fun z ↦ ∫ x, familyLoopsWord τ (T z x) b 𝔐 (Y z x) ∂μ)
        (∫ x, fderiv ℂ (fun z ↦ familyLoopsWord τ (T z x) b 𝔐 (Y z x)) z₀ ∂μ) z₀ :=
  hasFDerivAt_integral_of_dominated_of_differentiableOn hs
    (hT_meas.and hY_meas |>.mono fun _ h ↦ h.1.familyLoopsWord_apply τ h.2)
    (hTK.and hYC |>.mono fun _ h z hz ↦ norm_familyLoopsWord_apply_le_of_le τ (h.1 z hz)
      (h.2 z hz)) (integrable_const _)
    (hT_diff.and hY_diff |>.mono fun _ h ↦ h.1.familyLoopsWord_apply τ h.2)

omit [FiniteDimensional ℂ E] in
/-- **The integral of the words of the loops is holomorphic in the parameters, under a
dominating function** (towards [WL] `prop:old-regions`(iii), (iv), where the measure also depends
on the parameter): for transports `T z x` and insertions `Y z x` almost everywhere strongly
measurable in `x` for `z` in the open set `U`, holomorphic in `z` on `U` for almost every `x`, and
bounded locally uniformly in `z` by functions of `x`, `‖T_{c,j}‖ ≤ K_{c,j}(x)` and
`‖Y_a‖ ≤ C_a(x)` on a neighbourhood of each point of `U` with `Π_{c,j} K_{c,j} · Π_a C_a`
integrable, the integral `z ↦ ∫ w_{T z x}(Y z x) dμ(x)` is holomorphic on `U`
(`differentiableOn_integral_of_dominated`, with
`CoreLean.WilsonLoop.norm_familyLoopsWord_apply_le_of_le`).
A density of the measure depending on the parameter is folded into the insertions `Y`. -/
theorem differentiableOn_integral_familyLoopsWord_apply_of_dominated (τ : ∀ c, 𝒜 c →L[ℂ] ℂ)
    (hU : IsOpen U) (hT_meas : ∀ z ∈ U, AEStronglyMeasurable (T z) μ)
    (hY_meas : ∀ z ∈ U, AEStronglyMeasurable (Y z) μ)
    (h_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ (K : X → ∀ c, Fin (n c + 1) → ℝ) (C : X → 𝔐 → ℝ),
      Integrable (fun x ↦ (∏ c, ∏ j, K x c j) * ∏ a, C x a) μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ s, (∀ c j, ‖T w x c j‖ ≤ K x c j) ∧ ∀ a, ‖Y w x a‖ ≤ C x a)
    (hT_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (T · x) U)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) U) :
    DifferentiableOn ℂ (fun z ↦ ∫ x, familyLoopsWord τ (T z x) b 𝔐 (Y z x) ∂μ) U :=
  differentiableOn_integral_of_dominated hU
    (fun z hz ↦ (hT_meas z hz).familyLoopsWord_apply τ (hY_meas z hz))
    (fun z hz ↦ by
      obtain ⟨s, hs, K, C, hKC, h⟩ := h_bound z hz
      refine ⟨s, hs, _, hKC.const_mul (∏ c, ‖τ c‖), h.mono fun x h w hw ↦ ?_⟩
      refine (norm_familyLoopsWord_apply_le_of_le τ (h w hw).1 (h w hw).2).trans_eq ?_
      rw [Finset.prod_mul_distrib, mul_assoc])
    (hT_diff.and hY_diff |>.mono fun _ h ↦ h.1.familyLoopsWord_apply τ h.2)

/-- **The integral of the words of the loops is analytic in the parameters, under a dominating
function**: under the hypotheses of
`CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_apply_of_dominated`, the integral
`z ↦ ∫ w_{T z x}(Y z x) dμ(x)` is analytic on `U`. -/
theorem analyticOnNhd_integral_familyLoopsWord_apply_of_dominated (τ : ∀ c, 𝒜 c →L[ℂ] ℂ)
    (hU : IsOpen U) (hT_meas : ∀ z ∈ U, AEStronglyMeasurable (T z) μ)
    (hY_meas : ∀ z ∈ U, AEStronglyMeasurable (Y z) μ)
    (h_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ (K : X → ∀ c, Fin (n c + 1) → ℝ) (C : X → 𝔐 → ℝ),
      Integrable (fun x ↦ (∏ c, ∏ j, K x c j) * ∏ a, C x a) μ ∧
      ∀ᵐ x ∂μ, ∀ w ∈ s, (∀ c j, ‖T w x c j‖ ≤ K x c j) ∧ ∀ a, ‖Y w x a‖ ≤ C x a)
    (hT_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (T · x) U)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) U) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ x, familyLoopsWord τ (T z x) b 𝔐 (Y z x) ∂μ) U :=
  (differentiableOn_integral_familyLoopsWord_apply_of_dominated τ hU hT_meas hY_meas h_bound
    hT_diff hY_diff).analyticOnNhd_of_finiteDimensional hU

omit [FiniteDimensional ℂ E] in
/-- **The integral of the words of the loops is holomorphic in the parameters** (towards [WL]
`prop:old-regions`(iii), (iv), where the measure also depends on the parameter): for
transports `T z x` and insertions `Y z x` almost everywhere strongly measurable in `x` for `z` in
the open set `U`, holomorphic in `z` on `U` for almost every `x`, and bounded locally uniformly in
`z`, `‖T_{c,j}‖ ≤ K_{c,j}` and `‖Y_a‖ ≤ C_a` on a neighbourhood of each point of `U`, the integral
`z ↦ ∫ w_{T z x}(Y z x) dμ(x)` over a finite measure is holomorphic on `U`
(`CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_apply_of_dominated` with constant
bounds). -/
theorem differentiableOn_integral_familyLoopsWord_apply [IsFiniteMeasure μ]
    (τ : ∀ c, 𝒜 c →L[ℂ] ℂ) (hU : IsOpen U)
    (hT_meas : ∀ z ∈ U, AEStronglyMeasurable (T z) μ)
    (hY_meas : ∀ z ∈ U, AEStronglyMeasurable (Y z) μ)
    (h_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ (K : ∀ c, Fin (n c + 1) → ℝ) (C : 𝔐 → ℝ),
      ∀ᵐ x ∂μ, ∀ w ∈ s, (∀ c j, ‖T w x c j‖ ≤ K c j) ∧ ∀ a, ‖Y w x a‖ ≤ C a)
    (hT_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (T · x) U)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) U) :
    DifferentiableOn ℂ (fun z ↦ ∫ x, familyLoopsWord τ (T z x) b 𝔐 (Y z x) ∂μ) U :=
  differentiableOn_integral_familyLoopsWord_apply_of_dominated τ hU hT_meas hY_meas
    (fun z hz ↦ by
      obtain ⟨s, hs, K, C, h⟩ := h_bound z hz
      exact ⟨s, hs, fun _ ↦ K, fun _ ↦ C, integrable_const _, h⟩)
    hT_diff hY_diff

/-- **The integral of the words of the loops is analytic in the parameters**: under the
hypotheses of `CoreLean.WilsonLoop.differentiableOn_integral_familyLoopsWord_apply`, the integral
`z ↦ ∫ w_{T z x}(Y z x) dμ(x)` is analytic on `U` (towards [WL] `prop:old-regions`(iii), (iv)). -/
theorem analyticOnNhd_integral_familyLoopsWord_apply [IsFiniteMeasure μ]
    (τ : ∀ c, 𝒜 c →L[ℂ] ℂ) (hU : IsOpen U)
    (hT_meas : ∀ z ∈ U, AEStronglyMeasurable (T z) μ)
    (hY_meas : ∀ z ∈ U, AEStronglyMeasurable (Y z) μ)
    (h_bound : ∀ z ∈ U, ∃ s ∈ 𝓝 z, ∃ (K : ∀ c, Fin (n c + 1) → ℝ) (C : 𝔐 → ℝ),
      ∀ᵐ x ∂μ, ∀ w ∈ s, (∀ c j, ‖T w x c j‖ ≤ K c j) ∧ ∀ a, ‖Y w x a‖ ≤ C a)
    (hT_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (T · x) U)
    (hY_diff : ∀ᵐ x ∂μ, DifferentiableOn ℂ (Y · x) U) :
    AnalyticOnNhd ℂ (fun z ↦ ∫ x, familyLoopsWord τ (T z x) b 𝔐 (Y z x) ∂μ) U :=
  (differentiableOn_integral_familyLoopsWord_apply τ hU hT_meas hY_meas h_bound hT_diff
    hY_diff).analyticOnNhd_of_finiteDimensional hU

end Integral

end CoreLean.WilsonLoop
