module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Trace
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Determinant
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Algebra.MatrixExponential

@[expose] public section

/-!
# Jacobi's formula and the derivatives of `log det`

For the operators of a finite-dimensional normed space `E` over a complete nontrivially normed
field `𝕜`, the determinant is differentiable, with Jacobi's formula
`d det(X)[H] = det X · tr(X⁻¹ H)` at an invertible `X`.  Along a differentiable curve `A(t)` of
invertible operators over `ℝ`, `(log det A)' = tr(A⁻¹ A')`, and, if `A'` is differentiable at `t`,

`(log det A)''(t) = tr(A⁻¹ A'') - tr(A⁻¹ A' A⁻¹ A')`,

the second-order coefficient of a one-loop determinant: with `A(t) = a + t v¹ + t² v² + …` it is
`2 tr(a⁻¹ v²) - tr(a⁻¹ v¹ a⁻¹ v¹)`, the vertex and the bubble of the Feynman expansion.

## Main definitions

* `ContinuousLinearMap.traceL 𝕜 E`: the trace of the operators of `E`, as a continuous linear form.

## Main statements

* `ContinuousLinearMap.hasFDerivAt_det_one`, `ContinuousLinearMap.hasFDerivAt_det`:
  **Jacobi's formula**, at the identity and at an invertible operator.
* `HasDerivAt.linearMap_det`: `(det A)' = det A · tr(A⁻¹ A')` along a curve.
* `HasDerivAt.trace_ringInverse_mul`: `tr(A⁻¹ A')' = tr(A⁻¹ A'') - tr(A⁻¹ A' A⁻¹ A')`.
* `HasDerivAt.log_det`, `eventually_hasDerivAt_log_det`: `(log det A)' = tr(A⁻¹ A')` along a real
  curve of invertible operators.
* `hasDerivAt_deriv_log_det`: `(log det A)'' = tr(A⁻¹ A'') - tr(A⁻¹ A' A⁻¹ A')`.
* `eventually_hasDerivAt_sum_log_det_comp`, `hasDerivAt_deriv_sum_log_det_comp`: the same for the
  finite sums `Σ_j log det Φ_j(A)` along continuous linear maps `Φ_j` into operators (the coset
  sums over the Bloch blocks, `Representation.hasDerivAt_deriv_sum_log_det_blochBlockMap`).

## Implementation notes

The operators are continuous linear maps, so that they form a normed algebra in which the
derivative of the inverse is Mathlib's `hasFDerivAt_ringInverse`; the inverse is `Ring.inverse`
and the determinant that of the underlying linear map.  The differentiability of the determinant
comes from its analyticity (`AnalyticAt.linearMap_det`), and the derivative at the identity from
Jacobi's formula for matrices along a line (`Matrix.hasDerivAt_det_one_add_smul`).

A Mathlib candidate.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-sec:symbols` ("the second-order coefficient in `t` of
  each quantity of this section"), `S-prop:top-level` (e): "the coefficient of second order of
  `½ log det(Δ⁰ + V¹ + V²)` is `½ tr((Δ⁰)⁻¹V²) - ¼ tr((Δ⁰)⁻¹V¹(Δ⁰)⁻¹V¹)`".
-/

open Filter Topology

noncomputable section

namespace ContinuousLinearMap

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

variable (𝕜 E) in
/-- **The trace of the operators of a finite-dimensional normed space**, as a continuous linear
form on the operators. -/
def traceL : (E →L[𝕜] E) →L[𝕜] 𝕜 :=
  (LinearMap.trace 𝕜 E ∘ₗ coeLM 𝕜).toContinuousLinearMap

@[simp]
theorem traceL_apply (T : E →L[𝕜] E) : traceL 𝕜 E T = LinearMap.trace 𝕜 E (T : E →ₗ[𝕜] E) :=
  rfl

/-- **The determinant is differentiable** on the operators of a finite-dimensional space (it is
analytic, `ContinuousLinearMap.analyticOnNhd_det`). -/
theorem differentiableAt_det (X : E →L[𝕜] E) :
    DifferentiableAt 𝕜 (fun Y : E →L[𝕜] E ↦ LinearMap.det (Y : E →ₗ[𝕜] E)) X :=
  (analyticOnNhd_det X trivial).differentiableAt

/-- **Jacobi's formula at the identity**: the derivative of the determinant at `1` is the trace. -/
theorem hasFDerivAt_det_one :
    HasFDerivAt (fun X : E →L[𝕜] E ↦ LinearMap.det (X : E →ₗ[𝕜] E)) (traceL 𝕜 E) 1 := by
  have hd := (differentiableAt_det (1 : E →L[𝕜] E)).hasFDerivAt
  convert hd using 1
  ext H
  have hl : HasDerivAt (fun s : 𝕜 ↦ (1 : E →L[𝕜] E) + s • H) H 0 := by
    simpa using ((hasDerivAt_id (0 : 𝕜)).smul_const H).const_add (1 : E →L[𝕜] E)
  refine HasDerivAt.unique ?_ (hd.comp_hasDerivAt_of_eq 0 hl (by simp))
  let b := Module.finBasis 𝕜 E
  convert Matrix.hasDerivAt_det_one_add_smul (LinearMap.toMatrix b b (H : E →ₗ[𝕜] E)) using 1
  · funext s
    rw [Function.comp_apply, ← LinearMap.det_toMatrix b, toLinearMap_add, toLinearMap_one,
      toLinearMap_smul, map_add, map_smul, LinearMap.toMatrix_one]
  · rw [traceL_apply, LinearMap.trace_eq_matrix_trace 𝕜 b]

/-- **Jacobi's formula**: at an invertible operator `P` the derivative of the determinant is
`H ↦ det P · tr(P⁻¹ H)`. -/
theorem hasFDerivAt_det (P : (E →L[𝕜] E)ˣ) :
    HasFDerivAt (fun X : E →L[𝕜] E ↦ LinearMap.det (X : E →ₗ[𝕜] E))
      (LinearMap.det ((P : E →L[𝕜] E) : E →ₗ[𝕜] E) •
        (traceL 𝕜 E ∘L mul 𝕜 (E →L[𝕜] E) (P⁻¹ : (E →L[𝕜] E)ˣ))) P := by
  have hm : HasFDerivAt (fun X : E →L[𝕜] E ↦ (P⁻¹ : (E →L[𝕜] E)ˣ) * X)
      (mul 𝕜 (E →L[𝕜] E) (P⁻¹ : (E →L[𝕜] E)ˣ)) P :=
    (mul 𝕜 (E →L[𝕜] E) (P⁻¹ : (E →L[𝕜] E)ˣ)).hasFDerivAt
  have h1 : HasFDerivAt (fun X : E →L[𝕜] E ↦ LinearMap.det (X : E →ₗ[𝕜] E)) (traceL 𝕜 E)
      ((P⁻¹ : (E →L[𝕜] E)ˣ) * P) := by
    rw [Units.inv_mul]
    exact hasFDerivAt_det_one
  refine ((h1.comp (P : E →L[𝕜] E) hm).const_mul
    (LinearMap.det ((P : E →L[𝕜] E) : E →ₗ[𝕜] E))).congr_of_eventuallyEq
      (Eventually.of_forall fun X ↦ ?_)
  change LinearMap.det (X : E →ₗ[𝕜] E) = LinearMap.det ((P : E →L[𝕜] E) : E →ₗ[𝕜] E) *
    LinearMap.det (((P⁻¹ : (E →L[𝕜] E)ˣ) * X : E →L[𝕜] E) : E →ₗ[𝕜] E)
  rw [← map_mul, ← toLinearMap_mul, ← mul_assoc, Units.mul_inv, one_mul]

end ContinuousLinearMap

open ContinuousLinearMap

section Curve

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- **Jacobi's formula along a curve**: `(det A)'(t) = det A(t) · tr(A(t)⁻¹ A'(t))` at a `t` where
`A(t)` is invertible. -/
theorem HasDerivAt.linearMap_det {A : 𝕜 → E →L[𝕜] E} {A' : E →L[𝕜] E} {t : 𝕜}
    (hA : HasDerivAt A A' t) (hu : IsUnit (A t)) :
    HasDerivAt (fun s ↦ LinearMap.det (A s : E →ₗ[𝕜] E))
      (LinearMap.det (A t : E →ₗ[𝕜] E) *
        LinearMap.trace 𝕜 E ((Ring.inverse (A t) * A' : E →L[𝕜] E) : E →ₗ[𝕜] E)) t := by
  obtain ⟨P, hP⟩ := hu
  have h := (hasFDerivAt_det P).comp_hasDerivAt_of_eq t hA hP
  rw [← hP, Ring.inverse_unit]
  simpa [Function.comp_def] using h

omit [CompleteSpace 𝕜] [FiniteDimensional 𝕜 E] in
/-- The determinant of an invertible operator is not `0`. -/
theorem IsUnit.linearMap_det_ne_zero {X : E →L[𝕜] E} (hX : IsUnit X) :
    LinearMap.det (X : E →ₗ[𝕜] E) ≠ 0 :=
  (hX.map (LinearMap.det.comp (toLinearMapRingHom : (E →L[𝕜] E) →+* _).toMonoidHom)).ne_zero

/-- **The derivative of the first-order coefficient `tr(A⁻¹ A')`**: if `A` has the derivative
`A'(t)` at `t`, where `A(t)` is invertible, and `A'` has the derivative `A''` at `t`, then
`s ↦ tr(A(s)⁻¹ A'(s))` has the derivative `tr(A⁻¹ A'') - tr(A⁻¹ A' A⁻¹ A')` at `t`, the
derivative of the inverse being `-A⁻¹ A' A⁻¹`. -/
theorem HasDerivAt.trace_ringInverse_mul {A A' : 𝕜 → E →L[𝕜] E} {A'' : E →L[𝕜] E} {t : 𝕜}
    (hA : HasDerivAt A (A' t) t) (hA' : HasDerivAt A' A'' t) (hu : IsUnit (A t)) :
    HasDerivAt (fun s ↦ LinearMap.trace 𝕜 E ((Ring.inverse (A s) * A' s : E →L[𝕜] E) : E →ₗ[𝕜] E))
      (LinearMap.trace 𝕜 E ((Ring.inverse (A t) * A'' : E →L[𝕜] E) : E →ₗ[𝕜] E) -
        LinearMap.trace 𝕜 E
          ((Ring.inverse (A t) * A' t * Ring.inverse (A t) * A' t : E →L[𝕜] E) : E →ₗ[𝕜] E)) t := by
  have : CompleteSpace E := FiniteDimensional.completeSpace 𝕜 E
  obtain ⟨P, hP⟩ := hu
  have hinv : HasDerivAt (fun s ↦ Ring.inverse (A s))
      (-((P⁻¹ : (E →L[𝕜] E)ˣ) * A' t * (P⁻¹ : (E →L[𝕜] E)ˣ))) t := by
    have h := (hasFDerivAt_ringInverse P).comp_hasDerivAt_of_eq t hA hP
    simpa [mul_assoc, Function.comp_def] using h
  refine ((traceL 𝕜 E).hasFDerivAt.comp_hasDerivAt t (hinv.mul hA')).congr_deriv ?_
  rw [← hP, Ring.inverse_unit]
  simp only [traceL_apply, neg_mul, map_add, map_neg, mul_assoc]
  ring

end Curve

section Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The derivative of `log det` along a curve**: `(log det A)'(t) = tr(A(t)⁻¹ A'(t))` at a `t`
where `A(t)` is invertible (with `log` of the absolute value, `Real.log`). -/
theorem HasDerivAt.log_det {A : ℝ → E →L[ℝ] E} {A' : E →L[ℝ] E} {t : ℝ}
    (hA : HasDerivAt A A' t) (hu : IsUnit (A t)) :
    HasDerivAt (fun s ↦ Real.log (LinearMap.det (A s : E →ₗ[ℝ] E)))
      (LinearMap.trace ℝ E ((Ring.inverse (A t) * A' : E →L[ℝ] E) : E →ₗ[ℝ] E)) t := by
  have h := (hA.linearMap_det hu).log hu.linearMap_det_ne_zero
  rwa [mul_div_cancel_left₀ _ hu.linearMap_det_ne_zero] at h

/-- **The derivative of `log det` near a point of invertibility**: if `A` has the derivative
`A'(s)` at every `s` near `t` and `A(t)` is invertible, then near `t` the derivative of
`log det A` is `tr(A(s)⁻¹ A'(s))`, `A(s)` staying invertible. -/
theorem eventually_hasDerivAt_log_det {A A' : ℝ → E →L[ℝ] E} {t : ℝ}
    (hA : ∀ᶠ s in 𝓝 t, HasDerivAt A (A' s) s) (hu : IsUnit (A t)) :
    ∀ᶠ s in 𝓝 t, HasDerivAt (fun s ↦ Real.log (LinearMap.det (A s : E →ₗ[ℝ] E)))
      (LinearMap.trace ℝ E ((Ring.inverse (A s) * A' s : E →L[ℝ] E) : E →ₗ[ℝ] E)) s := by
  obtain ⟨P, hP⟩ := hu
  filter_upwards [hA, hA.self_of_nhds.continuousAt.eventually_mem
    (Units.isOpen.mem_nhds ⟨P, hP⟩)] with s hs hus
  exact hs.log_det hus

/-- **The second derivative of `log det` along a curve** (the one-loop coefficient):
`(log det A)''(t) = tr(A⁻¹ A'') - tr(A⁻¹ A' A⁻¹ A')` at a `t` where `A(t)` is invertible, if `A`
has the derivative `A'` near `t` and `A'` has the derivative `A''` at `t`.  For
`A(s) = a + s v¹ + s² v²` at `s = 0` it is `2 tr(a⁻¹ v²) - tr(a⁻¹ v¹ a⁻¹ v¹)`. -/
theorem hasDerivAt_deriv_log_det {A A' : ℝ → E →L[ℝ] E} {A'' : E →L[ℝ] E} {t : ℝ}
    (hA : ∀ᶠ s in 𝓝 t, HasDerivAt A (A' s) s) (hA' : HasDerivAt A' A'' t) (hu : IsUnit (A t)) :
    HasDerivAt (deriv fun s ↦ Real.log (LinearMap.det (A s : E →ₗ[ℝ] E)))
      (LinearMap.trace ℝ E ((Ring.inverse (A t) * A'' : E →L[ℝ] E) : E →ₗ[ℝ] E) -
        LinearMap.trace ℝ E
          ((Ring.inverse (A t) * A' t * Ring.inverse (A t) * A' t : E →L[ℝ] E) : E →ₗ[ℝ] E)) t :=
  (hA.self_of_nhds.trace_ringInverse_mul hA' hu).congr_of_eventuallyEq
    ((eventually_hasDerivAt_log_det hA hu).mono fun _ hs ↦ hs.deriv)

/-! ### Finite sums of `log det` along continuous linear images of a curve -/

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ι : Type*} {W : ι → Type*}
  [∀ j, NormedAddCommGroup (W j)] [∀ j, NormedSpace ℝ (W j)] [∀ j, FiniteDimensional ℝ (W j)]
  {Φ : ∀ j, F →L[ℝ] W j →L[ℝ] W j} {s : Finset ι} {A A' : ℝ → F} {t : ℝ}

/-- **The first derivative of a finite sum of `log det` of continuous linear images of a curve**:
if `A` has the derivative `A'(u)` at every `u` near `t`, and the operators `Φ_j(A(t))`, `j ∈ s`, are
invertible, then near `t` the sum `Σ_{j ∈ s} log det Φ_j(A(u))` has the derivative
`Σ_{j ∈ s} tr(Φ_j(A(u))⁻¹ Φ_j(A'(u)))`. -/
theorem eventually_hasDerivAt_sum_log_det_comp (hA : ∀ᶠ u in 𝓝 t, HasDerivAt A (A' u) u)
    (hu : ∀ j ∈ s, IsUnit (Φ j (A t))) :
    ∀ᶠ u in 𝓝 t, HasDerivAt (fun u ↦ ∑ j ∈ s, Real.log (LinearMap.det (Φ j (A u) : W j →ₗ[ℝ] W j)))
      (∑ j ∈ s, LinearMap.trace ℝ (W j)
        ((Ring.inverse (Φ j (A u)) * Φ j (A' u) : W j →L[ℝ] W j) : W j →ₗ[ℝ] W j)) u := by
  have h (j) (hj : j ∈ s) := eventually_hasDerivAt_log_det
    (hA.mono fun u hu ↦ (Φ j).hasFDerivAt.comp_hasDerivAt u hu) (hu j hj)
  filter_upwards [(eventually_all_finset s).2 h] with u hu
  exact HasDerivAt.fun_sum hu

/-- **The second derivative of a finite sum of `log det` of continuous linear images of a curve**
(`hasDerivAt_deriv_log_det` for each term): if `A` has the derivative `A'` near `t`, `A'` has the
derivative `A''` at `t`, and the operators `a_j = Φ_j(A(t))`, `j ∈ s`, are invertible, then
`Σ_{j ∈ s} log det Φ_j(A)` has the second derivative
`Σ_{j ∈ s} [tr(a_j⁻¹ Φ_j(A'')) - tr(a_j⁻¹ Φ_j(A') a_j⁻¹ Φ_j(A'))]` at `t`. -/
theorem hasDerivAt_deriv_sum_log_det_comp {A'' : F} (hA : ∀ᶠ u in 𝓝 t, HasDerivAt A (A' u) u)
    (hA' : HasDerivAt A' A'' t) (hu : ∀ j ∈ s, IsUnit (Φ j (A t))) :
    HasDerivAt (deriv fun u ↦ ∑ j ∈ s, Real.log (LinearMap.det (Φ j (A u) : W j →ₗ[ℝ] W j)))
      (∑ j ∈ s, (LinearMap.trace ℝ (W j)
          ((Ring.inverse (Φ j (A t)) * Φ j A'' : W j →L[ℝ] W j) : W j →ₗ[ℝ] W j) -
        LinearMap.trace ℝ (W j)
          ((Ring.inverse (Φ j (A t)) * Φ j (A' t) * Ring.inverse (Φ j (A t)) * Φ j (A' t) :
            W j →L[ℝ] W j) : W j →ₗ[ℝ] W j))) t := by
  refine (HasDerivAt.fun_sum fun j hj ↦ ?_).congr_of_eventuallyEq
    ((eventually_hasDerivAt_sum_log_det_comp hA hu).mono fun _ h ↦ h.deriv)
  exact ((Φ j).hasFDerivAt.comp_hasDerivAt t hA.self_of_nhds).trace_ringInverse_mul
    ((Φ j).hasFDerivAt.comp_hasDerivAt t hA') (hu j hj)

end Real
