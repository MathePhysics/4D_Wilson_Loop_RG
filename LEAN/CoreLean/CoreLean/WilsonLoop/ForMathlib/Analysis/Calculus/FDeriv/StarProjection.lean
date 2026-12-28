module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.OpenConditions
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PseudoInverse
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Mul
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# The derivative of the orthogonal projections onto the kernels of a family of maps

Let `f : E → V →L[ℝ] W` be a family of linear maps of finite-dimensional real inner product
spaces, differentiable at `t₀` with the derivative `f'`, and onto at `t₀`.  Then the orthogonal
projections `Π(t)` onto the kernels `ker f(t)` are differentiable at `t₀`, with
`DΠ(t₀)[w] = -(Π₀ (f'w)^* G⁻¹ f₀ + f₀^* G⁻¹ (f'w) Π₀)`, where `f₀ = f(t₀)`, `G = f₀ f₀^*` and
`Π₀ = Π(t₀)` (`HasFDerivAt.starProjection_ker`, `fderiv_starProjection_ker_apply`).

Near `t₀` the family is onto (`ContinuousAt.eventually_surjective`), so that
`Π(t) = 1 - f(t)^*(f(t)f(t)^*)⁻¹f(t)` (`ContinuousAt.eventually_starProjection_ker_eq`, over any
`RCLike` field).
Only `f f^*` is inverted.  The derivative follows from those of the adjoint, a real continuous
linear equivalence (`ContinuousLinearMap.realAdjoint`), of the inverse
(`HasFDerivAt.ringInverse`) and of the composites (`HasFDerivAt.clm_comp`).  The product rule
gives `-(f'w)^* G⁻¹ f₀ + f₀^* G⁻¹ (f'w f₀^* + f₀ (f'w)^*) G⁻¹ f₀ - f₀^* G⁻¹ f'w`, which the
identity `Π₀ = 1 - f₀^* G⁻¹ f₀` collects into the two terms above.

## Main statements

* `ContinuousAt.eventually_starProjection_ker_eq`: near a point where a continuous family of
  linear maps is onto, the projections onto the kernels are `1 - f^*(f f^*)⁻¹ f`;
  `ContinuousAt.starProjection_ker_eventuallyEq_one_sub_adjoint_comp_inverse_comp`: the same
  where `f f^*` is invertible.
* `HasFDerivAt.starProjection_ker`: the derivative of the projections onto the kernels.
* `fderiv_starProjection_ker_apply`: its value at a direction `w`.

## Implementation notes

A Mathlib candidate, for `Mathlib/Analysis/InnerProductSpace/Calculus.lean`, with the other
derivatives of the constructions of inner product spaces.  The field of the derivative is `ℝ`:
over `ℂ` the adjoint is conjugate-linear, and the projections are only real differentiable.
-/

@[expose] public section

open Filter ContinuousLinearMap
open scoped Topology

/-- **Near a point where a continuous family of linear maps is onto, the projections onto the
kernels are `1 - f^*(f f^*)⁻¹ f`**: the family is onto near `t₀`
(`ContinuousAt.eventually_surjective`), where the projection is
`ContinuousLinearMap.starProjection_ker_eq_of_surjective`.  This is the form in which the
derivatives of the projections are computed. -/
theorem ContinuousAt.eventually_starProjection_ker_eq {𝕜 X V W : Type*} [RCLike 𝕜]
    [TopologicalSpace X] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V]
    [CompleteSpace V] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W]
    [CompleteSpace W] {f : X → V →L[𝕜] W} {t₀ : X} (hf : ContinuousAt f t₀)
    (hsurj : Function.Surjective (f t₀)) :
    ∀ᶠ t in 𝓝 t₀, (f t).ker.starProjection =
      1 - adjoint (f t) ∘L Ring.inverse (f t ∘L adjoint (f t)) ∘L f t :=
  (hf.eventually_surjective hsurj).mono fun _ ↦ starProjection_ker_eq_of_surjective

/-- **Near a point where `f f^*` is invertible, the projection onto the kernel of `f` is
`1 - f^*(f f^*)⁻¹ f`** (`ContinuousAt.eventually_starProjection_ker_eq`): `f(t₀)` is onto, since
`f(t₀) f(t₀)^*` is.  This is the form with the inverse `ContinuousLinearMap.inverse` of the rules
of the symbols of the families of maps. -/
theorem ContinuousAt.starProjection_ker_eventuallyEq_one_sub_adjoint_comp_inverse_comp
    {𝕜 X V W : Type*} [RCLike 𝕜] [TopologicalSpace X] [NormedAddCommGroup V]
    [InnerProductSpace 𝕜 V] [FiniteDimensional 𝕜 V] [CompleteSpace V] [NormedAddCommGroup W]
    [InnerProductSpace 𝕜 W] [FiniteDimensional 𝕜 W] [CompleteSpace W] {f : X → V →L[𝕜] W} {t₀ : X}
    (hf : ContinuousAt f t₀)
    (hG : (f t₀ ∘L adjoint (f t₀)).IsInvertible) :
    (fun t ↦ (f t).ker.starProjection) =ᶠ[𝓝 t₀]
      fun t ↦ 1 - adjoint (f t) ∘L (f t ∘L adjoint (f t)).inverse ∘L f t := by
  obtain ⟨e, he⟩ := hG
  have hs : Function.Surjective (f t₀) := .of_comp (g := adjoint (f t₀)) <| by
    rw [← ContinuousLinearMap.coe_comp, ← he]
    exact e.surjective
  filter_upwards [hf.eventually_starProjection_ker_eq hs] with t ht
  rw [ht, ContinuousLinearMap.ringInverse_eq_inverse]

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {f : E → V →L[ℝ] W} {f' : E →L[ℝ] V →L[ℝ] W} {t₀ : E}

/-- **The derivative of the orthogonal projections onto the kernels of a family of maps**, onto
at `t₀`: `DΠ(t₀)[w] = -(Π₀ (f'w)^* G⁻¹ f₀ + f₀^* G⁻¹ (f'w) Π₀)`, with `f₀ = f(t₀)`,
`G = f₀ f₀^*` and `Π₀ = Π(t₀)` (`fderiv_starProjection_ker_apply`).  Near `t₀`,
`Π(t) = 1 - f(t)^*(f(t)f(t)^*)⁻¹f(t)`, whose derivative is that of a composite of the family, its
adjoint and an inverse. -/
theorem HasFDerivAt.starProjection_ker (hf : HasFDerivAt f f' t₀)
    (hsurj : Function.Surjective (f t₀)) :
    HasFDerivAt (fun t ↦ (f t).ker.starProjection)
      (-((compL ℝ V V V (f t₀).ker.starProjection ∘L
          (compL ℝ V W V).flip (Ring.inverse (f t₀ ∘L adjoint (f t₀)) ∘L f t₀) ∘L
            (realAdjoint : (V →L[ℝ] W) ≃L[ℝ] (W →L[ℝ] V)) ∘L f') +
        compL ℝ V W V (adjoint (f t₀) ∘L Ring.inverse (f t₀ ∘L adjoint (f t₀))) ∘L
          (compL ℝ V V W).flip (f t₀).ker.starProjection ∘L f')) t₀ := by
  have := FiniteDimensional.completeSpace ℝ V
  have := FiniteDimensional.completeSpace ℝ W
  have hA : HasFDerivAt (fun t ↦ adjoint (f t))
      ((realAdjoint : (V →L[ℝ] W) ≃L[ℝ] (W →L[ℝ] V)) ∘L f') t₀ :=
    (realAdjoint : (V →L[ℝ] W) ≃L[ℝ] (W →L[ℝ] V)).hasFDerivAt.comp t₀ hf
  have hP := (hasFDerivAt_const (1 : V →L[ℝ] V) t₀).sub (hA.clm_comp
    (((hf.clm_comp hA).ringInverse (isUnit_self_comp_adjoint hsurj)).clm_comp hf))
  refine (hP.congr_of_eventuallyEq ?_).congr_fderiv ?_
  · exact hf.continuousAt.eventually_starProjection_ker_eq hsurj
  · ext1 w
    rw [starProjection_ker_eq_of_surjective hsurj]
    simp only [add_apply, neg_apply, coe_comp, Function.comp_apply, compL_apply, flip_apply,
      ContinuousLinearEquiv.coe_coe, realAdjoint_apply, mulLeftRight_apply, mul_def, sub_comp,
      comp_sub, comp_neg, neg_comp, comp_add, one_def, comp_id, id_comp, comp_assoc,
      zero_sub, neg_neg, neg_add_rev]
    abel

/-- **The derivative of the orthogonal projections onto the kernels at a direction `w`**:
`DΠ(t₀)[w] = -(Π₀ (f'w)^* G⁻¹ f₀ + f₀^* G⁻¹ (f'w) Π₀)` (`HasFDerivAt.starProjection_ker`). -/
theorem fderiv_starProjection_ker_apply (hf : DifferentiableAt ℝ f t₀)
    (hsurj : Function.Surjective (f t₀)) (w : E) :
    fderiv ℝ (fun t ↦ (f t).ker.starProjection) t₀ w =
      -((f t₀).ker.starProjection ∘L adjoint (fderiv ℝ f t₀ w) ∘L
          Ring.inverse (f t₀ ∘L adjoint (f t₀)) ∘L f t₀ +
        adjoint (f t₀) ∘L Ring.inverse (f t₀ ∘L adjoint (f t₀)) ∘L fderiv ℝ f t₀ w ∘L
          (f t₀).ker.starProjection) := by
  rw [(hf.hasFDerivAt.starProjection_ker hsurj).fderiv]
  simp [comp_assoc]
