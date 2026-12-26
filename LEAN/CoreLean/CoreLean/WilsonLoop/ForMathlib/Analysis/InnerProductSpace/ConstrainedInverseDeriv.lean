module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Adjoint
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedInverse

/-!
# Derivatives of the constrained inverse

## Main definitions

We use `LinearMap.blockFormInverse`, `LinearMap.constrainedMinimiser` and
`LinearMap.constrainedCovariance` for a varying precision `T` and constraint `Q`.

## Main statements

* `ContDiffAt.linearMap_averageCovariance`, `ContDiffAt.linearMap_blockFormInverse`,
  `ContDiffAt.linearMap_constrainedMinimiser` and `ContDiffAt.linearMap_constrainedCovariance`
  give smooth dependence on the precision and the constraint.
* `LinearMap.fderiv_blockFormInverse_sub_apply` gives the first variation when the
  perturbation vanishes at the origin.
* `LinearMap.fderiv_fderiv_blockFormInverse_sub_apply` gives the mixed second variation.
  It includes both orders of the two directions through the constrained covariance.
* `LinearMap.fderiv_blockFormInverse_sub` and `LinearMap.fderiv_fderiv_blockFormInverse_sub` state
  this for the expansion as one function of the parameter, whose quadratic term may contain any
  perturbation with the same first derivative.
* `LinearMap.fderiv_and_fderiv_fderiv_eq_blockFormInverse_sub` states both for two maps which are,
  near zero, the constrained inverse and its expansion up to a constant.

## Implementation notes

The underlying spaces are real, as for `LinearMap.constrainedMinimiser`. The first-order
term in the perturbation retains the full dependence of both lifts on the parameter.
In the quadratic term the two perturbations vanish at zero, so neither the lifts nor
the intervening covariance are differentiated.

## References

* Supplement `S-eq:pbg-propagators`, `S-prop:top-level` (c), `S-eq:top-expansion`.
* `fderiv_schurInverse_sub_apply` and `fderiv_fderiv_schurInverse_sub_apply` for the derivatives
  of the inverse of a Schur complement, of which these are the case `P = Q*`, `R = 0`.
-/

@[expose] public section

open Filter
open scoped Topology Ring

noncomputable section

namespace LinearMap

local notation "clm" => LinearMap.toContinuousLinearMap

variable {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {T K : X → E →ₗ[ℝ] E} {Q : X → E →ₗ[ℝ] F}

section Smooth

variable {n : WithTop ℕ∞} {x : X} (hT : ContDiffAt ℝ n (fun b ↦ clm (T b)) x)
  (hQ : ContDiffAt ℝ n (fun b ↦ clm (Q b)) x) (hu : IsUnit (T x))
  (hs : IsUnit ((T x).averageCovariance (Q x)))

include hT hQ hu

/-- Smooth dependence of the covariance of the constraint, as in
`AnalyticAt.linearMap_averageCovariance` for analytic families. -/
theorem _root_.ContDiffAt.linearMap_averageCovariance :
    ContDiffAt ℝ n (fun b ↦ clm ((T b).averageCovariance (Q b))) x := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ F
  exact hQ.clm_comp ((hT.linearMap_ringInverse hu).clm_comp hQ.adjoint)

include hs

/-- Smooth dependence of the inverse of the average covariance. -/
theorem _root_.ContDiffAt.linearMap_blockFormInverse :
    ContDiffAt ℝ n (fun b ↦ clm ((T b).blockFormInverse (Q b))) x := by
  exact (hT.linearMap_averageCovariance hQ hu).linearMap_ringInverse hs

/-- Smooth dependence of the lift on the form and the constraint. -/
theorem _root_.ContDiffAt.linearMap_constrainedMinimiser :
    ContDiffAt ℝ n (fun b ↦ clm ((T b).constrainedMinimiser (Q b))) x := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ F
  exact (hT.linearMap_ringInverse hu).clm_comp
    (hQ.adjoint.clm_comp (hT.linearMap_blockFormInverse hQ hu hs))

/-- Smooth dependence of the constrained covariance, even though the kernel moves. -/
theorem _root_.ContDiffAt.linearMap_constrainedCovariance :
    ContDiffAt ℝ n (fun b ↦ clm ((T b).constrainedCovariance (Q b))) x := by
  have hG := hT.linearMap_ringInverse hu
  exact hG.sub ((hT.linearMap_constrainedMinimiser hQ hu hs).clm_comp (hQ.clm_comp hG))

end Smooth

/-- First variation in any direction in Supplement `S-eq:top-expansion`. The term with two
perturbations has zero derivative and the term with one perturbation only differentiates
that factor. -/
theorem fderiv_blockFormInverse_sub_apply
    (hT : ContDiffAt ℝ 1 (fun b ↦ clm (T b)) 0)
    (hQ : ContDiffAt ℝ 1 (fun b ↦ clm (Q b)) 0)
    (hK : ContDiffAt ℝ 1 (fun b ↦ clm (K b)) 0)
    (hu : IsUnit (T 0)) (hs : IsUnit ((T 0).averageCovariance (Q 0)))
    (hsym : ∀ᶠ b in 𝓝 0, (T b).IsSymmetric) (h0 : K 0 = 0) (u : X) :
    fderiv ℝ (fun b ↦ clm ((T b - K b).blockFormInverse (Q b))) 0 u =
      fderiv ℝ (fun b ↦ clm ((T b).blockFormInverse (Q b))) 0 u -
        clm ((T 0).constrainedMinimiser (Q 0)).adjoint ∘L fderiv ℝ (fun b ↦ clm (K b)) 0 u ∘L
          clm ((T 0).constrainedMinimiser (Q 0)) := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ F
  have hQ' : ContDiffAt ℝ 1 (fun b ↦ clm (Q b).adjoint) 0 := hQ.adjoint
  have h' := fderiv_schurInverse_sub_apply hT hK hQ hQ'
    (contDiffAt_const (c := (0 : F →L[ℝ] F))) (isInvertible_toContinuousLinearMap hu)
    (isInvertible_averageCovariance_toContinuousLinearMap hs) (by simp [h0]) u
  simpa only [toContinuousLinearMap_adjoint_constrainedMinimiser hsym.self_of_nhds,
    toContinuousLinearMap_constrainedMinimiser, toContinuousLinearMap_blockFormInverse,
    map_sub] using h'

/-- Mixed second variation in Supplement `S-eq:top-expansion`. Both lifts vary in the term
linear in the perturbation. The quadratic term uses the lifts and covariance at zero. -/
theorem fderiv_fderiv_blockFormInverse_sub_apply
    (hT : ContDiffAt ℝ 2 (fun b ↦ clm (T b)) 0)
    (hQ : ContDiffAt ℝ 2 (fun b ↦ clm (Q b)) 0)
    (hK : ContDiffAt ℝ 2 (fun b ↦ clm (K b)) 0)
    (hu : IsUnit (T 0)) (hs : IsUnit ((T 0).averageCovariance (Q 0)))
    (hsym : ∀ᶠ b in 𝓝 0, (T b).IsSymmetric) (h0 : K 0 = 0) (u v : X) :
    fderiv ℝ (fderiv ℝ fun b ↦ clm ((T b - K b).blockFormInverse (Q b))) 0 u v =
      fderiv ℝ (fderiv ℝ fun b ↦ clm ((T b).blockFormInverse (Q b)) -
        clm ((T b).constrainedMinimiser (Q b)).adjoint ∘L clm (K b) ∘L
          clm ((T b).constrainedMinimiser (Q b))) 0 u v -
        clm ((T 0).constrainedMinimiser (Q 0)).adjoint ∘L fderiv ℝ (fun b ↦ clm (K b)) 0 u ∘L
          clm ((T 0).constrainedCovariance (Q 0)) ∘L fderiv ℝ (fun b ↦ clm (K b)) 0 v ∘L
            clm ((T 0).constrainedMinimiser (Q 0)) -
        clm ((T 0).constrainedMinimiser (Q 0)).adjoint ∘L fderiv ℝ (fun b ↦ clm (K b)) 0 v ∘L
          clm ((T 0).constrainedCovariance (Q 0)) ∘L fderiv ℝ (fun b ↦ clm (K b)) 0 u ∘L
            clm ((T 0).constrainedMinimiser (Q 0)) := by
  have := FiniteDimensional.completeSpace ℝ E
  have := FiniteDimensional.completeSpace ℝ F
  have hQ' : ContDiffAt ℝ 2 (fun b ↦ clm (Q b).adjoint) 0 := hQ.adjoint
  have h' := fderiv_fderiv_schurInverse_sub_apply hT hK hQ hQ'
    (contDiffAt_const (c := (0 : F →L[ℝ] F))) (isInvertible_toContinuousLinearMap hu)
    (isInvertible_averageCovariance_toContinuousLinearMap hs) (by simp [h0]) u v
  have he : (fun b ↦ clm ((T b).blockFormInverse (Q b)) -
      clm ((T b).constrainedMinimiser (Q b)).adjoint ∘L clm (K b) ∘L
        clm ((T b).constrainedMinimiser (Q b))) =ᶠ[𝓝 0] fun b ↦
      (clm (T b)).schurInverse (clm (Q b)) (clm (Q b).adjoint) 0 -
        (clm (T b)).schurColift (clm (Q b)) (clm (Q b).adjoint) 0 ∘L clm (K b) ∘L
          (clm (T b)).schurLift (clm (Q b)) (clm (Q b).adjoint) 0 :=
    hsym.mono fun b hb ↦ by
      simp only [toContinuousLinearMap_adjoint_constrainedMinimiser hb,
        toContinuousLinearMap_constrainedMinimiser, toContinuousLinearMap_blockFormInverse]
  rw [he.fderiv.fderiv_eq]
  simpa only [toContinuousLinearMap_adjoint_constrainedMinimiser hsym.self_of_nhds,
    toContinuousLinearMap_constrainedMinimiser, toContinuousLinearMap_blockFormInverse,
    toContinuousLinearMap_constrainedCovariance, map_sub] using h'

/-! ### The expansion as a function of the parameter -/

section Expansion

variable {K₀ : X → E →ₗ[ℝ] E}

/-- **The constrained inverse and its expansion have the same first derivative** (Supplement
`S-eq:top-expansion`), with the operators of the quadratic term frozen at zero and any perturbation
`K₀` with `K₀ 0 = 0` in it. -/
theorem fderiv_blockFormInverse_sub
    (hT : ContDiffAt ℝ 1 (fun b ↦ clm (T b)) 0)
    (hQ : ContDiffAt ℝ 1 (fun b ↦ clm (Q b)) 0)
    (hK : ContDiffAt ℝ 1 (fun b ↦ clm (K b)) 0)
    (hK₀ : ContDiffAt ℝ 1 (fun b ↦ clm (K₀ b)) 0)
    (hu : IsUnit (T 0)) (hs : IsUnit ((T 0).averageCovariance (Q 0)))
    (hsym : ∀ᶠ b in 𝓝 0, (T b).IsSymmetric) (h0 : K 0 = 0) (h0' : K₀ 0 = 0) :
    fderiv ℝ (fun b ↦ clm ((T b - K b).blockFormInverse (Q b))) 0 =
      fderiv ℝ (fun b ↦ clm ((T b).blockFormInverse (Q b)) -
        clm ((T b).constrainedMinimiser (Q b)).adjoint ∘L clm (K b) ∘L
          clm ((T b).constrainedMinimiser (Q b)) -
        (clm ((T 0).constrainedMinimiser (Q 0)).adjoint ∘L clm (K₀ b)) ∘L
          clm ((T 0).constrainedCovariance (Q 0)) ∘L clm (K₀ b) ∘L
            clm ((T 0).constrainedMinimiser (Q 0))) 0 := by
  have hS := (hT.linearMap_blockFormInverse hQ hu hs).differentiableAt one_ne_zero
  have hH := (hT.linearMap_constrainedMinimiser hQ hu hs).differentiableAt one_ne_zero
  have hL : DifferentiableAt ℝ (fun b ↦ clm ((T b).constrainedMinimiser (Q b)).adjoint) 0 :=
    (hT.linearMap_constrainedMinimiser hQ hu hs).adjoint.differentiableAt one_ne_zero
  have hk := hK.differentiableAt one_ne_zero
  have hk₀ := hK₀.differentiableAt one_ne_zero
  have hA := (differentiableAt_const
    (clm ((T 0).constrainedMinimiser (Q 0)).adjoint)).clm_comp hk₀
  have hD := (differentiableAt_const (clm ((T 0).constrainedCovariance (Q 0)))).clm_comp
    (hk₀.clm_comp (differentiableAt_const (clm ((T 0).constrainedMinimiser (Q 0)))))
  refine ContinuousLinearMap.ext fun u ↦ ?_
  rw [fderiv_blockFormInverse_sub_apply hT hQ hK hu hs hsym h0,
    fderiv_fun_sub (hS.fun_sub (hL.clm_comp (hk.clm_comp hH))) (hA.clm_comp hD),
    fderiv_clm_comp hA hD, fderiv_fun_sub hS (hL.clm_comp (hk.clm_comp hH)),
    fderiv_clm_comp hL (hk.clm_comp hH), fderiv_clm_comp hk hH]
  simp [h0, h0', ContinuousLinearMap.compL_apply]

/-- **The constrained inverse and its expansion have the same second derivative** (Supplement
`S-eq:top-expansion`), with the operators of the quadratic term frozen at zero.  The perturbation
`K₀` in it need only have the value and the first derivative of `K` at zero. -/
theorem fderiv_fderiv_blockFormInverse_sub
    (hT : ContDiffAt ℝ 2 (fun b ↦ clm (T b)) 0)
    (hQ : ContDiffAt ℝ 2 (fun b ↦ clm (Q b)) 0)
    (hK : ContDiffAt ℝ 2 (fun b ↦ clm (K b)) 0)
    (hK₀ : ContDiffAt ℝ 2 (fun b ↦ clm (K₀ b)) 0)
    (hu : IsUnit (T 0)) (hs : IsUnit ((T 0).averageCovariance (Q 0)))
    (hsym : ∀ᶠ b in 𝓝 0, (T b).IsSymmetric) (h0 : K 0 = 0) (h0' : K₀ 0 = 0)
    (h1 : fderiv ℝ (fun b ↦ clm (K₀ b)) 0 = fderiv ℝ (fun b ↦ clm (K b)) 0) :
    fderiv ℝ (fderiv ℝ fun b ↦ clm ((T b - K b).blockFormInverse (Q b))) 0 =
      fderiv ℝ (fderiv ℝ fun b ↦ clm ((T b).blockFormInverse (Q b)) -
        clm ((T b).constrainedMinimiser (Q b)).adjoint ∘L clm (K b) ∘L
          clm ((T b).constrainedMinimiser (Q b)) -
        (clm ((T 0).constrainedMinimiser (Q 0)).adjoint ∘L clm (K₀ b)) ∘L
          clm ((T 0).constrainedCovariance (Q 0)) ∘L clm (K₀ b) ∘L
            clm ((T 0).constrainedMinimiser (Q 0))) 0 := by
  have hL : ContDiffAt ℝ 2 (fun b ↦ clm ((T b).constrainedMinimiser (Q b)).adjoint) 0 :=
    (hT.linearMap_constrainedMinimiser hQ hu hs).adjoint
  have hB := (hT.linearMap_blockFormInverse hQ hu hs).sub
    (hL.clm_comp (hK.clm_comp (hT.linearMap_constrainedMinimiser hQ hu hs)))
  have hA : ContDiffAt ℝ 2 (fun b ↦
      clm ((T 0).constrainedMinimiser (Q 0)).adjoint ∘L clm (K₀ b)) 0 :=
    contDiffAt_const.clm_comp hK₀
  have hD₁ : ContDiffAt ℝ 2 (fun b ↦
      clm (K₀ b) ∘L clm ((T 0).constrainedMinimiser (Q 0))) 0 := hK₀.clm_comp contDiffAt_const
  have hD : ContDiffAt ℝ 2 (fun b ↦ clm ((T 0).constrainedCovariance (Q 0)) ∘L
      clm (K₀ b) ∘L clm ((T 0).constrainedMinimiser (Q 0))) 0 := contDiffAt_const.clm_comp hD₁
  have hK₀' := hK₀.differentiableAt (by simp)
  refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
  rw [fderiv_fderiv_blockFormInverse_sub_apply hT hQ hK hu hs hsym h0,
    fderiv_fderiv_sub hB (hA.clm_comp hD), _root_.sub_apply, _root_.sub_apply,
    fderiv_fderiv_clm_comp_apply hA hD, fderiv_clm_comp (differentiableAt_const _) hK₀',
    fderiv_clm_comp (differentiableAt_const _) (hD₁.differentiableAt (by simp)),
    fderiv_clm_comp hK₀' (differentiableAt_const _), h1]
  simp [h0', ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_assoc, sub_sub]

/-- **Two maps which are the constrained inverse and its expansion near zero have the same first and
second derivative** (Supplement `S-eq:top-expansion`): `f = (Q (T - K)⁻¹ Qᵀ)⁻¹ - c` and
`g = (Q T⁻¹ Qᵀ)⁻¹ - Hᵀ K H - H₀ᵀ K₀ C₀ K₀ H₀ - c` near zero, for families with analytic values.  The
minimiser and the covariance are given by names `H`, `H₀`, `C₀`, so that the statement applies to
operators which are defined with other names. -/
theorem fderiv_and_fderiv_fderiv_eq_blockFormInverse_sub {H : X → F →ₗ[ℝ] E} {H₀ : F →ₗ[ℝ] E}
    {C₀ : E →ₗ[ℝ] E} {f g : X → F →L[ℝ] F} {c : F →L[ℝ] F}
    (hT : ∀ v, AnalyticAt ℝ (fun x ↦ T x v) 0) (hQ : ∀ v, AnalyticAt ℝ (fun x ↦ Q x v) 0)
    (hK : ∀ v, AnalyticAt ℝ (fun x ↦ K x v) 0) (hK₀ : ∀ v, AnalyticAt ℝ (fun x ↦ K₀ x v) 0)
    (hu : IsUnit (T 0)) (hs : IsUnit ((T 0).averageCovariance (Q 0)))
    (hsym : ∀ᶠ x in 𝓝 0, (T x).IsSymmetric) (h0 : K 0 = 0) (h0' : K₀ 0 = 0)
    (h1 : fderiv ℝ (fun x ↦ clm (K₀ x)) 0 = fderiv ℝ (fun x ↦ clm (K x)) 0)
    (hH : ∀ x, (T x).constrainedMinimiser (Q x) = H x) (hH₀ : H 0 = H₀)
    (hC₀ : (T 0).constrainedCovariance (Q 0) = C₀)
    (hf : f =ᶠ[𝓝 0] fun x ↦ clm ((T x - K x).blockFormInverse (Q x)) - c)
    (hg : g =ᶠ[𝓝 0] fun x ↦ clm ((T x).blockFormInverse (Q x)) -
      clm (H x).adjoint ∘L clm (K x) ∘L clm (H x) -
        (clm H₀.adjoint ∘L clm (K₀ x)) ∘L clm C₀ ∘L clm (K₀ x) ∘L clm H₀ - c) :
    fderiv ℝ f 0 = fderiv ℝ g 0 ∧ fderiv ℝ (fderiv ℝ f) 0 = fderiv ℝ (fderiv ℝ g) 0 := by
  have hT := (analyticAt_toContinuousLinearMap_iff.2 hT).contDiffAt (n := 2)
  have hQ := (analyticAt_toContinuousLinearMap_iff.2 hQ).contDiffAt (n := 2)
  have hK := (analyticAt_toContinuousLinearMap_iff.2 hK).contDiffAt (n := 2)
  have hK₀ := (analyticAt_toContinuousLinearMap_iff.2 hK₀).contDiffAt (n := 2)
  have d₁ := fderiv_blockFormInverse_sub (hT.of_le one_le_two) (hQ.of_le one_le_two)
    (hK.of_le one_le_two) (hK₀.of_le one_le_two) hu hs hsym h0 h0'
  have d₂ := fderiv_fderiv_blockFormInverse_sub hT hQ hK hK₀ hu hs hsym h0 h0' h1
  have e (k : X → F →L[ℝ] F) : fderiv ℝ (fun x ↦ k x - c) = fderiv ℝ k :=
    funext fun _ ↦ fderiv_sub_const c
  simp only [hH, hH₀, hC₀] at d₁ d₂
  rw [hf.fderiv.fderiv_eq, hg.fderiv.fderiv_eq, hf.fderiv_eq, hg.fderiv_eq, e, e]
  exact ⟨d₁, d₂⟩

end Expansion

end LinearMap
