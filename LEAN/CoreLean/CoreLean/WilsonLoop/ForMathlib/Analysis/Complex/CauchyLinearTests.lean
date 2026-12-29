module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.RealCauchyEstimates
public import Mathlib.Analysis.Normed.Module.RCLike.Extend

/-!
# Cauchy estimates after linear tests

The bounded extensions on a disc are those of `HasBoundedHolomorphicExtension`
(`RealCauchyEstimates.lean`).

## Main statements

* `AnalyticOnNhd.norm_apply_iteratedDeriv_le_of_ball` estimates a derivative after applying
  a complex linear map. Only the image needs a uniform bound.
* `HasBoundedHolomorphicExtension.real_dual` applies a real functional to the restriction.

## References

Cauchy's integral formula and the isometric extension of real functionals
(`StrongDual.extendRCLike`).
-/

@[expose] public section

open Metric Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] {R M : ℝ}

/-- The Cauchy estimate for a linear image, without a factor involving the operator norm. -/
theorem AnalyticOnNhd.norm_apply_iteratedDeriv_le_of_ball [CompleteSpace E]
    [CompleteSpace F]
    {g : ℂ → E} {x : ℂ} (hg : AnalyticOnNhd ℂ g (ball x R)) (hR : 0 < R) (T : E →L[ℂ] F)
    (hM : ∀ z ∈ ball x R, ‖T (g z)‖ ≤ M) (k : ℕ) :
    ‖T (iteratedDeriv k g x)‖ ≤ k.factorial * M / R ^ k := by
  have h : AnalyticOnNhd ℂ (T ∘ g) (ball x R) :=
    fun z hz ↦ (T.analyticAt _).comp (hg z hz)
  have hb := h.norm_iteratedFDeriv_apply_le_of_ball hR hM k 1
  rw [T.iteratedFDeriv_comp_left (hg x (mem_ball_self hR)).contDiffAt le_rfl] at hb
  simpa [iteratedDeriv_eq_iteratedFDeriv] using hb

/-- A real functional of a function admitting a bounded extension admits one too.
Extend the functional complex linearly and reflect its real part. -/
theorem HasBoundedHolomorphicExtension.real_dual [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
    {f : ℝ → E} {x : ℝ} (hf : HasBoundedHolomorphicExtension f x R M)
    (ℓ : StrongDual ℝ E) :
    HasBoundedHolomorphicExtension (fun t ↦ (ℓ (f t) : ℂ)) x R (‖ℓ‖ * M) := by
  obtain ⟨g, hg, hb, he⟩ := hf
  let L : StrongDual ℂ E := ℓ.extendRCLike
  have h : HasBoundedHolomorphicExtension (L ∘ f) x R (‖ℓ‖ * M) := by
    refine ⟨L ∘ g, L.differentiable.comp_differentiableOn hg, fun z hz ↦ ?_, he.fun_comp L⟩
    refine (L.le_opNorm _).trans ?_
    rw [show ‖L‖ = ‖ℓ‖ from StrongDual.norm_extendRCLike ℓ]
    exact mul_le_mul_of_nonneg_left (hb z hz) (norm_nonneg _)
  refine h.ofReal_re.congr (.of_forall fun t ↦ ?_)
  exact congrArg Complex.ofReal (StrongDual.re_extendRCLike_apply (𝕜 := ℂ) ℓ (f t))
