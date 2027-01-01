module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.WeakSecond
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyEstimates
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Second derivatives of pullbacks at critical points

In Supplement `lem:difference-trivial-base` (iii) and `prop:theorem-two-pullback` (i)
the nonlinear average is composed with a function whose derivative vanishes.
Only the linear part of the average enters the Hessian of the difference.

* `iteratedFDeriv_two_comp_of_fderiv_eq_zero` and its line and difference versions
  use the second-order chain rule.
* `iteratedFDeriv_two_apply_eq_zero_of_invariant` gives the Ward identity by comparing
  a two-parameter map with its restriction to the second axis.
* `iteratedFDeriv_two_add_of_eq_zero` removes two independent kernel directions.

## Implementation notes

For the real polarisation at zero, see `polarisation_comp_of_fderiv_eq_zero`,
`polarisation_add_left_of_eq_zero` and `polarisation_add_right_of_eq_zero` in
`CoreLean.WilsonLoop.Core.PolarisationComp`. The Ward identity below also gives
`polarisation_eq_zero_of_comp_eventuallyEq` in `CoreLean.WilsonLoop.Core.GaugeWard`.
-/

@[expose] public section

open Filter
open scoped Topology

section

variable {𝕜 E F H : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  [NormedAddCommGroup H] [NormedSpace 𝕜 H] {g : F → H} {Y : E → F} {x : E}

/-- At a critical point of the outer function the second derivative of the inner map
drops out of the chain rule (Supplement `lem:difference-trivial-base` (iii)). -/
theorem iteratedFDeriv_two_comp_of_fderiv_eq_zero
    (hg : ContDiffAt 𝕜 2 g (Y x)) (hY : ContDiffAt 𝕜 2 Y x)
    (hg₀ : fderiv 𝕜 g (Y x) = 0) (u v : E) :
    iteratedFDeriv 𝕜 2 (g ∘ Y) x ![u, v] =
      iteratedFDeriv 𝕜 2 g (Y x) ![fderiv 𝕜 Y x u, fderiv 𝕜 Y x v] := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    fderiv_fderiv_comp_apply hg hY, hg₀, zero_apply, add_zero]

/-- The second derivative along a line through the origin in Supplement
`lem:difference-trivial-base` (iii). -/
theorem iteratedDeriv_two_comp_line_of_fderiv_eq_zero
    (hg : ContDiffAt 𝕜 2 g (Y 0)) (hY : ContDiffAt 𝕜 2 Y 0)
    (hg₀ : fderiv 𝕜 g (Y 0) = 0) (L : E) :
    iteratedDeriv 2 (fun t : 𝕜 ↦ g (Y (t • L))) 0 =
      iteratedFDeriv 𝕜 2 g (Y 0) ![fderiv 𝕜 Y 0 L, fderiv 𝕜 Y 0 L] := by
  rw [← iteratedFDeriv_two_comp_of_fderiv_eq_zero hg hY hg₀]
  simpa only [zero_add, Function.comp_apply, iteratedFDeriv_two_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one] using
    (hg.comp 0 hY).iteratedDeriv_comp_line L (k := 2) (by simp)

/-- The pulled-back difference is stationary when both terms are stationary
(Supplement `lem:difference-trivial-base` (iii), `prop:theorem-two-pullback` (i)). -/
theorem fderiv_sub_comp_eq_zero {f : E → H} (hf : DifferentiableAt 𝕜 f x)
    (hg : DifferentiableAt 𝕜 g (Y x)) (hY : DifferentiableAt 𝕜 Y x)
    (hf₀ : fderiv 𝕜 f x = 0) (hg₀ : fderiv 𝕜 g (Y x) = 0) :
    fderiv 𝕜 (fun z ↦ f z - g (Y z)) x = 0 := by
  refine (fderiv_fun_sub hf (hg.comp x hY)).trans ?_
  rw [fderiv_comp x hg hY, hf₀, hg₀, ContinuousLinearMap.zero_comp, sub_zero]

/-- The polarised identity for the difference in Supplement `lem:difference-trivial-base`
(iii) and `prop:theorem-two-pullback` (i). Only the pulled-back term needs to be stationary. -/
theorem iteratedFDeriv_two_sub_comp_of_fderiv_eq_zero {f : E → H}
    (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g (Y x)) (hY : ContDiffAt 𝕜 2 Y x)
    (hg₀ : fderiv 𝕜 g (Y x) = 0) (u v : E) :
    iteratedFDeriv 𝕜 2 (fun z ↦ f z - g (Y z)) x ![u, v] =
      iteratedFDeriv 𝕜 2 f x ![u, v] -
        iteratedFDeriv 𝕜 2 g (Y x) ![fderiv 𝕜 Y x u, fderiv 𝕜 Y x v] := by
  rw [← iteratedFDeriv_two_comp_of_fderiv_eq_zero hg hY hg₀]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact congrArg (fun A : E →L[𝕜] E →L[𝕜] H ↦ A u v) (fderiv_fderiv_sub hf (hg.comp x hY))

/-- Ward identity of Supplement `lem:difference-trivial-base` (iii). Invariance in the
first parameter makes its tangent a null direction against the second tangent. -/
theorem iteratedFDeriv_two_apply_eq_zero_of_invariant {𝒴 : 𝕜 × 𝕜 → F}
    (hg : ContDiffAt 𝕜 2 g (𝒴 0)) (h𝒴 : ContDiffAt 𝕜 2 𝒴 0)
    (hg₀ : fderiv 𝕜 g (𝒴 0) = 0)
    (hinv : ∀ᶠ p in 𝓝 (0 : 𝕜 × 𝕜), g (𝒴 p) = g (𝒴 (0, p.2))) :
    iteratedFDeriv 𝕜 2 g (𝒴 0) ![fderiv 𝕜 𝒴 0 (1, 0), fderiv 𝕜 𝒴 0 (0, 1)] = 0 := by
  let P := (ContinuousLinearMap.inr 𝕜 𝕜 𝕜).comp (ContinuousLinearMap.snd 𝕜 𝕜 𝕜)
  have he : g ∘ 𝒴 =ᶠ[𝓝 0] fun p ↦ (g ∘ 𝒴) (P p) := hinv
  have hc : ContDiffAt 𝕜 2 (g ∘ 𝒴) (P 0) := by rw [map_zero]; exact hg.comp 0 h𝒴
  rw [← iteratedFDeriv_two_comp_of_fderiv_eq_zero hg h𝒴 hg₀,
    iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    he.fderiv.fderiv_eq, P.fderiv_fderiv_comp_right_apply hc,
    show P (1, 0) = 0 by simp [P], map_zero, zero_apply]

end

/-- Adding independent Ward directions in the two slots preserves the Hessian
(Supplement `lem:difference-trivial-base` (iii), `prop:theorem-two-pullback` (i)). -/
theorem iteratedFDeriv_two_add_of_eq_zero {𝕜 F H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup H] [NormedSpace 𝕜 H]
    {g : F → H} {x v w : F} (hg : ContDiffAt 𝕜 2 g x)
    (hv : ∀ z, iteratedFDeriv 𝕜 2 g x ![v, z] = 0)
    (hw : ∀ z, iteratedFDeriv 𝕜 2 g x ![w, z] = 0) (u u' : F) :
    iteratedFDeriv 𝕜 2 g x ![u + v, u' + w] = iteratedFDeriv 𝕜 2 g x ![u, u'] := by
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hv hw ⊢
  rw [map_add (fderiv 𝕜 (fderiv 𝕜 g) x), add_apply, hv, add_zero, map_add,
    hg.isSymmSndFDerivAt (by simp) u w, hw, add_zero]
