module

public import Mathlib.Analysis.Calculus.ContDiff.Comp
public import Mathlib.Analysis.Calculus.FDeriv.Mul

@[expose] public section

/-!
# Differentiability near a point of a function of class `Cⁿ` at the point

A function of class `C¹` at `x` is differentiable on a neighbourhood of `x`
(`ContDiffAt.eventually_differentiableAt`), and the derivative of a function of class `C²` at `x`
is differentiable at `x` (`ContDiffAt.differentiableAt_fderiv`).  These are the two facts used to
compute a second derivative `D²f(x)` by the chain rule, for instance as a mixed partial
derivative, or as the second derivative of a composite (`fderiv_fderiv_comp_apply`).  Mathlib
candidates, for `Mathlib/Analysis/Calculus/ContDiff/Comp.lean`.
-/

open Filter
open scoped Topology

namespace ContDiffAt

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {x : E} {n : WithTop ℕ∞}

/-- A function of class `Cⁿ`, `n ≠ 0`, at `x` is differentiable on a neighbourhood of `x` (the
hypothesis of `ContDiffAt.differentiableAt`). -/
theorem eventually_differentiableAt (hf : ContDiffAt 𝕜 n f x) (hn : n ≠ 0) :
    ∀ᶠ y in 𝓝 x, DifferentiableAt 𝕜 f y :=
  ((hf.of_le (ENat.one_le_iff_ne_zero_withTop.2 hn)).eventually (by simp)).mono
    fun _ hy ↦ hy.differentiableAt one_ne_zero

/-- The derivative of a function of class `Cⁿ`, `n ≥ 2`, at `x` is differentiable at `x`. -/
theorem differentiableAt_fderiv (hf : ContDiffAt 𝕜 n f x) (hn : 2 ≤ n) :
    DifferentiableAt 𝕜 (fderiv 𝕜 f) x :=
  ((hf.of_le hn).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero

end ContDiffAt

section Comp

variable {𝕜 E F G : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **The chain rule of the second order**: for `g` of class `C²` at `x` and `f` of class `C²` at
`g x`, `D²(f ∘ g)(x)(v, w) = D²f(g x)(Dg(x) v, Dg(x) w) + Df(g x)(D²g(x)(v, w))`. -/
theorem fderiv_fderiv_comp_apply {f : F → G} {g : E → F} {x : E} (hf : ContDiffAt 𝕜 2 f (g x))
    (hg : ContDiffAt 𝕜 2 g x) (v w : E) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ g)) x v w =
      fderiv 𝕜 (fderiv 𝕜 f) (g x) (fderiv 𝕜 g x v) (fderiv 𝕜 g x w) +
        fderiv 𝕜 f (g x) (fderiv 𝕜 (fderiv 𝕜 g) x v w) := by
  -- near `x`, `D(f ∘ g)(y) = Df(g y) ∘ Dg(y)`
  have hD : fderiv 𝕜 (f ∘ g) =ᶠ[𝓝 x] fun y ↦ (fderiv 𝕜 f (g y)).comp (fderiv 𝕜 g y) := by
    filter_upwards [hg.continuousAt.tendsto.eventually
      (hf.eventually_differentiableAt (by norm_num)),
      hg.eventually_differentiableAt (by norm_num)] with y hfy hgy
    exact fderiv_comp y hfy hgy
  have hf' : HasFDerivAt (fun y ↦ fderiv 𝕜 f (g y))
      ((fderiv 𝕜 (fderiv 𝕜 f) (g x)).comp (fderiv 𝕜 g x)) x :=
    (hf.differentiableAt_fderiv le_rfl).hasFDerivAt.comp x
      (hg.differentiableAt (by norm_num)).hasFDerivAt
  rw [hD.fderiv_eq, (hf'.clm_comp (hg.differentiableAt_fderiv le_rfl).hasFDerivAt).fderiv]
  simp [add_comm]

end Comp
