module

public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Calculus.ContDiff.FTaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-! # The chain rule of the second order

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`, "(c): the comparison": "Differentiating twice at `0`,
`D²(𝐄̃ ∘ 𝓑)(0)[B₁, B₂] = D²𝐄̃(0)[𝓑'B₁, 𝓑'B₂] + D𝐄̃(0)[𝓑''(0)[B₁, B₂]]`."

For `g` differentiable near `x` with `Dg` differentiable at `x`, and `f` differentiable near `g(x)` with `Df` differentiable
at `g(x)`: `fderiv (f ∘ g) = (Df ∘ g)·Dg` near `x`, and the derivative of the product of the two operator-valued maps
(`fderiv_clm_comp`) gives `D²(f ∘ g)(x)[v, w] = D²f(g(x))[Dg(x)v, Dg(x)w] + Df(g(x))[D²g(x)[v, w]]`
(`iteratedFDeriv_two_comp`); for analytic maps the hypotheses hold (`iteratedFDeriv_two_comp_analytic`).
* `iteratedFDeriv_two_comp`, `iteratedFDeriv_two_comp_analytic`. -/

open Filter Topology

noncomputable section

namespace CoreLean

variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **The chain rule of the second order.** -/
theorem iteratedFDeriv_two_comp {f : F → H} {g : E → F} {x : E}
    (hf : ∀ᶠ y in 𝓝 (g x), DifferentiableAt ℂ f y) (hf2 : DifferentiableAt ℂ (fderiv ℂ f) (g x))
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ g y) (hg2 : DifferentiableAt ℂ (fderiv ℂ g) x) (v w : E) :
    iteratedFDeriv ℂ 2 (f ∘ g) x ![v, w] =
      iteratedFDeriv ℂ 2 f (g x) ![fderiv ℂ g x v, fderiv ℂ g x w] +
        fderiv ℂ f (g x) (iteratedFDeriv ℂ 2 g x ![v, w]) := by
  rw [iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have hgc : ContinuousAt g x := hg.self_of_nhds.continuousAt
  -- the first derivative of the composite near `x`
  have hEq : fderiv ℂ (f ∘ g) =ᶠ[𝓝 x] fun y => (fderiv ℂ f (g y)).comp (fderiv ℂ g y) := by
    filter_upwards [hg, hgc.eventually hf] with y hy hfy
    exact fderiv_comp y hfy hy
  rw [hEq.fderiv_eq]
  have hc : DifferentiableAt ℂ (fun y => fderiv ℂ f (g y)) x := hf2.comp x hg.self_of_nhds
  have hcd : fderiv ℂ (fun y => fderiv ℂ f (g y)) x = (fderiv ℂ (fderiv ℂ f) (g x)).comp (fderiv ℂ g x) :=
    fderiv_comp x hf2 hg.self_of_nhds
  rw [fderiv_clm_comp hc hg2, hcd]
  simp only [add_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply]
  rw [add_comm]

variable [CompleteSpace F] [CompleteSpace H]

/-- **The chain rule of the second order for analytic maps.** -/
theorem iteratedFDeriv_two_comp_analytic {f : F → H} {g : E → F} {x : E} (hf : ∀ᶠ y in 𝓝 (g x), AnalyticAt ℂ f y)
    (hg : ∀ᶠ y in 𝓝 x, AnalyticAt ℂ g y) (v w : E) :
    iteratedFDeriv ℂ 2 (f ∘ g) x ![v, w] =
      iteratedFDeriv ℂ 2 f (g x) ![fderiv ℂ g x v, fderiv ℂ g x w] +
        fderiv ℂ f (g x) (iteratedFDeriv ℂ 2 g x ![v, w]) :=
  iteratedFDeriv_two_comp (hf.mono fun _ h => h.differentiableAt) hf.self_of_nhds.fderiv.differentiableAt
    (hg.mono fun _ h => h.differentiableAt) hg.self_of_nhds.fderiv.differentiableAt v w

end CoreLean

end
