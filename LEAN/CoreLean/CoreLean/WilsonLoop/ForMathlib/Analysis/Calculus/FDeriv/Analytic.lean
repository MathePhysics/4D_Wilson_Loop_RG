module

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Partial derivatives of analytic maps are analytic

If `f : E × F → G` is analytic at `p`, then so is its partial derivative in the second variable,
`q ↦ ∂_y f q = fderiv 𝕜 (fun y ↦ f (q.1, y)) q.2`, jointly in both variables; in particular
`x ↦ ∂_y f (x, p.2)` is analytic at `p.1`.  Near `p` the partial derivative is `q ↦ D f q ∘ inr`
(`DifferentiableAt.fderiv_comp_prodMk_right`), and `D f` is analytic there (`AnalyticAt.fderiv`).

## Main statements

* `AnalyticAt.fderiv_curry_right`: the partial derivative in the second variable is analytic
  jointly in both variables;
* `AnalyticAt.fderiv_curry_right_curry_left`: it is analytic in the first variable at a fixed
  second one.

The names follow `AnalyticAt.curry_right`, the analyticity of `f (p.1, ·)`.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [CompleteSpace G]
  {f : E × F → G} {p : E × F}

/-- **The partial derivative of an analytic map is analytic**, jointly in both variables: if `f` is
analytic at `p`, so is `q ↦ fderiv 𝕜 (fun y ↦ f (q.1, y)) q.2`. -/
theorem AnalyticAt.fderiv_curry_right (hf : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (fun q : E × F ↦ fderiv 𝕜 (fun y ↦ f (q.1, y)) q.2) p := by
  have h := (((ContinuousLinearMap.compL 𝕜 F (E × F) G).flip
    (ContinuousLinearMap.inr 𝕜 E F)).analyticAt _).comp_of_eq hf.fderiv rfl
  refine h.congr ?_
  filter_upwards [hf.eventually_analyticAt] with q hq
  exact hq.differentiableAt.fderiv_comp_prodMk_right.symm

/-- **The partial derivative of an analytic map is analytic in the first variable**: if `f` is
analytic at `p`, then `x ↦ fderiv 𝕜 (fun y ↦ f (x, y)) p.2` is analytic at `p.1`. -/
theorem AnalyticAt.fderiv_curry_right_curry_left (hf : AnalyticAt 𝕜 f p) :
    AnalyticAt 𝕜 (fun x ↦ fderiv 𝕜 (fun y ↦ f (x, y)) p.2) p.1 :=
  hf.fderiv_curry_right.curry_left
