module

public import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Analyticity of the application and the composition of continuous linear maps

The analytic counterparts of Mathlib's `ContDiff.clm_apply`, `ContDiff.clm_comp`,
`Differentiable.clm_apply`, `Differentiable.clm_comp`: if `T` and `v` (resp. `T` and `S`) are
analytic families of continuous linear maps and vectors (resp. of continuous linear maps), then so
is `p ↦ T p (v p)` (resp. `p ↦ T p ∘L S p`).  Both are compositions with a continuous bilinear map
(`ContinuousLinearMap.analyticAt_bilinear`).

## Main statements

* `AnalyticAt.clm_apply`, `AnalyticAt.clm_comp`.
* `AnalyticAt.abs`: the absolute value of a real analytic function is analytic where the function
  does not vanish.
-/

@[expose] public section

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {D : Type*} [NormedAddCommGroup D] [NormedSpace 𝕜 D]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
  {T : D → E →L[𝕜] F} {x : D}

/-- The application of an analytic family of continuous linear maps to an analytic family of
vectors is analytic. -/
theorem AnalyticAt.clm_apply {v : D → E} (hT : AnalyticAt 𝕜 T x) (hv : AnalyticAt 𝕜 v x) :
    AnalyticAt 𝕜 (fun p ↦ T p (v p)) x :=
  ((ContinuousLinearMap.id 𝕜 (E →L[𝕜] F)).analyticAt_bilinear (T x, v x)).comp_of_eq
    (hT.prod hv) rfl

/-- The composition of two analytic families of continuous linear maps is analytic. -/
theorem AnalyticAt.clm_comp {S : D → G →L[𝕜] E} (hT : AnalyticAt 𝕜 T x)
    (hS : AnalyticAt 𝕜 S x) : AnalyticAt 𝕜 (fun p ↦ (T p).comp (S p)) x :=
  ((ContinuousLinearMap.compL 𝕜 G E F).analyticAt_bilinear (T x, S x)).comp_of_eq (hT.prod hS) rfl

/-- **The absolute value of a real analytic function is analytic where it does not vanish**:
near such a point it is the function or its negative. -/
theorem AnalyticAt.abs {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {x : E}
    (hf : AnalyticAt ℝ f x) (h : f x ≠ 0) : AnalyticAt ℝ (fun t ↦ |f t|) x := by
  rcases h.lt_or_gt with h | h
  · exact hf.neg.congr <| (hf.continuousAt.eventually_lt continuousAt_const h).mono
      fun t ht ↦ (abs_of_neg ht).symm
  · exact hf.congr <| (continuousAt_const.eventually_lt hf.continuousAt h).mono
      fun t ht ↦ (abs_of_pos ht).symm
