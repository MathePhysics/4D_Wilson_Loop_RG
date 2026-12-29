module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.LinearMap
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.AverageInverseSq

/-!
# The covariance of an average of analytic families is analytic

For families `T(t)`, `Q(t)` of linear maps of finite-dimensional real inner product spaces,
analytic at `t₀` with `T(t₀)` invertible, the covariance of the average `Q T⁻¹ Q^*`
(`LinearMap.averageCovariance`) and the average of the squared inverse `Q T⁻² Q^*`
(`LinearMap.averageInverseSq`) are analytic at `t₀`.

The spaces are real: over `ℂ` the adjoint of a holomorphic family is antiholomorphic.

## Main statements

* `AnalyticAt.linearMap_averageCovariance`, `AnalyticAt.linearMap_averageInverseSq`.

## References

* Core (`BALABAN_CORE.tex`) `thm:propagators`(ii); Supplement (`BALABAN_SUPPLEMENT.tex`)
  `S-eq:two-brackets`.
-/

@[expose] public section

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {t₀ : E}
  {T : E → V →ₗ[ℝ] V} {Q : E → V →ₗ[ℝ] W}

/-- **The covariance of the average `Q T⁻¹ Q^*` of analytic families is analytic** where `T` is
invertible: composites, adjoints and inverses of analytic families are. -/
theorem AnalyticAt.linearMap_averageCovariance (hT : ∀ v, AnalyticAt ℝ (fun t ↦ T t v) t₀)
    (hTu : IsUnit (T t₀)) (hQ : ∀ v, AnalyticAt ℝ (fun t ↦ Q t v) t₀) (w : W) :
    AnalyticAt ℝ (fun t ↦ (T t).averageCovariance (Q t) w) t₀ :=
  .linearMap_comp hQ (.linearMap_comp (.linearMap_ringInverse hT hTu) (.linearMap_adjoint hQ)) w

/-- **The average of the squared inverse `Q T⁻² Q^*` of analytic families is analytic** where `T`
is invertible (`AnalyticAt.linearMap_averageCovariance` for `T²`). -/
theorem AnalyticAt.linearMap_averageInverseSq (hT : ∀ v, AnalyticAt ℝ (fun t ↦ T t v) t₀)
    (hTu : IsUnit (T t₀)) (hQ : ∀ v, AnalyticAt ℝ (fun t ↦ Q t v) t₀) (w : W) :
    AnalyticAt ℝ (fun t ↦ (T t).averageInverseSq (Q t) w) t₀ := by
  simp only [LinearMap.averageInverseSq_eq_averageCovariance]
  exact .linearMap_averageCovariance (.linearMap_comp hT hT) (hTu.mul hTu) hQ w
