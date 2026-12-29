module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Maps which approximate a linear map: from a bound of the derivative, and near the identity

A map whose derivative stays within `c` of a continuous linear map `φ` on a convex set approximates
`φ` there with the constant `c` (`Convex.approximatesLinearOn_of_norm_hasFDerivWithin_sub_le`, the
mean value inequality).  A map which approximates the identity with a constant `c < 1` is
injective (`ApproximatesLinearOn.injOn_id`, Mathlib's `ApproximatesLinearOn.injOn` for the
identity), and on a complete space it maps the closed ball of radius `ε` about `b` onto a set
containing the closed ball of radius `(1 - c) ε` about its image
(`ApproximatesLinearOn.surjOn_closedBall_id`, the quantitative inverse function theorem
`ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse` for the identity).

## Main statements

* `Convex.approximatesLinearOn_of_norm_hasFDerivWithin_sub_le`,
  `Convex.approximatesLinearOn_of_norm_fderiv_sub_le`: `‖Df - φ‖ ≤ c` on a convex set gives
  `ApproximatesLinearOn f φ s c`.
* `ApproximatesLinearOn.injOn_id`, `ApproximatesLinearOn.surjOn_closedBall_id`: a map which
  approximates the identity with a constant `c < 1` is injective, and onto a ball.
-/

@[expose] public section

open Set Metric

open scoped NNReal

namespace Convex

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace ℝ E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **A bound of the derivative gives a linear approximation** (the mean value inequality): if `f`
has the derivative `f' x` within the convex set `s` at every `x ∈ s`, with `‖f' x - φ‖ ≤ c`, then
`f` approximates `φ` on `s` with the constant `c`. -/
theorem approximatesLinearOn_of_norm_hasFDerivWithin_sub_le {f : E → F} {f' : E → E →L[𝕜] F}
    {φ : E →L[𝕜] F} {s : Set E} {c : ℝ≥0} (hs : Convex ℝ s)
    (hf : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x) (bound : ∀ x ∈ s, ‖f' x - φ‖ ≤ c) :
    ApproximatesLinearOn f φ s c :=
  fun _ hx _ hy ↦ hs.norm_image_sub_le_of_norm_hasFDerivWithin_le' hf bound hy hx

/-- **A bound of the derivative gives a linear approximation**: if `f` is differentiable on the
convex set `s` with `‖Df(x) - φ‖ ≤ c` there, then `f` approximates `φ` on `s` with the constant
`c`. -/
theorem approximatesLinearOn_of_norm_fderiv_sub_le {f : E → F} {φ : E →L[𝕜] F} {s : Set E}
    {c : ℝ≥0} (hs : Convex ℝ s) (hf : ∀ x ∈ s, DifferentiableAt 𝕜 f x)
    (bound : ∀ x ∈ s, ‖fderiv 𝕜 f x - φ‖ ≤ c) : ApproximatesLinearOn f φ s c :=
  hs.approximatesLinearOn_of_norm_hasFDerivWithin_sub_le
    (fun x hx ↦ (hf x hx).hasFDerivAt.hasFDerivWithinAt) bound

end Convex

namespace ApproximatesLinearOn

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {f : E → E} {s : Set E} {c : ℝ≥0}

/-- **A map near the identity is injective**: if `f` approximates the identity on `s` with a
constant `c < 1`, then `f` is injective on `s` (`ApproximatesLinearOn.injOn` for the identity). -/
theorem injOn_id (hf : ApproximatesLinearOn f (.id 𝕜 E) s c) (hc : c < 1) : InjOn f s := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact hf.injOn (f' := ContinuousLinearEquiv.refl 𝕜 E) (Or.inl hE)
  · exact hf.injOn (f' := ContinuousLinearEquiv.refl 𝕜 E) (Or.inr (by simpa using hc))

/-- **A map near the identity is onto a ball**: if `f` approximates the identity on `s`, a set
containing the closed ball of radius `ε` about `b`, with a constant `c`, then the image of that
ball contains the closed ball of radius `(1 - c) ε` about `f b`, in a complete space.  The general
form is `ApproximatesLinearOn.surjOn_closedBall_of_nonlinearRightInverse` (for a continuous linear
equivalence, with `ContinuousLinearEquiv.toNonlinearRightInverse`); here the right inverse is the
identity with the constant `1`, also on the trivial space. -/
theorem surjOn_closedBall_id [CompleteSpace E] (hf : ApproximatesLinearOn f (.id 𝕜 E) s c)
    {ε : ℝ} {b : E} (ε0 : 0 ≤ ε) (hε : closedBall b ε ⊆ s) :
    SurjOn f (closedBall b ε) (closedBall (f b) ((1 - c) * ε)) := by
  have h := hf.surjOn_closedBall_of_nonlinearRightInverse
    ⟨id, 1, fun y ↦ by simp, fun _ ↦ rfl⟩ ε0 hε
  simpa using h

end ApproximatesLinearOn
