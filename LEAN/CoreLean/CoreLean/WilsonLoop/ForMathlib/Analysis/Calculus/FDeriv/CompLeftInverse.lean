module

public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Calculus.FDeriv.Comp

/-!
# Derivatives through a continuous linear map with a continuous left inverse

For a continuous linear map `L` with a continuous left inverse `P` (`Function.LeftInverse P L`),
the function `L ∘ f` is differentiable exactly where `f` is, so that `D(L ∘ f) = L ∘ Df` and
`D²(L ∘ f) = L ∘ D²f` hold at every point, with no hypothesis of differentiability: where `f` is not
differentiable both sides vanish.  These are the analogues of `ContinuousLinearEquiv.comp_fderiv`
and its relatives for a map which is only left invertible.  The example is the inclusion `ℝ → ℂ`,
with the left inverse `Complex.reCLM`: the second derivative of the complexification of a real
function is the complexification of its second derivative.

## Main statements

* `ContinuousLinearMap.comp_differentiableWithinAt_iff_of_leftInverse`,
  `ContinuousLinearMap.comp_differentiableAt_iff_of_leftInverse`: `L ∘ f` is differentiable
  exactly where `f` is.
* `ContinuousLinearMap.comp_fderivWithin_of_leftInverse`,
  `ContinuousLinearMap.comp_fderiv_of_leftInverse`: `D(L ∘ f) = L ∘ Df` at every point.
* `ContinuousLinearMap.comp_fderiv_fderiv_of_leftInverse`: `D²(L ∘ f) = L ∘ D²f` at every point.
-/

@[expose] public section

namespace ContinuousLinearMap

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E F G : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {L : F →L[𝕜] G} {P : G →L[𝕜] F} {f : E → F} {s : Set E} {x : E}

/-- **`L ∘ f` is differentiable within `s` at `x` exactly when `f` is**, for a continuous linear
map `L` with a continuous left inverse `P`. -/
theorem comp_differentiableWithinAt_iff_of_leftInverse (h : Function.LeftInverse P L) :
    DifferentiableWithinAt 𝕜 (L ∘ f) s x ↔ DifferentiableWithinAt 𝕜 f s x := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ L.differentiableAt.comp_differentiableWithinAt x hf⟩
  have := P.differentiableAt.comp_differentiableWithinAt x hf
  rwa [← Function.comp_assoc, h.comp_eq_id, Function.id_comp] at this

/-- **`L ∘ f` is differentiable at `x` exactly when `f` is**, for a continuous linear map `L` with a
continuous left inverse `P`. -/
theorem comp_differentiableAt_iff_of_leftInverse (h : Function.LeftInverse P L) :
    DifferentiableAt 𝕜 (L ∘ f) x ↔ DifferentiableAt 𝕜 f x := by
  simp_rw [← differentiableWithinAt_univ]
  exact comp_differentiableWithinAt_iff_of_leftInverse h

/-- **`D(L ∘ f) = L ∘ Df` within a set**, for a continuous linear map `L` with a continuous left
inverse, at every point of unique differentiability: where `f` is not differentiable, neither is
`L ∘ f`, and both derivatives vanish. -/
theorem comp_fderivWithin_of_leftInverse (h : Function.LeftInverse P L)
    (hs : UniqueDiffWithinAt 𝕜 s x) :
    fderivWithin 𝕜 (L ∘ f) s x = L.comp (fderivWithin 𝕜 f s x) := by
  by_cases hf : DifferentiableWithinAt 𝕜 f s x
  · exact L.fderivWithin_comp_left hf hs
  · rw [fderivWithin_zero_of_not_differentiableWithinAt hf,
      fderivWithin_zero_of_not_differentiableWithinAt
        ((comp_differentiableWithinAt_iff_of_leftInverse h).not.2 hf), comp_zero]

/-- **`D(L ∘ f) = L ∘ Df`** for a continuous linear map `L` with a continuous left inverse, at
every point. -/
theorem comp_fderiv_of_leftInverse (h : Function.LeftInverse P L) :
    fderiv 𝕜 (L ∘ f) x = L.comp (fderiv 𝕜 f x) := by
  simp_rw [← fderivWithin_univ]
  exact comp_fderivWithin_of_leftInverse h uniqueDiffWithinAt_univ

/-- **`D²(L ∘ f) = L ∘ D²f`** for a continuous linear map `L` with a continuous left inverse, at
every point: `comp_fderiv_of_leftInverse` twice, the second time for the map `A ↦ L ∘L A`, whose
left inverse is `B ↦ P ∘L B`.  Unlike `ContinuousLinearMap.fderiv_fderiv_comp_left`, no
smoothness of `f` is assumed. -/
theorem comp_fderiv_fderiv_of_leftInverse (h : Function.LeftInverse P L) :
    fderiv 𝕜 (fderiv 𝕜 (L ∘ f)) x = compL 𝕜 E F G L ∘L fderiv 𝕜 (fderiv 𝕜 f) x := by
  have hD : fderiv 𝕜 (L ∘ f) = compL 𝕜 E F G L ∘ fderiv 𝕜 f :=
    funext fun y ↦ comp_fderiv_of_leftInverse h
  rw [hD]
  refine comp_fderiv_of_leftInverse (P := compL 𝕜 E G F P) fun A ↦ ?_
  ext u
  exact h (A u)

end ContinuousLinearMap
