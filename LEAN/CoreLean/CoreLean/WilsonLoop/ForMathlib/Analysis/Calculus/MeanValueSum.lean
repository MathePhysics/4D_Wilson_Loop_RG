module

public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# The mean value inequality along a sum of directions

`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le` bounds `‖f y - f x‖` by `C ‖y - x‖` when the
operator norm of the derivative is at most `C` on a convex set.  When `y - x` is a sum of
directions `v i` and the derivative is bounded in each direction separately,
`‖f' z (v i)‖ ≤ C i`, the same argument along the segment gives `‖f y - f x‖ ≤ Σ C i`
(`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le_sum`).  On a product `ι → E` with the
directions `Pi.single i (y i - x i)` this integrates bounds on the derivative in the directions
carried by one coordinate, as the Core does with `thm:background-field`(iv), where the derivative
of the background field in a direction carried by one bond decays away from that bond.

A Mathlib candidate, for `Mathlib/Analysis/Calculus/MeanValue.lean`, next to
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le`.
-/

@[expose] public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝕜 G : Type*}
  [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedSpace 𝕜 E] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G] {f : E → G} {s : Set E} {x y : E} {f' : E → E →L[𝕜] G}

/-- **The mean value inequality along a sum of directions**: if `f` has the derivative `f'` on a
convex set `s`, `y - x = Σ_{i ∈ t} v i` and `‖f' z (v i)‖ ≤ C i` for `z ∈ s` and `i ∈ t`, then
`‖f y - f x‖ ≤ Σ_{i ∈ t} C i`, for `x, y ∈ s`. -/
theorem Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le_sum {ι : Type*} {t : Finset ι}
    {v : ι → E} {C : ι → ℝ} (hf : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z) (hs : Convex ℝ s)
    (xs : x ∈ s) (ys : y ∈ s) (hv : ∑ i ∈ t, v i = y - x)
    (bound : ∀ z ∈ s, ∀ i ∈ t, ‖f' z (v i)‖ ≤ C i) :
    ‖f y - f x‖ ≤ ∑ i ∈ t, C i := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ G := .restrictScalars ℝ 𝕜 G
  set g := (AffineMap.lineMap x y : ℝ → E)
  have segm : MapsTo g (Icc 0 1 : Set ℝ) s := hs.mapsTo_lineMap xs ys
  have hD : ∀ τ ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (f ∘ g) (f' (g τ) (y - x)) (Icc 0 1) τ := fun τ hτ ↦ by
    simpa using ((hf (g τ) (segm hτ)).restrictScalars ℝ).comp_hasDerivWithinAt _
      AffineMap.hasDerivWithinAt_lineMap segm
  have hbound : ∀ τ ∈ Ico (0 : ℝ) 1, ‖f' (g τ) (y - x)‖ ≤ ∑ i ∈ t, C i := fun τ hτ ↦ by
    rw [← hv, map_sum]
    exact (norm_sum_le _ _).trans
      (Finset.sum_le_sum fun i hi ↦ bound _ (segm (Ico_subset_Icc_self hτ)) i hi)
  simpa [g] using norm_image_sub_le_of_norm_deriv_le_segment_01' hD hbound

/-- **The mean value inequality one coordinate at a time**: on a convex set `s` of functions
`ι → E'` containing `x` and `y`, if `f` has the derivative `f'` and its derivative in the direction
of the coordinate `i` of `y - x` is at most `C i`, `‖f' z (Pi.single i (y i - x i))‖ ≤ C i`, then
`‖f y - f x‖ ≤ Σ_i C i`. -/
theorem Convex.norm_image_sub_le_of_norm_hasFDerivWithin_single_le {ι E' : Type*} [Fintype ι]
    [DecidableEq ι] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedSpace 𝕜 E']
    {f : (ι → E') → G} {f' : (ι → E') → (ι → E') →L[𝕜] G} {s : Set (ι → E')} {x y : ι → E'}
    {C : ι → ℝ} (hf : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z) (hs : Convex ℝ s) (xs : x ∈ s)
    (ys : y ∈ s) (bound : ∀ z ∈ s, ∀ i, ‖f' z (Pi.single i (y i - x i))‖ ≤ C i) :
    ‖f y - f x‖ ≤ ∑ i, C i :=
  hs.norm_image_sub_le_of_norm_hasFDerivWithin_le_sum hf xs ys (Finset.univ_sum_single (y - x))
    fun z hz i _ ↦ bound z hz i
