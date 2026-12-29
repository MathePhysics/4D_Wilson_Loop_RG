module

public import CoreLean.WilsonLoop.ForMathlib.Algebra.Group.SecondCentralDiff
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.AffineMap
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.Differentiable
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# First-order Taylor estimates by the second derivative; central second differences

Two forms of the first-order Taylor estimate `‖f y - f x - D f(x) (y - x)‖ ≤ K / 2 ‖y - x‖²`:

* `Convex.norm_image_sub_sub_le_of_lipschitzOnWith`: the derivative `f'` of `f` is `K`-Lipschitz on
  a convex set `s`, and `x, y ∈ s`;
* `norm_image_add_sub_sub_fderiv_le`: `f` is of class `C²` at the points of the segment
  `x + [0, 1] h` and its second derivative along the segment is bounded in the direction of the
  segment, `‖D² f(x + t h)(h, h)‖ ≤ C`; then `‖f (x + h) - f x - D f(x) h‖ ≤ C / 2`.  Only the
  values of `D² f` on the diagonal `(h, h)` enter, which a bound of the operator norm of `D² f`
  does not give back with the same constant in a general normed space.

The constant `1 / 2` is sharp (`f x = K x² / 2` on `ℝ`).  Both reduce to the one-variable fencing
estimate `norm_image_one_le_of_norm_deriv_le_mul`: if `ψ 0 = 0` and `‖ψ' t‖ ≤ K t` on `[0, 1)`,
then `‖ψ 1‖ ≤ K / 2`, applied to the remainder `ψ t` along the segment, whose derivative is
`(f' (x + t (y - x)) - f' x) (y - x)`.

Applied at `x + h` and at `x - h`, where the linear terms cancel, it bounds the central second
difference: `‖f (x + h) + f (x - h) - 2 f x‖ ≤ K ‖h‖²`
(`Convex.norm_secondCentralDiff_le_of_lipschitzOnWith`), and `≤ C ‖h‖²` when the second
derivative is bounded by `C` (`Convex.norm_secondCentralDiff_le_of_norm_fderiv_fderiv_le`).
This is the estimate `|Δ²F| ≤ 2|ξ|² sup|D²F|` of the Balaban supplement (proof of
`lem:infrared`, "Bounds on N"), with the better constant `1` in place of `2`.

A Mathlib candidate, for `Mathlib/Analysis/Calculus/MeanValue.lean`, next to
`Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'`.

## References

* Balaban supplement, `lem:second-order-vanishing`(a): "Taylor's theorem gives the bound"
  `‖T(p)‖ ≤ (C / 2)|p|²` from `‖D²T(q)[u, u]‖ ≤ C|u|²`.
-/

@[expose] public section

open Set

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {𝕜 G : Type*}
  [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜] [NormedSpace 𝕜 E] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- **The fencing estimate of the first-order remainder**: if `ψ` has the derivative `ψ'` on
`[0, 1]`, `ψ 0 = 0`, and `‖ψ' t‖ ≤ K t` for `t ∈ [0, 1)`, then `‖ψ 1‖ ≤ K / 2`. -/
theorem norm_image_one_le_of_norm_deriv_le_mul {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {ψ ψ' : ℝ → F} {K : ℝ}
    (hψ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt ψ (ψ' t) (Icc 0 1) t) (h₀ : ψ 0 = 0)
    (hK : ∀ t ∈ Ico (0 : ℝ) 1, ‖ψ' t‖ ≤ K * t) : ‖ψ 1‖ ≤ K / 2 := by
  have hB : ∀ t, HasDerivAt (fun t : ℝ ↦ K / 2 * (t * t)) (K * t) t := fun t ↦ by
    have h := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul (K / 2)
    convert h using 1
    ring
  have h := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hψ t ht).continuousWithinAt)
    (fun t ht ↦ (hψ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (by simp [h₀]) hB hK (right_mem_Icc.2 zero_le_one)
  simpa using h

/-- **First-order Taylor estimate for a map with a Lipschitz derivative**: if `f` has derivative
`f'` on a convex set `s` and `f'` is `K`-Lipschitz on `s`, then
`‖f y - f x - f' x (y - x)‖ ≤ K / 2 ‖y - x‖²` for `x, y ∈ s`. -/
theorem Convex.norm_image_sub_sub_le_of_lipschitzOnWith {f : E → G} {f' : E → E →L[𝕜] G}
    {K : NNReal} {s : Set E} (hs : Convex ℝ s) (hf : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z)
    (hf' : LipschitzOnWith K f' s) {x y : E} (hx : x ∈ s) (hy : y ∈ s) :
    ‖f y - f x - f' x (y - x)‖ ≤ K / 2 * ‖y - x‖ ^ 2 := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ G := .restrictScalars ℝ 𝕜 G
  set g := (AffineMap.lineMap x y : ℝ → E)
  have segm : MapsTo g (Icc 0 1) s := hs.mapsTo_lineMap hx hy
  -- the remainder along the segment and its derivative
  set ψ : ℝ → G := fun t ↦ f (g t) - f x - t • f' x (y - x)
  have hD : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt ψ (f' (g t) (y - x) - f' x (y - x)) (Icc 0 1) t := fun t ht ↦ by
    have h1 : HasDerivWithinAt (f ∘ g) (f' (g t) (y - x)) (Icc 0 1) t := by
      simpa using ((hf (g t) (segm ht)).restrictScalars ℝ).comp_hasDerivWithinAt _
        AffineMap.hasDerivWithinAt_lineMap segm
    have h2 := (h1.sub_const (f x)).sub ((hasDerivWithinAt_id t _).smul_const (f' x (y - x)))
    rw [one_smul] at h2
    exact h2
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ‖f' (g t) (y - x) - f' x (y - x)‖ ≤ K * ‖y - x‖ ^ 2 * t := fun t ht ↦ by
    rw [← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hL := hf'.dist_le_mul _ (segm (Ico_subset_Icc_self ht)) x hx
    rw [dist_lineMap_left, Real.norm_of_nonneg ht.1, dist_eq_norm, dist_eq_norm x y,
      norm_sub_rev x y] at hL
    calc ‖f' (g t) - f' x‖ * ‖y - x‖ ≤ K * (t * ‖y - x‖) * ‖y - x‖ := by gcongr
      _ = K * ‖y - x‖ ^ 2 * t := by ring
  have h := norm_image_one_le_of_norm_deriv_le_mul hD (by simp [ψ, g]) hbound
  simp only [ψ, g, AffineMap.lineMap_apply_one, one_smul] at h
  linarith

/-- **First-order Taylor estimate by the second derivative along a segment**: if `f` is of class
`C²` at the points of the segment `x + [0, 1] h` and `‖D² f(x + t h)(h, h)‖ ≤ C` there, then
`‖f (x + h) - f x - D f(x) h‖ ≤ C / 2`.  Only the second derivative in the direction `h` of the
segment enters.  Balaban supplement, `lem:second-order-vanishing`(a): "Taylor's theorem gives the
bound". -/
theorem norm_image_add_sub_sub_fderiv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {x h : E} {C : ℝ} (hf : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h))
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ (fderiv ℝ f) (x + t • h) h h‖ ≤ C) :
    ‖f (x + h) - f x - fderiv ℝ f x h‖ ≤ C / 2 := by
  have hline (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • h) h t := by
    simpa using ((hasDerivAt_id t).smul_const h).const_add x
  -- the first and second derivatives along the segment
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ f (x + s • h)) (fderiv ℝ f (x + t • h) h) t := fun t ht ↦
    ((hf t ht).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hline t)
  have hφ' : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (x + s • h) h)
      (fderiv ℝ (fderiv ℝ f) (x + t • h) h h) t := fun t ht ↦ by
    -- elaborated without the expected type, which it matches only up to unfolding `∘`
    have := ((ContinuousLinearMap.apply ℝ F h).hasFDerivAt.comp (x + t • h)
      ((hf t ht).differentiableAt_fderiv le_rfl).hasFDerivAt).comp_hasDerivAt t (hline t)
    exact this
  -- `‖D f(x + t h) h - D f(x) h‖ ≤ C t`, by the mean value inequality
  have hD : ∀ t ∈ Icc (0 : ℝ) 1, ‖fderiv ℝ f (x + t • h) h - fderiv ℝ f x h‖ ≤ C * t := by
    intro t ht
    simpa using norm_image_sub_le_of_norm_deriv_le_segment'
      (fun s hs ↦ (hφ' s hs).hasDerivWithinAt) (fun s hs ↦ hC s (Ico_subset_Icc_self hs)) t ht
  have h := norm_image_one_le_of_norm_deriv_le_mul
    (ψ := fun t : ℝ ↦ f (x + t • h) - f x - t • fderiv ℝ f x h)
    (fun t ht ↦ (((hφ t ht).sub_const (f x)).sub
      ((hasDerivAt_id t).smul_const (fderiv ℝ f x h))).hasDerivWithinAt)
    (by simp) (fun t ht ↦ by simpa using hD t (Ico_subset_Icc_self ht))
  simpa using h

/-- **The central second difference of a map with a Lipschitz derivative**: if `f` has
derivative `f'` on a convex set `s` containing `x + h` and `x - h`, and `f'` is `K`-Lipschitz on
`s`, then `‖f (x + h) + f (x - h) - 2 f x‖ ≤ K ‖h‖²`. -/
theorem Convex.norm_secondCentralDiff_le_of_lipschitzOnWith {f : E → G} {f' : E → E →L[𝕜] G}
    {K : NNReal} {s : Set E} (hs : Convex ℝ s) (hf : ∀ z ∈ s, HasFDerivWithinAt f (f' z) s z)
    (hf' : LipschitzOnWith K f' s) {x h : E} (hp : x + h ∈ s) (hm : x - h ∈ s) :
    ‖secondCentralDiff h f x‖ ≤ K * ‖h‖ ^ 2 := by
  have hx : x ∈ s := by
    convert hs hp hm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num) using 1
    module
  have hdecomp : secondCentralDiff h f x =
      (f (x + h) - f x - f' x h) + (f (x - h) - f x - f' x (-h)) := by
    rw [secondCentralDiff, map_neg, two_nsmul]
    abel
  have h₁ := hs.norm_image_sub_sub_le_of_lipschitzOnWith hf hf' hx hp
  have h₂ := hs.norm_image_sub_sub_le_of_lipschitzOnWith hf hf' hx hm
  rw [add_sub_cancel_left] at h₁
  rw [sub_sub_cancel_left, norm_neg] at h₂
  rw [hdecomp]
  linarith [norm_add_le (f (x + h) - f x - f' x h) (f (x - h) - f x - f' x (-h))]

/-- **The central second difference of a map with a bounded second derivative**: if `f` is twice
differentiable on a convex set `s` containing `x + h` and `x - h`, with
`‖D²f‖ ≤ C` on `s`, then `‖f (x + h) + f (x - h) - 2 f x‖ ≤ C ‖h‖²`. -/
theorem Convex.norm_secondCentralDiff_le_of_norm_fderiv_fderiv_le {f : E → G} {s : Set E}
    {C : ℝ} (hs : Convex ℝ s) (hf : ∀ z ∈ s, DifferentiableAt 𝕜 f z)
    (hf' : ∀ z ∈ s, DifferentiableAt 𝕜 (fderiv 𝕜 f) z)
    (bound : ∀ z ∈ s, ‖fderiv 𝕜 (fderiv 𝕜 f) z‖ ≤ C) {x h : E} (hp : x + h ∈ s)
    (hm : x - h ∈ s) : ‖secondCentralDiff h f x‖ ≤ C * ‖h‖ ^ 2 := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  have hC : 0 ≤ C := (norm_nonneg (fderiv 𝕜 (fderiv 𝕜 f) (x + h))).trans (bound _ hp)
  have hL : LipschitzOnWith ⟨C, hC⟩ (fderiv 𝕜 f) s :=
    hs.lipschitzOnWith_of_nnNorm_fderiv_le hf' fun z hz ↦ bound z hz
  exact hs.norm_secondCentralDiff_le_of_lipschitzOnWith
    (fun z hz ↦ (hf z hz).hasFDerivAt.hasFDerivWithinAt) hL hp hm
