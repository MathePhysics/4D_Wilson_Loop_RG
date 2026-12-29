module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Strongly monotone derivatives and the minimum at a critical point

## Main statements

* `Convex.le_image_sub_of_le_fderiv_sub` gives the quadratic lower bound above the tangent
  plane. It implies `Convex.strongConvexOn_of_le_fderiv_sub`.
* `Convex.isMinOn_of_fderiv_eq_zero` makes a zero of a strongly monotone derivative the
  unique minimiser on a convex set. `Convex.isMinOn_of_gradient_eq_zero` is the gradient
  version on a real inner product space.
* `Convex.le_inner_sub_of_norm_fderiv_sub_le` gives the required monotonicity with constant
  `κ / 2` from the derivative bound used in the contraction of Core `prop:free-data`.

## Implementation notes

Upstream's `CoreLean.WalkLocal.retainedCritical_slice_strict_comparison` treats the action
on a specific lattice slice. Here the tangent estimate works on any real normed space.
Restrict to the segment, subtract the quadratic term and apply the mean value theorem.
The gradient is supplied as the vector representing the derivative, so we do not need
completeness or uniqueness of the derivative within the convex set.

## References

Core `prop:free-data`, “The second derivative” and “The contraction”.
-/

@[expose] public section

open Set
open scoped RealInnerProductSpace

namespace Convex

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Set E} {f : E → ℝ} {L : E → E →L[ℝ] ℝ} {c : ℝ}

/-- The quadratic lower bound above each tangent plane, as used at the critical point
in Core `prop:free-data`, “The contraction”. The derivative may be given within `K`. -/
theorem le_image_sub_of_le_fderiv_sub (hK : Convex ℝ K)
    (hf : ∀ z ∈ K, HasFDerivWithinAt f (L z) K z)
    (hL : ∀ u ∈ K, ∀ v ∈ K, c * ‖u - v‖ ^ 2 ≤ (L u - L v) (u - v))
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    L x (y - x) + c / 2 * ‖y - x‖ ^ 2 ≤ f y - f x := by
  let γ := (AffineMap.lineMap x y : ℝ → E)
  have hγ : MapsTo γ (Icc 0 1) K := hK.mapsTo_lineMap hx hy
  let C := c / 2 * ‖y - x‖ ^ 2
  let ψ (t : ℝ) := f (γ t) - C * (t * t)
  let ψ' (t : ℝ) := L (γ t) (y - x) - C * (t + t)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt ψ (ψ' t) (Icc 0 1) t := by
    have h₁ : HasDerivWithinAt (f ∘ γ) (L (γ t) (y - x)) (Icc 0 1) t :=
      (hf _ (hγ ht)).comp_hasDerivWithinAt t AffineMap.hasDerivWithinAt_lineMap hγ
    have h₂ := ((hasDerivAt_id' t).mul (hasDerivAt_id' t)).const_mul C
    rw [one_mul, mul_one] at h₂
    exact h₁.sub h₂.hasDerivWithinAt
  obtain ⟨t, ht, h⟩ := exists_hasDerivAt_eq_slope ψ ψ' zero_lt_one
    (fun t ht ↦ (hd t ht).continuousWithinAt)
    (fun t ht ↦ (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have htγ : γ t - x = t • (y - x) := AffineMap.lineMap_vsub_left x y t
  have hmono := hL _ (hγ (Ioo_subset_Icc_self ht)) _ hx
  rw [htγ, norm_smul_of_nonneg ht.1.le, map_smul, smul_eq_mul,
    sub_apply] at hmono
  have hle : c * t * ‖y - x‖ ^ 2 ≤ L (γ t) (y - x) - L x (y - x) := by
    apply le_of_mul_le_mul_left _ ht.1
    convert hmono using 1
    ring
  have hψ : ψ' t = f y - C - f x := by simpa [ψ, γ] using h
  unfold ψ' C at hψ
  linarith only [hle, hψ]

/-- A strongly monotone derivative gives strong convexity with the same constant.
This expresses the convexity in Core `prop:free-data`, “The contraction”, on any convex set. -/
theorem strongConvexOn_of_le_fderiv_sub (hK : Convex ℝ K)
    (hf : ∀ z ∈ K, HasFDerivWithinAt f (L z) K z)
    (hL : ∀ u ∈ K, ∀ v ∈ K, c * ‖u - v‖ ^ 2 ≤ (L u - L v) (u - v)) :
    StrongConvexOn K c f := by
  refine ⟨hK, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  have hz : z ∈ K := hK hx hy ha hb hab
  have h₁ := hK.le_image_sub_of_le_fderiv_sub hf hL hz hx
  have h₂ := hK.le_image_sub_of_le_fderiv_sub hf hL hz hy
  have hxz : x - z = b • (x - y) := by
    dsimp only [z]
    rw [show a = 1 - b by linarith]
    module
  have hyz : y - z = a • (y - x) := by
    dsimp only [z]
    rw [show b = 1 - a by linarith]
    module
  rw [hxz, map_smul, smul_eq_mul, norm_smul_of_nonneg hb] at h₁
  rw [hyz, map_smul, smul_eq_mul, norm_smul_of_nonneg ha, norm_sub_rev y x,
    ← neg_sub x y, map_neg] at h₂
  change f z ≤ a * f x + b * f y - a * b * (c / 2 * ‖x - y‖ ^ 2)
  linarith only [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb,
    congrArg (fun r ↦ r * f z) hab, congrArg (fun r ↦ r * (a * b * c * ‖x - y‖ ^ 2)) hab]

/-- A zero of a strongly monotone derivative is the unique minimiser on the convex set.
This gives the minimum in the last paragraph of “The contraction” in Core `prop:free-data`
for any real normed space, with derivatives taken within the set. -/
theorem isMinOn_of_fderiv_eq_zero (hK : Convex ℝ K)
    (hf : ∀ z ∈ K, HasFDerivWithinAt f (L z) K z) (hc : 0 < c)
    (hL : ∀ u ∈ K, ∀ v ∈ K, c * ‖u - v‖ ^ 2 ≤ (L u - L v) (u - v))
    {x : E} (hx : x ∈ K) (hx₀ : L x = 0) :
    IsMinOn f K x ∧ ∀ y ∈ K, IsMinOn f K y → y = x := by
  have hmin : IsMinOn f K x := by
    refine isMinOn_iff.mpr fun y hy ↦ sub_nonneg.mp ?_
    apply le_trans _ (hK.le_image_sub_of_le_fderiv_sub hf hL hx hy)
    rw [hx₀, zero_apply, zero_add]
    positivity
  have hstrict := (hK.strongConvexOn_of_le_fderiv_sub hf hL).strictConvexOn hc
  exact ⟨hmin, fun y hy h ↦ hstrict.eq_of_isMinOn h hmin hy hx⟩

end NormedSpace

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {K : Set S}
  {g : S → S}

/-- Core `prop:free-data`, “The contraction”. A critical point is the unique minimum
on the entire convex set, including its boundary. The gradient `g` represents the
derivative by the inner product, also in an incomplete real inner product space. -/
theorem isMinOn_of_gradient_eq_zero {Φ : S → ℝ} {c : ℝ} (hK : Convex ℝ K)
    (hΦ : ∀ z ∈ K, HasFDerivWithinAt Φ (innerSL ℝ (g z)) K z) (hc : 0 < c)
    (hg : ∀ u ∈ K, ∀ v ∈ K, c * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫)
    {x : S} (hx : x ∈ K) (hx₀ : g x = 0) :
    IsMinOn Φ K x ∧ ∀ y ∈ K, IsMinOn Φ K y → y = x := by
  refine hK.isMinOn_of_fderiv_eq_zero (L := fun z ↦ innerSL ℝ (g z)) hΦ hc ?_ hx ?_
  · intro u hu v hv
    simpa only [sub_apply, innerSL_apply_apply, inner_sub_left] using hg u hu v hv
  · rw [hx₀, map_zero]

/-- Core `prop:free-data`, “The second derivative” and the last paragraph of “The contraction”.
The derivative of the ambient gradient `F` differs from `Q` by at most `κ / 2`.
If the quadratic form of the restriction `q` of `Q` is bounded below by `κ`, the real
restriction `g` of `F` is strongly monotone with constant `κ / 2`. No symmetry is needed.
Take `𝕜 = ℂ` and `ι` the inclusion of the real slice in the complexification, or `𝕜 = ℝ`
and `ι` the identity for a bound already on the real space. -/
theorem le_inner_sub_of_norm_fderiv_sub_le {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [IsRCLikeNormedField 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedSpace 𝕜 X]
    {κ : ℝ} {F : X → X} {Q : X →L[𝕜] X} {q : S →L[ℝ] S}
    (hK : Convex ℝ K) (ι : S →ₗᵢ[ℝ] X)
    (hF : ∀ z ∈ ι '' K, DifferentiableAt 𝕜 F z)
    (hD : ∀ z ∈ ι '' K, ‖fderiv 𝕜 F z - Q‖ ≤ κ / 2)
    (hg : ∀ z ∈ K, F (ι z) = ι (g z)) (hQ : ∀ v, Q (ι v) = ι (q v))
    (hq : ∀ v, κ * ‖v‖ ^ 2 ≤ ⟪v, q v⟫) :
    ∀ u ∈ K, ∀ v ∈ K, κ / 2 * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫ := by
  intro u hu v hv
  have hconv : Convex ℝ (ι '' K) := hK.linear_image ι.toLinearMap
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le' hF hD
    (mem_image_of_mem ι hv) (mem_image_of_mem ι hu)
  rw [hg u hu, hg v hv, ← map_sub, ← map_sub, hQ, ← map_sub, ι.norm_map, ι.norm_map] at h
  have hinner := (real_inner_le_norm (u - v) (q (u - v) - (g u - g v))).trans
    (mul_le_mul_of_nonneg_left ((norm_sub_rev _ _).trans_le h) (norm_nonneg _))
  rw [inner_sub_right, real_inner_comm (g u - g v) (u - v)] at hinner
  linarith only [hinner, hq (u - v)]

end Convex
