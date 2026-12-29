module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
# Differences of a continuous bilinear map, asymptotically

If `f₀` approximates `f` up to `O(a)` and `g₀` approximates `g` up to `O(b)`, with `f = O(c)` and
`g₀ = O(e)`, then `B(f, g)` is `B(f₀, g₀)` up to `O(|c| |b| + |a| |e|)`, from
`B(f, g) - B(f₀, g₀) = B(f, g - g₀) + B(f - f₀, g₀)` and Mathlib's
`IsBoundedBilinearMap.isBigO_comp`.  For instance, first-order approximations with errors
`O(|x|²)` of factors of order `|x|` give a second-order approximation with error `O(|x|³)`.  A
Mathlib candidate, for `Mathlib/Analysis/Normed/Operator/BoundedLinearMaps.lean`.
-/

@[expose] public section

open Asymptotics

/-- **The difference of a continuous bilinear map at two approximations**: if
`f - f₀ = O(a)`, `g - g₀ = O(b)`, `f = O(c)` and `g₀ = O(e)` along `l`, then
`B(f, g) - B(f₀, g₀) = O(|c| |b| + |a| |e|)`. -/
theorem ContinuousLinearMap.isBigO_apply_apply_sub_apply_apply {𝕜 α E F G R₁ R₂ R₃ R₄ : Type*}
    [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    [SeminormedAddCommGroup R₁] [SeminormedAddCommGroup R₂] [SeminormedAddCommGroup R₃]
    [SeminormedAddCommGroup R₄] (B : E →L[𝕜] F →L[𝕜] G) {l : Filter α} {f f₀ : α → E}
    {g g₀ : α → F} {a : α → R₁} {b : α → R₂} {c : α → R₃} {e : α → R₄}
    (hf : (fun x ↦ f x - f₀ x) =O[l] a) (hg : (fun x ↦ g x - g₀ x) =O[l] b) (hfc : f =O[l] c)
    (hge : g₀ =O[l] e) :
    (fun x ↦ B (f x) (g x) - B (f₀ x) (g₀ x)) =O[l] fun x ↦ ‖c x‖ * ‖b x‖ + ‖a x‖ * ‖e x‖ := by
  have h₁ := (B.isBoundedBilinearMap.isBigO_comp (g := f) (h := fun x ↦ g x - g₀ x)
    (l := l)).trans (hfc.norm_norm.mul hg.norm_norm)
  have h₂ := (B.isBoundedBilinearMap.isBigO_comp (g := fun x ↦ f x - f₀ x) (h := g₀)
    (l := l)).trans (hf.norm_norm.mul hge.norm_norm)
  refine (h₁.add_add h₂).congr (fun x ↦ ?_) (fun x ↦ ?_)
  · simp only [map_sub, _root_.sub_apply]
    abel
  · simp only [Real.norm_eq_abs, abs_mul, abs_norm]
