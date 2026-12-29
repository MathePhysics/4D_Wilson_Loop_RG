module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.DependsOn
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.TaylorIntegral
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.BilinearPiSingle

/-!
# The remainder form of a map of some of the coordinates of a product

For a map `f` on a finite product `Π i, E i` of normed spaces, the bilinear form
`𝒬_f(x, h) = 2 ∫₀¹ (1 - t) (D² f(x + t h) - D² f(x)) dt` of the remainder of order three
(`quadraticRemainderForm`) has the entries `𝒬_f(x, h)(δ_i X, δ_j Y)`, `δ_i X = Pi.single i X`, and
is their double sum (`ContinuousLinearMap.apply_apply_eq_sum_sum_single`).  If `f` depends on the
coordinates in a finite set `s` only (`DependsOn f s`), then
* `𝒬_f(x, h)` depends on the coordinates of `h` in `s` only (`dependsOn_quadraticRemainderForm`);
* it vanishes if one of its arguments vanishes on `s`
  (`quadraticRemainderForm_apply_eq_zero_of_dependsOn`,
  `quadraticRemainderForm_apply_apply_eq_zero_of_dependsOn`), so that its entries
  vanish unless `i, j ∈ s`, and it is the double sum of its entries over `s`;
* Taylor's formula of order two reads
  `f (x + h) - T₂ f = ½ Σ_{i, j ∈ s} 𝒬_f(x, h)(δ_i h(i), δ_j h(j))`
  (`taylor_remainder_two_eq_sum_quadraticRemainderForm_of_dependsOn`).

This is BALABAN_CORE.tex, lem:remainder-local(ii), (iii): the term `𝐕_g(Y; A) = f(A) - T₂ f(A)` of
a function `f` of the values of `A` at the bonds of a domain `Y` is
`½ ⟨A, 𝒬(Y; A) A⟩ = ½ Σ_{b, b' ∈ Y} 𝒬(Y; A)(b, b')(A(b), A(b'))`, with the operator
`𝒬(Y; A) = 𝒬_f(0, A)` which depends on the values of `A` in `Y` only.

## Main statements

* `quadraticRemainderForm_apply_eq_zero`, `quadraticRemainderForm_apply_apply_eq_zero`: for a map
  `f` of any normed space, `𝒬_f(x, h)` vanishes in the directions in which every second derivative
  of `f` does.
* `dependsOn_quadraticRemainderForm`, `quadraticRemainderForm_apply_eq_zero_of_dependsOn`,
  `quadraticRemainderForm_apply_apply_eq_zero_of_dependsOn`,
  `quadraticRemainderForm_apply_apply_eq_sum_of_dependsOn`,
  `taylor_remainder_two_eq_sum_quadraticRemainderForm_of_dependsOn`.

## References

* BALABAN_CORE.tex, lem:remainder-local, proof of (ii), (iii).
-/

@[expose] public section

open Finset

section Vanishing

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F]
  {f : E → F} {x h : E}

/-- **`𝒬_f(x, h) u = 0` if `D² f(y) u = 0` at every point `y`.** -/
theorem quadraticRemainderForm_apply_eq_zero {u : E}
    (hu : ∀ y, fderiv 𝕜 (fderiv 𝕜 f) y u = 0) : quadraticRemainderForm 𝕜 f x h u = 0 := by
  rw [quadraticRemainderForm]
  by_cases hΦ : IntervalIntegrable (fun t : ℝ ↦ (2 * (1 - t)) •
    (fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h) - fderiv 𝕜 (fderiv 𝕜 f) x)) MeasureTheory.volume 0 1
  · rw [ContinuousLinearMap.intervalIntegral_apply hΦ]
    simp [hu]
  · simp [intervalIntegral.integral_undef hΦ]

/-- **`𝒬_f(x, h)(u, v) = 0` if `D² f(y)(u, v) = 0` at every point `y`.** -/
theorem quadraticRemainderForm_apply_apply_eq_zero [CompleteSpace F] {u v : E}
    (huv : ∀ y, fderiv 𝕜 (fderiv 𝕜 f) y u v = 0) : quadraticRemainderForm 𝕜 f x h u v = 0 := by
  rw [quadraticRemainderForm]
  by_cases hΦ : IntervalIntegrable (fun t : ℝ ↦ (2 * (1 - t)) •
    (fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h) - fderiv 𝕜 (fderiv 𝕜 f) x)) MeasureTheory.volume 0 1
  · have hc := ((ContinuousLinearMap.apply 𝕜 F v).comp
      (ContinuousLinearMap.apply 𝕜 (E →L[𝕜] F) u)).intervalIntegral_comp_comm hΦ
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply] at hc
    rw [← hc]
    simp [huv]
  · simp [intervalIntegral.integral_undef hΦ]

end Vanishing

variable {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F]

variable [NormedSpace ℝ F] [IsScalarTower ℝ 𝕜 F] {f : (Π i, E i) → F} {s : Set ι}

/-- **The remainder form of a map of some of the coordinates is a map of the same coordinates**:
`𝒬_f(x, h)` depends on the coordinates of `h` in `s` only. -/
theorem dependsOn_quadraticRemainderForm (hf : DependsOn f s) (x : Π i, E i) :
    DependsOn (quadraticRemainderForm 𝕜 f x) s := by
  intro h h' hh
  have he : ∀ t : ℝ, fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h) =
      fderiv 𝕜 (fderiv 𝕜 f) (x + (t : 𝕜) • h') :=
    fun t ↦ (hf.fderiv 𝕜).fderiv 𝕜 fun i hi ↦ by simp [hh i hi]
  simp only [quadraticRemainderForm, he]

/-- **The remainder form of a map of some of the coordinates vanishes in the other directions,
in its first argument**: `𝒬_f(x, h) u = 0` if `u` vanishes on the coordinates which `f` reads. -/
theorem quadraticRemainderForm_apply_eq_zero_of_dependsOn (hf : DependsOn f s) (x h : Π i, E i)
    {u : Π i, E i} (hu : ∀ i ∈ s, u i = 0) : quadraticRemainderForm 𝕜 f x h u = 0 :=
  quadraticRemainderForm_apply_eq_zero fun y ↦ hf.fderiv_fderiv_apply_eq_zero_left y hu

/-- **The remainder form of a map of some of the coordinates vanishes in the other directions,
in its second argument**: `𝒬_f(x, h)(u, v) = 0` if `v` vanishes on the coordinates which `f`
reads. -/
theorem quadraticRemainderForm_apply_apply_eq_zero_of_dependsOn [CompleteSpace F]
    (hf : DependsOn f s) (x h u : Π i, E i) {v : Π i, E i} (hv : ∀ i ∈ s, v i = 0) :
    quadraticRemainderForm 𝕜 f x h u v = 0 :=
  quadraticRemainderForm_apply_apply_eq_zero fun y ↦ hf.fderiv_fderiv_apply_eq_zero_right y u hv

variable [DecidableEq ι]

/-- **The remainder form of a map of the coordinates in a finite set `s` is the double sum of its
entries over `s`**: `𝒬_f(x, h)(u, v) = Σ_{i, j ∈ s} 𝒬_f(x, h)(δ_i u(i), δ_j v(j))`. -/
theorem quadraticRemainderForm_apply_apply_eq_sum_of_dependsOn [CompleteSpace F] {s : Finset ι}
    (hf : DependsOn f s) (x h u v : Π i, E i) :
    quadraticRemainderForm 𝕜 f x h u v =
      ∑ i ∈ s, ∑ j ∈ s,
        quadraticRemainderForm 𝕜 f x h (Pi.single i (u i)) (Pi.single j (v j)) :=
  (quadraticRemainderForm 𝕜 f x h).apply_apply_eq_sum_sum_single_of_eq_zero
    (fun _ hu ↦ quadraticRemainderForm_apply_eq_zero_of_dependsOn hf x h hu)
    (fun _ _ hu ↦ quadraticRemainderForm_apply_apply_eq_zero_of_dependsOn hf x h _ hu) u v

/-- **Taylor's formula of order two for a map of the coordinates in a finite set `s`**: for `f` of
class `C²` at the points of the segment `x + [0, 1] h`,
`f (x + h) - T₂ f = ½ Σ_{i, j ∈ s} 𝒬_f(x, h)(δ_i h(i), δ_j h(j))`, with the Taylor polynomial
`T₂ f = f x + D f(x) h + ½ D² f(x)(h, h)`. BALABAN_CORE.tex, lem:remainder-local(iii):
`𝐕_g(Y; A) = ½ Σ_{b, b' ∈ Y} 𝒬(Y; A)(b, b')(A(b), A(b'))`. -/
theorem taylor_remainder_two_eq_sum_quadraticRemainderForm_of_dependsOn [CompleteSpace F]
    {s : Finset ι}
    (hf : DependsOn f s) {x h : Π i, E i}
    (hC : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt 𝕜 2 f (x + (t : 𝕜) • h)) :
    f (x + h) - f x - fderiv 𝕜 f x h - (2 : ℝ)⁻¹ • fderiv 𝕜 (fderiv 𝕜 f) x h h =
      (2 : ℝ)⁻¹ • ∑ i ∈ s, ∑ j ∈ s,
        quadraticRemainderForm 𝕜 f x h (Pi.single i (h i)) (Pi.single j (h j)) := by
  rw [taylor_remainder_two_eq_quadraticRemainderForm hC,
    quadraticRemainderForm_apply_apply_eq_sum_of_dependsOn hf]
