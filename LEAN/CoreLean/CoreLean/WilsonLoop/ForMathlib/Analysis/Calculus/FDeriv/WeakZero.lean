module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.WeakAt

/-!
# Maps with a vanishing derivative at a point, weakly

A map `f : X → M` from a real normed space into a `𝕜`-module, `𝕜 = ℝ` or `ℂ`, *weakly has the
derivative `0` at `x`* (`WeaklyHasZeroFDerivAt 𝕜 f x`) if every `𝕜`-linear form of `f` has the
derivative `0` at `x`.  No norm on `M` enters.  With `f x = 0` this says that `f(y) = o(‖y - x‖)`:
the symbols of the vertices of a family vanish in this way at zero external momentum when the
family is built from a current of second order in the momentum.

The main statements are the product rules at a zero of one factor: if `g` vanishes at `x` with
the derivative `0`, then `B(f, g)` does for every `f` weakly `C¹` at `x`
(`WeaklyHasZeroFDerivAt.bilin_of_right_eq_zero`); and if `f` and `g` both vanish at `x`, then
`B(f, g)` has the derivative `0` at `x` (`WeaklyContDiffAt.weaklyHasZeroFDerivAt_bilin`).

## Main definitions

* `WeaklyHasZeroFDerivAt 𝕜 f x`: every `𝕜`-linear form of `f` has the derivative `0` at `x`.

## Main statements

* `WeaklyHasZeroFDerivAt.add`, `.neg`, `.sub`, `.sum`, `.const_smul`, `.smul_const`, `.map`,
  `.congr_of_eventuallyEq`, `weaklyHasZeroFDerivAt_const`, `weaklyHasZeroFDerivAt_pi`: closure
  properties.
* `WeaklyHasZeroFDerivAt.bilin_of_right_eq_zero`, `.bilin_of_left_eq_zero`,
  `.linearMap_comp_of_right_eq_zero`, `.linearMap_comp_of_left_eq_zero`: a bilinear map out of a
  finite-dimensional space, at a zero of the factor with the derivative `0`; all go through the
  expansion in a basis (`WeaklyHasZeroFDerivAt.of_bilin_coord`).
* `WeaklyContDiffAt.weaklyHasZeroFDerivAt_bilin`, `.weaklyHasZeroFDerivAt_linearMap_comp`: a
  bilinear map at a common zero of two maps weakly `C¹` there.
* `weaklyHasZeroFDerivAt_iff_hasFDerivAt`: into a finite-dimensional normed space, this is
  `HasFDerivAt f 0 x`.

## Implementation notes

Mathlib's `HasFDerivAt` is defined for maps into a topological vector space over `ℝ`
(`HasFDerivAt` through `isLittleOTVS`), so on a finite-dimensional `𝕜`-module `M` with its module
topology `HasFDerivAt f 0 x` would say the same as `WeaklyHasZeroFDerivAt 𝕜 f x`: there every
linear form is continuous, and `f` is the sum of its coordinates times the basis vectors.  The
weak form is kept because the targets here are spaces of linear maps between cells
(`(D → V') →ₗ[ℂ] (D' → W')`) which carry no topology instance, and a real-module structure and
topology put on them clash with the instances through which they are formed; it also matches
`WeaklyContDiffAt`, whose hypotheses it is used with.  For a normed target the bridge is
`weaklyHasZeroFDerivAt_iff_hasFDerivAt`.
-/

@[expose] public section

open scoped Topology

variable {𝕜 X M N P : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N] [AddCommGroup P] [Module 𝕜 P]
  {f : X → M} {g : X → N} {x : X}

variable (𝕜) in
/-- **A map weakly with the derivative `0` at a point**: every `𝕜`-linear form of `f` has the
derivative `0` at `x` over `ℝ`.  Into a finite-dimensional normed space this is
`HasFDerivAt f 0 x` (`weaklyHasZeroFDerivAt_iff_hasFDerivAt`). -/
def WeaklyHasZeroFDerivAt (f : X → M) (x : X) : Prop :=
  ∀ φ : M →ₗ[𝕜] 𝕜, HasFDerivAt (fun y ↦ φ (f y)) (0 : X →L[ℝ] 𝕜) x

theorem weaklyHasZeroFDerivAt_const (c : M) :
    WeaklyHasZeroFDerivAt 𝕜 (fun _ : X ↦ c) x :=
  fun _ ↦ hasFDerivAt_const _ _

namespace WeaklyHasZeroFDerivAt

theorem hasFDerivAt_apply (hf : WeaklyHasZeroFDerivAt 𝕜 f x) (φ : M →ₗ[𝕜] 𝕜) :
    HasFDerivAt (fun y ↦ φ (f y)) (0 : X →L[ℝ] 𝕜) x :=
  hf φ

theorem add {f' : X → M} (hf : WeaklyHasZeroFDerivAt 𝕜 f x) (hf' : WeaklyHasZeroFDerivAt 𝕜 f' x) :
    WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ f y + f' y) x := fun φ ↦ by
  simpa only [map_add, add_zero] using HasFDerivAt.fun_add (hf φ) (hf' φ)

theorem neg (hf : WeaklyHasZeroFDerivAt 𝕜 f x) : WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ -f y) x :=
  fun φ ↦ by simpa only [map_neg, neg_zero] using HasFDerivAt.fun_neg (hf φ)

theorem sub {f' : X → M} (hf : WeaklyHasZeroFDerivAt 𝕜 f x) (hf' : WeaklyHasZeroFDerivAt 𝕜 f' x) :
    WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ f y - f' y) x := fun φ ↦ by
  simpa only [map_sub, sub_zero] using HasFDerivAt.fun_sub (hf φ) (hf' φ)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → M}
    (h : ∀ i ∈ s, WeaklyHasZeroFDerivAt 𝕜 (f i) x) :
    WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ ∑ i ∈ s, f i y) x := fun φ ↦ by
  simpa only [map_sum, Finset.sum_const_zero] using HasFDerivAt.fun_sum fun i hi ↦ h i hi φ

theorem const_smul (hf : WeaklyHasZeroFDerivAt 𝕜 f x) (c : 𝕜) :
    WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ c • f y) x := fun φ ↦ by
  simpa only [map_smul, smul_eq_mul, smul_zero] using HasFDerivAt.const_mul (hf φ) c

/-- **A scalar function with the derivative `0` times a constant vector.** -/
theorem smul_const {c : X → 𝕜} (hc : WeaklyHasZeroFDerivAt 𝕜 c x) (v : M) :
    WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ c y • v) x := fun φ ↦ by
  simpa only [map_smul, smul_eq_mul, smul_zero, LinearMap.id_apply] using
    (hc LinearMap.id).mul_const (φ v)

theorem map (hf : WeaklyHasZeroFDerivAt 𝕜 f x) (L : M →ₗ[𝕜] N) :
    WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ L (f y)) x :=
  fun φ ↦ hf (φ ∘ₗ L)

theorem congr_of_eventuallyEq {f' : X → M} (hf : WeaklyHasZeroFDerivAt 𝕜 f x)
    (h : f' =ᶠ[𝓝 x] f) : WeaklyHasZeroFDerivAt 𝕜 f' x :=
  fun φ ↦ HasFDerivAt.congr_of_eventuallyEq (hf φ) (h.mono fun y hy ↦ by simp only [hy])

/-- **A bilinear map has the derivative `0` if the terms of its expansion in a basis have**: in a
basis `(b_i)` of `M`, `B(f, g) = Σ_i b_i^*(f) B(b_i, g)` (`Module.Basis.apply_bilin_eq_sum_coord`),
the step of the product rules below. -/
theorem of_bilin_coord [Module.Finite 𝕜 M] (B : M →ₗ[𝕜] N →ₗ[𝕜] P)
    (h : ∀ (φ : P →ₗ[𝕜] 𝕜) i, HasFDerivAt (fun y ↦ (Module.finBasis 𝕜 M).coord i (f y) *
      φ (B (Module.finBasis 𝕜 M i) (g y))) (0 : X →L[ℝ] 𝕜) x) :
    WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ B (f y) (g y)) x := fun φ ↦ by
  change HasFDerivAt (fun y ↦ B.compr₂ φ (f y) (g y)) 0 x
  rw [funext fun y ↦ (Module.finBasis 𝕜 M).apply_bilin_eq_sum_coord (B.compr₂ φ) (f y) (g y)]
  simpa only [Finset.sum_const_zero, LinearMap.compr₂_apply] using
    HasFDerivAt.fun_sum fun i _ ↦ h φ i

/-- **A bilinear map at a zero of its right factor with the derivative `0`**: if `g(x) = 0` and
`g` weakly has the derivative `0` at `x`, then so does `B(f, g)` for every `f` weakly `C¹` at
`x`: each term of the expansion `Σ_i b_i^*(f) B(b_i, g)` in a basis of `M` is the product of a
function differentiable at `x` and of a function vanishing at `x` with the derivative `0`. -/
theorem bilin_of_right_eq_zero [Module.Finite 𝕜 M] (B : M →ₗ[𝕜] N →ₗ[𝕜] P)
    (hf : WeaklyContDiffAt 𝕜 1 f x) (hg : WeaklyHasZeroFDerivAt 𝕜 g x) (hg₀ : g x = 0) :
    WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ B (f y) (g y)) x :=
  of_bilin_coord B fun φ i ↦ by
    simpa only [LinearMap.comp_apply, hg₀, map_zero, zero_smul, smul_zero, add_zero] using
      HasFDerivAt.fun_mul ((hf _).differentiableAt one_ne_zero).hasFDerivAt
        (hg (φ ∘ₗ B (Module.finBasis 𝕜 M i)))

/-- **A bilinear map at a zero of its left factor with the derivative `0`**:
`bilin_of_right_eq_zero` for `B.flip`. -/
theorem bilin_of_left_eq_zero [Module.Finite 𝕜 N] (B : M →ₗ[𝕜] N →ₗ[𝕜] P)
    (hf : WeaklyHasZeroFDerivAt 𝕜 f x) (hf₀ : f x = 0) (hg : WeaklyContDiffAt 𝕜 1 g x) :
    WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ B (f y) (g y)) x :=
  bilin_of_right_eq_zero B.flip hg hf hf₀

/-- **A composite of families of linear maps at a zero of the right factor with the derivative
`0`**, the left factor weakly `C¹` and acting between finite-dimensional spaces.  Not to be
confused with `WeaklyContDiff.linearMap_comp_right`, the composite with a constant map. -/
theorem linearMap_comp_of_right_eq_zero {f : X → N →ₗ[𝕜] P} {g : X → M →ₗ[𝕜] N}
    [Module.Finite 𝕜 (N →ₗ[𝕜] P)] (hf : WeaklyContDiffAt 𝕜 1 f x)
    (hg : WeaklyHasZeroFDerivAt 𝕜 g x) (hg₀ : g x = 0) :
    WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ f y ∘ₗ g y) x :=
  bilin_of_right_eq_zero (LinearMap.llcomp 𝕜 M N P) hf hg hg₀

/-- **A composite of families of linear maps at a zero of the left factor with the derivative
`0`**, the right factor weakly `C¹` and acting between finite-dimensional spaces. -/
theorem linearMap_comp_of_left_eq_zero {f : X → N →ₗ[𝕜] P} {g : X → M →ₗ[𝕜] N}
    [Module.Finite 𝕜 (M →ₗ[𝕜] N)] (hf : WeaklyHasZeroFDerivAt 𝕜 f x) (hf₀ : f x = 0)
    (hg : WeaklyContDiffAt 𝕜 1 g x) :
    WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ f y ∘ₗ g y) x :=
  bilin_of_left_eq_zero (LinearMap.llcomp 𝕜 M N P) hf hf₀ hg

end WeaklyHasZeroFDerivAt

namespace WeaklyContDiffAt

/-- **A bilinear map at a common zero of two maps weakly `C¹` there has the derivative `0`**:
each term of the expansion `Σ_i b_i^*(f) B(b_i, g)` in a basis of `M` is a product of two
functions differentiable at `x` and vanishing there. -/
theorem weaklyHasZeroFDerivAt_bilin [Module.Finite 𝕜 M] (B : M →ₗ[𝕜] N →ₗ[𝕜] P)
    (hf : WeaklyContDiffAt 𝕜 1 f x) (hg : WeaklyContDiffAt 𝕜 1 g x) (hf₀ : f x = 0)
    (hg₀ : g x = 0) : WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ B (f y) (g y)) x :=
  WeaklyHasZeroFDerivAt.of_bilin_coord B fun φ i ↦ by
    simpa only [LinearMap.comp_apply, hf₀, hg₀, map_zero, zero_smul, add_zero] using
      HasFDerivAt.fun_mul ((hf _).differentiableAt one_ne_zero).hasFDerivAt
        ((hg (φ ∘ₗ B (Module.finBasis 𝕜 M i))).differentiableAt one_ne_zero).hasFDerivAt

/-- **A composite of families of linear maps at a common zero, both weakly `C¹` there, has the
derivative `0`.** -/
theorem weaklyHasZeroFDerivAt_linearMap_comp {f : X → N →ₗ[𝕜] P} {g : X → M →ₗ[𝕜] N}
    [Module.Finite 𝕜 (N →ₗ[𝕜] P)] (hf : WeaklyContDiffAt 𝕜 1 f x)
    (hg : WeaklyContDiffAt 𝕜 1 g x) (hf₀ : f x = 0) (hg₀ : g x = 0) :
    WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ f y ∘ₗ g y) x :=
  weaklyHasZeroFDerivAt_bilin (LinearMap.llcomp 𝕜 M N P) hf hg hf₀ hg₀

end WeaklyContDiffAt

/-- **A map into a finite product weakly has the derivative `0` at `x` iff its components do.** -/
theorem weaklyHasZeroFDerivAt_pi {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module 𝕜 (M i)] {f : X → ∀ i, M i} :
    WeaklyHasZeroFDerivAt 𝕜 f x ↔ ∀ i, WeaklyHasZeroFDerivAt 𝕜 (fun y ↦ f y i) x := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun hf i ↦ hf.map (LinearMap.proj i), fun h φ ↦ ?_⟩
  have hφ (y : X) : φ (f y) = ∑ i, (φ ∘ₗ LinearMap.single 𝕜 M i) (f y i) := by
    conv_lhs => rw [← Finset.univ_sum_single (f y)]
    simp only [map_sum, LinearMap.comp_apply, LinearMap.coe_single]
  simp only [hφ]
  simpa only [Finset.sum_const_zero] using
    HasFDerivAt.fun_sum fun i _ ↦ h i (φ ∘ₗ LinearMap.single 𝕜 M i)

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] {f : X → F}

/-- **Into a finite-dimensional normed space, weakly having the derivative `0` at `x` is having the
derivative `0` at `x`**: `f` is the sum of its coordinates in a basis times the basis vectors, and
the linear forms are continuous. -/
theorem weaklyHasZeroFDerivAt_iff_hasFDerivAt :
    WeaklyHasZeroFDerivAt 𝕜 f x ↔ HasFDerivAt f (0 : X →L[ℝ] F) x := by
  refine ⟨fun hf ↦ ?_, fun hf φ ↦ ?_⟩
  · set b := Module.finBasis 𝕜 F
    rw [show f = fun y ↦ ∑ i, b.coord i (f y) • b i from
      funext fun y ↦ (b.sum_coord_smul _).symm]
    simpa only [ContinuousLinearMap.zero_smulRight, Finset.sum_const_zero] using
      HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        HasFDerivAt.smul_const (hf (b.coord i)) (b i)
  · simpa only [ContinuousLinearMap.comp_zero, Function.comp_def,
      ContinuousLinearMap.coe_restrictScalars', LinearMap.coe_toContinuousLinearMap'] using
      (((LinearMap.toContinuousLinearMap φ).restrictScalars ℝ).hasFDerivAt (x := f x)).comp x hf

end Normed
