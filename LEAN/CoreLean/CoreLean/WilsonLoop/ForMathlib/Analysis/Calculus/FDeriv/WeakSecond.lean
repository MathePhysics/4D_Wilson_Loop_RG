module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.VanishingOrder
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.SecondComp
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.FDeriv.WeakZero

/-!
# The second derivative of a map at a point, weakly

A map `f : X → M` from a real normed space into a `𝕜`-module, `𝕜 = ℝ` or `ℂ`, *weakly has the
second derivative `T` at `x`* (`WeaklyHasSecondFDerivAt 𝕜 f T x`) if it is weakly `C²` at `x`
(`WeaklyContDiffAt`) and every `𝕜`-linear form `φ` of `f` has the second derivative
`(u, v) ↦ φ (T u v)` at `x`.  No norm on `M` enters, as for `WeaklyContDiffAt` and
`WeaklyHasZeroFDerivAt`: the targets are spaces of linear maps between cells, which carry no
topology instance.

The main statement is the Leibniz rule of second order at a zero of second order: if `g`
vanishes at `x` with its derivative, then the second derivative of `B(f, g)` at `x` is
`B(f(x), D²g(x))`, the regular factor `f` frozen at `x`
(`WeaklyHasSecondFDerivAt.bilin_of_right_eq_zero`): the difference
`B(f - f(x), g)` is `O(‖y - x‖³)`, and a `C²` function which is `O(‖y - x‖³)` has the second
derivative `0` (`Asymptotics.IsBigO.fderiv_fderiv_eq_zero`).

## Main definitions

* `WeaklyHasSecondFDerivAt 𝕜 f T x`: `f` is weakly `C²` at `x` and every `𝕜`-linear form `φ` of
  `f` has the second derivative `(u, v) ↦ φ (T u v)` at `x`.

## Main statements

* `fderiv_fderiv_neg`, `fderiv_fderiv_sub`: the second derivative of a negative and of a
  difference.
* `ContDiffAt.fderiv_fderiv_eq_of_isBigO_sub`: two `C²` functions whose difference is
  `O(‖y - x‖ⁿ)`, `n > 2`, have the same second derivative at `x`.
* `WeaklyContDiffAt.fderiv_fderiv_bilin_of_right_eq_zero`: the Leibniz rule of second order at a
  zero of second order of the right factor, for the linear forms.
* `WeaklyHasSecondFDerivAt.unique`: the second derivative, weakly, is unique.
* `WeaklyHasSecondFDerivAt.map`, `.add`, `.sub`, `.neg`, `.sum`, `.const_smul`, `.smul_const`,
  `.congr_of_eventuallyEq`, `.comp_neg`, `weaklyHasSecondFDerivAt_const`,
  `weaklyHasSecondFDerivAt_pi`: closure properties.
* `WeaklyHasSecondFDerivAt.bilin_of_right_eq_zero`, `.bilin_of_left_eq_zero`,
  `.linearMap_comp_of_right_eq_zero`, `.linearMap_comp_of_left_eq_zero`: the Leibniz rule of
  second order at a zero of second order.
* `WeaklyHasSecondFDerivAt.bilin_of_eq_zero_of_right_eq_zero`,
  `.linearMap_comp_of_eq_zero_of_right_eq_zero`: the second derivative `0` of a product of a
  factor vanishing at `x` and of a factor vanishing to the second order.
* `ContDiffAt.weaklyHasSecondFDerivAt`, `WeaklyHasSecondFDerivAt.fderiv_fderiv_apply_eq`: into a
  finite-dimensional normed space, `T` is the second derivative.
-/

@[expose] public section

open Filter Asymptotics
open scoped Topology

section Strong

section Field

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f g : E → F} {x : E}

/-- The second derivative of the negative of a function. -/
theorem fderiv_fderiv_neg :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ -f y) x = -fderiv 𝕜 (fderiv 𝕜 f) x := by
  have h : (fderiv 𝕜 fun y ↦ -f y) = fun y ↦ -fderiv 𝕜 f y := funext fun y ↦ fderiv_fun_neg
  rw [h, fderiv_fun_neg]

/-- The second derivative of a difference of two functions of class `C²` at `x`. -/
theorem fderiv_fderiv_sub (hf : ContDiffAt 𝕜 2 f x) (hg : ContDiffAt 𝕜 2 g x) :
    fderiv 𝕜 (fderiv 𝕜 fun y ↦ f y - g y) x =
      fderiv 𝕜 (fderiv 𝕜 f) x - fderiv 𝕜 (fderiv 𝕜 g) x := by
  have hsub : (fun y ↦ f y - g y) = fun y ↦ f y + -g y := funext fun y ↦ sub_eq_add_neg _ _
  rw [hsub, fderiv_fderiv_add hf hg.neg, fderiv_fderiv_neg, sub_eq_add_neg]

end Field

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {f g : E → F} {x : E}

/-- **Two functions of class `C²` at `x` whose difference is `O(‖y - x‖ⁿ)`, `n > 2`, have the
same second derivative at `x`** (`Asymptotics.IsBigO.fderiv_fderiv_eq_zero`). -/
theorem ContDiffAt.fderiv_fderiv_eq_of_isBigO_sub {n : ℕ} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) (h : (fun y ↦ f y - g y) =O[𝓝 x] fun y ↦ ‖y - x‖ ^ n)
    (hn : 2 < n) : fderiv ℝ (fderiv ℝ f) x = fderiv ℝ (fderiv ℝ g) x := by
  have h0 := h.fderiv_fderiv_eq_zero hn (hf.sub hg)
  rwa [fderiv_fderiv_sub hf hg, sub_eq_zero] at h0

end Strong

variable {𝕜 X M N P : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N] [Module 𝕜 N] [AddCommGroup P] [Module 𝕜 P]
  {f : X → M} {g : X → N} {x : X}

/-! ### The Leibniz rule of second order at a zero of second order, for the linear forms -/

namespace WeaklyContDiffAt

/-- **A bilinear form of a map weakly `C¹` at `x`, less its value at `x`, and of a map vanishing
to the second order at `x`, is `O(‖y - x‖³)`**: in a basis `(b_i)` of `M`,
`B(f(y) - f(x), g(y)) = Σ_i b_i^*(f(y) - f(x)) B(b_i, g(y))`, a sum of products of a function
`O(‖y - x‖)` and of a function `O(‖y - x‖²)` (`ContDiffAt.isBigO_norm_sub_sq`). -/
theorem isBigO_bilin_sub_of_right_eq_zero [Module.Finite 𝕜 M] (B : M →ₗ[𝕜] N →ₗ[𝕜] 𝕜)
    (hf : WeaklyContDiffAt 𝕜 1 f x) (hg : WeaklyContDiffAt 𝕜 2 g x) (hg₀ : g x = 0)
    (hg₁ : WeaklyHasZeroFDerivAt 𝕜 g x) :
    (fun y ↦ B (f y) (g y) - B (f x) (g y)) =O[𝓝 x] fun y ↦ ‖y - x‖ ^ 3 := by
  set b := Module.finBasis 𝕜 M
  have hsum (y : X) : B (f y) (g y) - B (f x) (g y) =
      ∑ i, (b.coord i (f y) - b.coord i (f x)) * B (b i) (g y) := by
    rw [b.apply_bilin_eq_sum_coord B (f y), b.apply_bilin_eq_sum_coord B (f x),
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (sub_mul _ _ _).symm
  simp only [hsum]
  refine IsBigO.fun_sum fun i _ ↦ ?_
  have h₁ : (fun y ↦ b.coord i (f y) - b.coord i (f x)) =O[𝓝 x] fun y ↦ ‖y - x‖ ^ 1 := by
    have hd : DifferentiableAt ℝ (fun y ↦ b.coord i (f y)) x :=
      (hf (b.coord i)).differentiableAt one_ne_zero
    simpa only [pow_one] using hd.isBigO_sub.norm_right
  have h₂ : (fun y ↦ B (b i) (g y)) =O[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 :=
    (hg (B (b i))).isBigO_norm_sub_sq (by rw [hg₀, map_zero]) (hg₁ (B (b i))).fderiv
  simpa only [← pow_add] using h₁.mul h₂

/-- **The Leibniz rule of second order at a zero of second order of the right factor**, for the
linear forms: if `g` vanishes at `x` with its derivative, then the second derivative at `x` of
`B(f, g)` is that of `B(f(x), g)`, the regular factor frozen at `x`.  The difference is
`O(‖y - x‖³)` (`isBigO_bilin_sub_of_right_eq_zero`,
`ContDiffAt.fderiv_fderiv_eq_of_isBigO_sub`). -/
theorem fderiv_fderiv_bilin_of_right_eq_zero [Module.Finite 𝕜 M] (B : M →ₗ[𝕜] N →ₗ[𝕜] 𝕜)
    (hf : WeaklyContDiffAt 𝕜 2 f x) (hg : WeaklyContDiffAt 𝕜 2 g x) (hg₀ : g x = 0)
    (hg₁ : WeaklyHasZeroFDerivAt 𝕜 g x) :
    fderiv ℝ (fderiv ℝ fun y ↦ B (f y) (g y)) x = fderiv ℝ (fderiv ℝ fun y ↦ B (f x) (g y)) x :=
  (contDiffAt_bilin B hf hg).fderiv_fderiv_eq_of_isBigO_sub (hg (B (f x)))
    (isBigO_bilin_sub_of_right_eq_zero B (hf.of_le one_le_two) hg hg₀ hg₁) (by norm_num)

end WeaklyContDiffAt

/-! ### The predicate -/

variable (𝕜) in
/-- **A map weakly with the second derivative `T` at a point**: `f` is weakly `C²` at `x`, and
every `𝕜`-linear form `φ` of `f` has the second derivative `(u, v) ↦ φ (T u v)` at `x` over `ℝ`.
Into a finite-dimensional normed space, `T` is the second derivative of `f` at `x`
(`WeaklyHasSecondFDerivAt.fderiv_fderiv_apply_eq`, `ContDiffAt.weaklyHasSecondFDerivAt`). -/
structure WeaklyHasSecondFDerivAt (f : X → M) (T : X → X → M) (x : X) : Prop where
  /-- The map is weakly `C²` at the point. -/
  weaklyContDiffAt : WeaklyContDiffAt 𝕜 2 f x
  /-- The second derivatives of the linear forms of the map. -/
  fderiv_fderiv_apply (φ : M →ₗ[𝕜] 𝕜) (u v : X) :
    fderiv ℝ (fderiv ℝ fun y ↦ φ (f y)) x u v = φ (T u v)

/-- A constant map has the second derivative `0`. -/
theorem weaklyHasSecondFDerivAt_const (c : M) :
    WeaklyHasSecondFDerivAt 𝕜 (fun _ : X ↦ c) (fun _ _ ↦ 0) x :=
  ⟨weaklyContDiffAt_const c, fun φ u v ↦ by simp⟩

namespace WeaklyHasSecondFDerivAt

variable {T : X → X → M}

/-- **The second derivative, weakly, is unique**: the linear forms separate the points. -/
theorem unique {T' : X → X → M} (hf : WeaklyHasSecondFDerivAt 𝕜 f T x)
    (hf' : WeaklyHasSecondFDerivAt 𝕜 f T' x) (u v : X) : T u v = T' u v := by
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff 𝕜 _).1 fun φ ↦ ?_)
  rw [map_sub, ← hf.fderiv_fderiv_apply, ← hf'.fderiv_fderiv_apply, sub_self]

theorem map (hf : WeaklyHasSecondFDerivAt 𝕜 f T x) (L : M →ₗ[𝕜] N) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ L (f y)) (fun u v ↦ L (T u v)) x :=
  ⟨hf.weaklyContDiffAt.map L, fun φ u v ↦ hf.fderiv_fderiv_apply (φ ∘ₗ L) u v⟩

theorem add {f' : X → M} {T' : X → X → M} (hf : WeaklyHasSecondFDerivAt 𝕜 f T x)
    (hf' : WeaklyHasSecondFDerivAt 𝕜 f' T' x) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ f y + f' y) (fun u v ↦ T u v + T' u v) x :=
  ⟨hf.weaklyContDiffAt.add hf'.weaklyContDiffAt, fun φ u v ↦ by
    simp only [map_add]
    rw [fderiv_fderiv_add (hf.weaklyContDiffAt φ) (hf'.weaklyContDiffAt φ),
      add_apply, add_apply, hf.fderiv_fderiv_apply,
      hf'.fderiv_fderiv_apply]⟩

theorem neg (hf : WeaklyHasSecondFDerivAt 𝕜 f T x) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ -f y) (fun u v ↦ -T u v) x := by
  simpa only [LinearMap.neg_apply, LinearMap.id_apply] using hf.map (-LinearMap.id : M →ₗ[𝕜] M)

theorem sub {f' : X → M} {T' : X → X → M} (hf : WeaklyHasSecondFDerivAt 𝕜 f T x)
    (hf' : WeaklyHasSecondFDerivAt 𝕜 f' T' x) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ f y - f' y) (fun u v ↦ T u v - T' u v) x := by
  simpa only [sub_eq_add_neg] using hf.add hf'.neg

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → M} {T : ι → X → X → M}
    (h : ∀ i ∈ s, WeaklyHasSecondFDerivAt 𝕜 (f i) (T i) x) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ ∑ i ∈ s, f i y) (fun u v ↦ ∑ i ∈ s, T i u v) x :=
  ⟨WeaklyContDiffAt.sum fun i hi ↦ (h i hi).weaklyContDiffAt, fun φ u v ↦ by
    simp only [map_sum]
    rw [fderiv_fderiv_sum s fun i hi ↦ (h i hi).weaklyContDiffAt φ,
      sum_apply, sum_apply]
    exact Finset.sum_congr rfl fun i hi ↦ (h i hi).fderiv_fderiv_apply φ u v⟩

theorem const_smul (hf : WeaklyHasSecondFDerivAt 𝕜 f T x) (c : 𝕜) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ c • f y) (fun u v ↦ c • T u v) x := by
  simpa only [LinearMap.lsmul_apply] using hf.map (LinearMap.lsmul 𝕜 M c)

/-- **A scalar function with a second derivative times a constant vector.** -/
theorem smul_const {c : X → 𝕜} {T : X → X → 𝕜} (hc : WeaklyHasSecondFDerivAt 𝕜 c T x) (m : M) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ c y • m) (fun u v ↦ T u v • m) x := by
  simpa only [LinearMap.toSpanSingleton_apply] using hc.map (LinearMap.toSpanSingleton 𝕜 M m)

theorem congr_of_eventuallyEq {f' : X → M} (hf : WeaklyHasSecondFDerivAt 𝕜 f T x)
    (h : f' =ᶠ[𝓝 x] f) : WeaklyHasSecondFDerivAt 𝕜 f' T x where
  weaklyContDiffAt φ := (hf.weaklyContDiffAt φ).congr_of_eventuallyEq
    (h.mono fun y hy ↦ by simp only [hy])
  fderiv_fderiv_apply φ u v := by
    have h' : (fun y ↦ φ (f' y)) =ᶠ[𝓝 x] fun y ↦ φ (f y) := h.mono fun y hy ↦ by simp only [hy]
    rw [h'.fderiv.fderiv_eq, hf.fderiv_fderiv_apply]

/-- The second derivatives may be replaced by equal ones. -/
theorem congr_right {T' : X → X → M} (hf : WeaklyHasSecondFDerivAt 𝕜 f T x)
    (h : ∀ u v, T u v = T' u v) : WeaklyHasSecondFDerivAt 𝕜 f T' x :=
  ⟨hf.weaklyContDiffAt, fun φ u v ↦ by rw [hf.fderiv_fderiv_apply, h]⟩

/-- **The reflection of a map with a second derivative at `0`** has the same second derivative at
`0`: a quadratic form is even. -/
theorem comp_neg {T : X → X → M} (hf : WeaklyHasSecondFDerivAt 𝕜 f T 0) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ f (-y)) T 0 where
  weaklyContDiffAt := hf.weaklyContDiffAt.comp_contDiffAt_of_eq (g := fun y : X ↦ -y)
    contDiffAt_id.neg neg_zero
  fderiv_fderiv_apply φ u v := by
    have h := (-(ContinuousLinearMap.id ℝ X)).fderiv_fderiv_comp_right_apply
      (g := fun y ↦ φ (f y)) (x := 0) (by simpa using hf.weaklyContDiffAt φ) u v
    simp only [neg_apply, ContinuousLinearMap.id_apply, neg_zero, map_neg,
      neg_apply, neg_neg] at h
    rw [h, hf.fderiv_fderiv_apply]

/-- **The Leibniz rule of second order at a zero of second order of the right factor**: if `g`
vanishes at `x` with its derivative and has the second derivative `T` there, then `B(f, g)` has
the second derivative `B(f(x), T)` at `x`, for every `f` weakly `C²` at `x`
(`WeaklyContDiffAt.fderiv_fderiv_bilin_of_right_eq_zero`). -/
theorem bilin_of_right_eq_zero [Module.Finite 𝕜 M] {T : X → X → N} (B : M →ₗ[𝕜] N →ₗ[𝕜] P)
    (hf : WeaklyContDiffAt 𝕜 2 f x) (hg : WeaklyHasSecondFDerivAt 𝕜 g T x) (hg₀ : g x = 0)
    (hg₁ : WeaklyHasZeroFDerivAt 𝕜 g x) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ B (f y) (g y)) (fun u v ↦ B (f x) (T u v)) x :=
  ⟨hf.bilin B hg.weaklyContDiffAt, fun φ u v ↦ by
    have h := WeaklyContDiffAt.fderiv_fderiv_bilin_of_right_eq_zero (B.compr₂ φ) hf
      hg.weaklyContDiffAt hg₀ hg₁
    simp only [LinearMap.compr₂_apply] at h
    rw [h]
    exact hg.fderiv_fderiv_apply (φ ∘ₗ B (f x)) u v⟩

/-- **The Leibniz rule of second order at a zero of second order of the left factor**:
`bilin_of_right_eq_zero` for `B.flip`. -/
theorem bilin_of_left_eq_zero [Module.Finite 𝕜 N] (B : M →ₗ[𝕜] N →ₗ[𝕜] P)
    (hf : WeaklyHasSecondFDerivAt 𝕜 f T x) (hf₀ : f x = 0) (hf₁ : WeaklyHasZeroFDerivAt 𝕜 f x)
    (hg : WeaklyContDiffAt 𝕜 2 g x) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ B (f y) (g y)) (fun u v ↦ B (T u v) (g x)) x :=
  bilin_of_right_eq_zero B.flip hg hf hf₀ hf₁

/-- **The Leibniz rule of second order for a composite of families of linear maps at a zero of
second order of the right factor**, the left factor weakly `C²` and acting between
finite-dimensional spaces: the second derivative is `f(x) ∘ T`. -/
theorem linearMap_comp_of_right_eq_zero {f : X → N →ₗ[𝕜] P} {g : X → M →ₗ[𝕜] N}
    {T : X → X → M →ₗ[𝕜] N} [Module.Finite 𝕜 (N →ₗ[𝕜] P)] (hf : WeaklyContDiffAt 𝕜 2 f x)
    (hg : WeaklyHasSecondFDerivAt 𝕜 g T x) (hg₀ : g x = 0) (hg₁ : WeaklyHasZeroFDerivAt 𝕜 g x) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ f y ∘ₗ g y) (fun u v ↦ f x ∘ₗ T u v) x :=
  bilin_of_right_eq_zero (LinearMap.llcomp 𝕜 M N P) hf hg hg₀ hg₁

/-- **The Leibniz rule of second order for a composite of families of linear maps at a zero of
second order of the left factor**, the right factor weakly `C²` and acting between
finite-dimensional spaces: the second derivative is `T ∘ g(x)`. -/
theorem linearMap_comp_of_left_eq_zero {f : X → N →ₗ[𝕜] P} {g : X → M →ₗ[𝕜] N}
    {T : X → X → N →ₗ[𝕜] P} [Module.Finite 𝕜 (M →ₗ[𝕜] N)] (hf : WeaklyHasSecondFDerivAt 𝕜 f T x)
    (hf₀ : f x = 0) (hf₁ : WeaklyHasZeroFDerivAt 𝕜 f x) (hg : WeaklyContDiffAt 𝕜 2 g x) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ f y ∘ₗ g y) (fun u v ↦ T u v ∘ₗ g x) x :=
  bilin_of_left_eq_zero (LinearMap.llcomp 𝕜 M N P) hf hf₀ hf₁ hg

/-- **A bilinear map of a map vanishing at `x` and of a map vanishing to the second order at `x`
has the second derivative `0` at `x`**: it is `O(‖y - x‖³)`
(`WeaklyContDiffAt.isBigO_bilin_sub_of_right_eq_zero`). -/
theorem bilin_of_eq_zero_of_right_eq_zero [Module.Finite 𝕜 M] (B : M →ₗ[𝕜] N →ₗ[𝕜] P)
    (hf : WeaklyContDiffAt 𝕜 2 f x) (hf₀ : f x = 0) (hg : WeaklyContDiffAt 𝕜 2 g x)
    (hg₀ : g x = 0) (hg₁ : WeaklyHasZeroFDerivAt 𝕜 g x) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ B (f y) (g y)) (fun _ _ ↦ 0) x :=
  ⟨hf.bilin B hg, fun φ u v ↦ by
    have h := WeaklyContDiffAt.fderiv_fderiv_bilin_of_right_eq_zero (B.compr₂ φ) hf hg hg₀ hg₁
    simp only [LinearMap.compr₂_apply, hf₀, map_zero, LinearMap.zero_apply] at h
    simp [h]⟩

/-- **A composite of families of linear maps, the left one vanishing at `x` and the right one to
the second order, has the second derivative `0` at `x`.** -/
theorem linearMap_comp_of_eq_zero_of_right_eq_zero {f : X → N →ₗ[𝕜] P} {g : X → M →ₗ[𝕜] N}
    [Module.Finite 𝕜 (N →ₗ[𝕜] P)] (hf : WeaklyContDiffAt 𝕜 2 f x) (hf₀ : f x = 0)
    (hg : WeaklyContDiffAt 𝕜 2 g x) (hg₀ : g x = 0) (hg₁ : WeaklyHasZeroFDerivAt 𝕜 g x) :
    WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ f y ∘ₗ g y) (fun _ _ ↦ 0) x :=
  bilin_of_eq_zero_of_right_eq_zero (LinearMap.llcomp 𝕜 M N P) hf hf₀ hg hg₀ hg₁

end WeaklyHasSecondFDerivAt

/-- **A map into a finite product has a second derivative at `x` if its components have.** -/
theorem weaklyHasSecondFDerivAt_pi {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommGroup (M i)] [∀ i, Module 𝕜 (M i)] {f : X → ∀ i, M i} {T : X → X → ∀ i, M i}
    (h : ∀ i, WeaklyHasSecondFDerivAt 𝕜 (fun y ↦ f y i) (fun u v ↦ T u v i) x) :
    WeaklyHasSecondFDerivAt 𝕜 f T x := by
  classical
  have := Fintype.ofFinite ι
  have hf : f = fun y ↦ ∑ i, LinearMap.single 𝕜 M i (f y i) :=
    funext fun y ↦ (Finset.univ_sum_single (f y)).symm
  rw [hf]
  refine (WeaklyHasSecondFDerivAt.sum fun i _ ↦ (h i).map (LinearMap.single 𝕜 M i)).congr_right
    fun u v ↦ ?_
  simpa only [LinearMap.coe_single] using Finset.univ_sum_single (T u v)

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] {f : X → F}

/-- A map `C²` at `x` into a finite-dimensional normed space weakly has its second derivative:
its linear forms are continuous (`ContinuousLinearMap.fderiv_fderiv_comp_left_apply`). -/
theorem ContDiffAt.weaklyHasSecondFDerivAt (hf : ContDiffAt ℝ 2 f x) :
    WeaklyHasSecondFDerivAt 𝕜 f (fun u v ↦ fderiv ℝ (fderiv ℝ f) x u v) x :=
  ⟨hf.weaklyContDiffAt, fun φ u v ↦
    ((LinearMap.toContinuousLinearMap φ).restrictScalars ℝ).fderiv_fderiv_comp_left_apply hf u v⟩

/-- **Into a finite-dimensional normed space, a weak second derivative is the second
derivative**: the linear forms separate the points. -/
theorem WeaklyHasSecondFDerivAt.fderiv_fderiv_apply_eq {T : X → X → F}
    (hf : WeaklyHasSecondFDerivAt 𝕜 f T x) (u v : X) :
    fderiv ℝ (fderiv ℝ f) x u v = T u v := by
  set b := Module.finBasis 𝕜 F
  refine b.ext_elem fun i ↦ ?_
  have h := (hf.weaklyContDiffAt.contDiffAt.weaklyHasSecondFDerivAt (𝕜 := 𝕜)).fderiv_fderiv_apply
    (b.coord i) u v
  rw [hf.fderiv_fderiv_apply] at h
  simpa only [Module.Basis.coord_apply] using h.symm

end Normed
