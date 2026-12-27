module

public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.RCLike.Basic

/-!
# Weakly smooth maps at a point

A map `f : X → M` from a real normed space into a `𝕜`-module, `𝕜 = ℝ` or `ℂ`, is *weakly `C^n`
at `x`* (`WeaklyContDiffAt 𝕜 n f x`) if every `𝕜`-linear form of `f` is `C^n` at `x`: the
pointwise form of `WeaklyContDiff`, for maps which are smooth off a singular set only, such as the
symbols of inverses of differential operators off the zeros of their denominators.  No norm on `M`
enters.  The global statements of `WeaklyContDiff` are derived from the pointwise ones here
(`weaklyContDiff_iff_forall_weaklyContDiffAt`).

## Main definitions

* `WeaklyContDiffAt 𝕜 n f x`: every `𝕜`-linear form of `f` is `C^n` at `x` over `ℝ`.

## Main statements

* `WeaklyContDiffAt.add`, `.neg`, `.sub`, `.sum`, `.smul`, `.map`, `.comp_contDiffAt`: closure
  properties.
* `WeaklyContDiffAt.contDiffAt_bilin`, `WeaklyContDiffAt.bilin`,
  `WeaklyContDiffAt.linearMap_comp`: a bilinear map out of a finite-dimensional space takes weakly
  `C^n` maps at `x` to a weakly `C^n` map at `x`; in particular composites of families of linear
  maps.
* `weaklyContDiffAt_iff_contDiffAt`: into a finite-dimensional normed space, weakly `C^n` at `x`
  is `C^n` at `x`.
* `Module.Basis.sum_coord_smul`, `Module.Basis.apply_bilin_eq_sum_coord`: a vector, and a bilinear
  form, in the coordinates of a basis, the step of all the statements on finite-dimensional
  spaces here and in `WeaklyContDiff`, `WeaklyHasZeroFDerivAt`.
-/

@[expose] public section

open scoped ContDiff

section Basis

variable {R ι M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] [Fintype ι] (b : Module.Basis ι R M)

/-- **A vector is the sum of its coordinates in a basis times the basis vectors**:
`Σ_i b_i^*(m) b_i = m` (`Module.Basis.sum_repr` with the coordinate functions). -/
theorem Module.Basis.sum_coord_smul (m : M) : ∑ i, b.coord i m • b i = m := by
  simpa only [Module.Basis.coord_apply] using b.sum_repr m

/-- **A bilinear form in the coordinates of its first argument**:
`B(m, n) = Σ_i b_i^*(m) B(b_i, n)`. -/
theorem Module.Basis.apply_bilin_eq_sum_coord (B : M →ₗ[R] N →ₗ[R] R) (m : M) (n : N) :
    B m n = ∑ i, b.coord i m * B (b i) n := by
  conv_lhs => rw [← b.sum_coord_smul m]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]

end Basis

variable {𝕜 X Y M N P : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N]
  [Module 𝕜 N] [AddCommGroup P] [Module 𝕜 P] {n m : WithTop ℕ∞} {f g : X → M} {x : X}

variable (𝕜 n) in
/-- **A map weakly `C^n` at a point**: every `𝕜`-linear form of `f` is `C^n` at `x` over `ℝ`.
Into a finite-dimensional normed space this is `ContDiffAt ℝ n f x`
(`weaklyContDiffAt_iff_contDiffAt`). -/
def WeaklyContDiffAt (f : X → M) (x : X) : Prop :=
  ∀ φ : M →ₗ[𝕜] 𝕜, ContDiffAt ℝ n (fun x ↦ φ (f x)) x

theorem weaklyContDiffAt_const (c : M) : WeaklyContDiffAt 𝕜 n (fun _ : X ↦ c) x :=
  fun _ ↦ contDiffAt_const

/-- A scalar `C^n` at `x` times a constant vector is weakly `C^n` at `x`. -/
theorem ContDiffAt.weaklyContDiffAt_smul_const {c : X → 𝕜} (hc : ContDiffAt ℝ n c x) (v : M) :
    WeaklyContDiffAt 𝕜 n (fun x ↦ c x • v) x := fun φ ↦ by
  simpa only [map_smul, smul_eq_mul] using hc.mul contDiffAt_const

namespace WeaklyContDiffAt

theorem contDiffAt_apply (hf : WeaklyContDiffAt 𝕜 n f x) (φ : M →ₗ[𝕜] 𝕜) :
    ContDiffAt ℝ n (fun x ↦ φ (f x)) x :=
  hf φ

theorem of_le (hf : WeaklyContDiffAt 𝕜 n f x) (h : m ≤ n) : WeaklyContDiffAt 𝕜 m f x :=
  fun φ ↦ (hf φ).of_le h

theorem add (hf : WeaklyContDiffAt 𝕜 n f x) (hg : WeaklyContDiffAt 𝕜 n g x) :
    WeaklyContDiffAt 𝕜 n (fun x ↦ f x + g x) x := fun φ ↦ by
  simpa only [map_add] using (hf φ).add (hg φ)

theorem neg (hf : WeaklyContDiffAt 𝕜 n f x) : WeaklyContDiffAt 𝕜 n (fun x ↦ -f x) x :=
  fun φ ↦ by simpa only [map_neg] using (hf φ).neg

theorem sub (hf : WeaklyContDiffAt 𝕜 n f x) (hg : WeaklyContDiffAt 𝕜 n g x) :
    WeaklyContDiffAt 𝕜 n (fun x ↦ f x - g x) x := fun φ ↦ by
  simpa only [map_sub] using (hf φ).sub (hg φ)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → M}
    (h : ∀ i ∈ s, WeaklyContDiffAt 𝕜 n (f i) x) :
    WeaklyContDiffAt 𝕜 n (fun x ↦ ∑ i ∈ s, f i x) x := fun φ ↦ by
  simpa only [map_sum] using ContDiffAt.sum fun i hi ↦ h i hi φ

theorem smul {c : X → 𝕜} (hc : ContDiffAt ℝ n c x) (hf : WeaklyContDiffAt 𝕜 n f x) :
    WeaklyContDiffAt 𝕜 n (fun x ↦ c x • f x) x := fun φ ↦ by
  simpa only [map_smul, smul_eq_mul] using hc.mul (hf φ)

/-- A map weakly `C^n` at `g y` composed with a map `C^n` at `y`. -/
theorem comp_contDiffAt {g : Y → X} {y : Y} (hf : WeaklyContDiffAt 𝕜 n f (g y))
    (hg : ContDiffAt ℝ n g y) : WeaklyContDiffAt 𝕜 n (fun y ↦ f (g y)) y :=
  fun φ ↦ (hf φ).comp y hg

/-- `comp_contDiffAt` with the point of the outer map named, for rewriting it. -/
theorem comp_contDiffAt_of_eq {g : Y → X} {y : Y} (hf : WeaklyContDiffAt 𝕜 n f x)
    (hg : ContDiffAt ℝ n g y) (hx : g y = x) : WeaklyContDiffAt 𝕜 n (fun y ↦ f (g y)) y :=
  (hx ▸ hf).comp_contDiffAt hg

theorem map (hf : WeaklyContDiffAt 𝕜 n f x) (L : M →ₗ[𝕜] N) :
    WeaklyContDiffAt 𝕜 n (fun x ↦ L (f x)) x :=
  fun φ ↦ hf (φ ∘ₗ L)

/-- **A bilinear form out of a finite-dimensional space takes maps weakly `C^n` at `x` to a
function `C^n` at `x`**: in a basis `(b_i)` of `M`, `B(f, g) = Σ_i b_i^*(f) B(b_i, g)`. -/
theorem contDiffAt_bilin [Module.Finite 𝕜 M] {g : X → N} (B : M →ₗ[𝕜] N →ₗ[𝕜] 𝕜)
    (hf : WeaklyContDiffAt 𝕜 n f x) (hg : WeaklyContDiffAt 𝕜 n g x) :
    ContDiffAt ℝ n (fun x ↦ B (f x) (g x)) x := by
  set b := Module.finBasis 𝕜 M
  rw [funext fun x ↦ b.apply_bilin_eq_sum_coord B (f x) (g x)]
  exact ContDiffAt.sum fun i _ ↦ (hf (b.coord i)).mul (hg (B (b i)))

/-- **A bilinear map out of a finite-dimensional space takes maps weakly `C^n` at `x` to a map
weakly `C^n` at `x`.** -/
theorem bilin [Module.Finite 𝕜 M] {g : X → N} (B : M →ₗ[𝕜] N →ₗ[𝕜] P)
    (hf : WeaklyContDiffAt 𝕜 n f x) (hg : WeaklyContDiffAt 𝕜 n g x) :
    WeaklyContDiffAt 𝕜 n (fun x ↦ B (f x) (g x)) x :=
  fun φ ↦ contDiffAt_bilin (B.compr₂ φ) hf hg

/-- **The composite of families of linear maps weakly `C^n` at `x` is weakly `C^n` at `x`**, the
outer ones acting between finite-dimensional spaces. -/
theorem linearMap_comp [Module.Finite 𝕜 (N →ₗ[𝕜] P)] {f : X → N →ₗ[𝕜] P} {g : X → M →ₗ[𝕜] N}
    (hf : WeaklyContDiffAt 𝕜 n f x) (hg : WeaklyContDiffAt 𝕜 n g x) :
    WeaklyContDiffAt 𝕜 n (fun x ↦ f x ∘ₗ g x) x :=
  bilin (LinearMap.llcomp 𝕜 M N P) hf hg

/-- The products of families of endomorphisms weakly `C^n` at `x`, on a finite-dimensional
space, are weakly `C^n` at `x`. -/
theorem mul [Module.Finite 𝕜 M] {f g : X → Module.End 𝕜 M} (hf : WeaklyContDiffAt 𝕜 n f x)
    (hg : WeaklyContDiffAt 𝕜 n g x) : WeaklyContDiffAt 𝕜 n (fun x ↦ f x * g x) x :=
  linearMap_comp hf hg

end WeaklyContDiffAt

/-- **A map into a finite product is weakly `C^n` at `x` iff its components are.** -/
theorem weaklyContDiffAt_pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module 𝕜 (M i)] {f : X → ∀ i, M i} :
    WeaklyContDiffAt 𝕜 n f x ↔ ∀ i, WeaklyContDiffAt 𝕜 n (fun x ↦ f x i) x := by
  classical
  have := Fintype.ofFinite ι
  refine ⟨fun hf i ↦ hf.map (LinearMap.proj i), fun h φ ↦ ?_⟩
  have hφ (x : X) : φ (f x) = ∑ i, (φ ∘ₗ LinearMap.single 𝕜 M i) (f x i) := by
    conv_lhs => rw [← Finset.univ_sum_single (f x)]
    simp only [map_sum, LinearMap.comp_apply, LinearMap.coe_single]
  simp only [hφ]
  exact ContDiffAt.sum fun i _ ↦ h i _

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] {f : X → F}

/-- Into a finite-dimensional normed space, a map weakly `C^n` at `x` is `C^n` at `x`: it is the
sum of its coordinates in a basis times the basis vectors. -/
theorem WeaklyContDiffAt.contDiffAt (hf : WeaklyContDiffAt 𝕜 n f x) : ContDiffAt ℝ n f x := by
  set b := Module.finBasis 𝕜 F
  rw [show f = fun x ↦ ∑ i, b.coord i (f x) • b i from funext fun x ↦ (b.sum_coord_smul _).symm]
  exact ContDiffAt.sum fun i _ ↦ (hf (b.coord i)).smul contDiffAt_const

/-- A map `C^n` at `x` into a finite-dimensional normed space is weakly `C^n` at `x`: its linear
forms are continuous. -/
theorem ContDiffAt.weaklyContDiffAt (hf : ContDiffAt ℝ n f x) : WeaklyContDiffAt 𝕜 n f x :=
  fun φ ↦ ((LinearMap.toContinuousLinearMap φ).restrictScalars ℝ).contDiff.contDiffAt.comp x hf

/-- **Into a finite-dimensional normed space, weakly `C^n` at `x` is `C^n` at `x`.** -/
theorem weaklyContDiffAt_iff_contDiffAt : WeaklyContDiffAt 𝕜 n f x ↔ ContDiffAt ℝ n f x :=
  ⟨WeaklyContDiffAt.contDiffAt, ContDiffAt.weaklyContDiffAt⟩

end Normed
