module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.WeakAt
public import Mathlib.Topology.Algebra.Module.ModuleTopology

/-!
# Weakly smooth maps

A map `f : X → M` from a real normed space into a `𝕜`-module, `𝕜 = ℝ` or `ℂ`, is *weakly `C^n`*
(`WeaklyContDiff 𝕜 n f`) if every `𝕜`-linear form of `f` is `C^n`.  No norm on `M` enters, so
the notion applies to spaces of linear maps between modules which carry no norm, or a norm which
is only a scoped instance.  When `M` is finite-dimensional and normed, it is the smoothness of `f`
(`weaklyContDiff_iff_contDiff`); when `M` is finite-dimensional with its module topology, a weakly
`C^n` map is continuous, and the weakly `C^0` maps are the continuous ones
(`weaklyContDiff_zero_iff_continuous`).

The notion is meant for finite-dimensional `M`, where it asks for no norm or topology on `M`.  The
linear forms are all the algebraic ones, not only the continuous ones for some topology, so in
infinite dimensions it is much stronger than the weak smoothness of functional analysis.

The weakly `C^n` maps are closed under sums, products by `C^n` scalars, linear maps, and bilinear
maps out of a finite-dimensional space (`WeaklyContDiff.bilin`); in particular the composite of
two weakly `C^n` families of linear maps is weakly `C^n` (`WeaklyContDiff.linearMap_comp`).  A map
is weakly `C^n` iff it is weakly `C^n` at every point
(`weaklyContDiff_iff_forall_weaklyContDiffAt`), and the statements on bilinear maps, products and
normed spaces are those of `WeaklyContDiffAt`.

## Main definitions

* `WeaklyContDiff 𝕜 n f`: every `𝕜`-linear form of `f` is `C^n` over `ℝ`.

## Main statements

* `weaklyContDiff_iff_forall_weaklyContDiffAt`: weakly `C^n` is weakly `C^n` at every point.
* `WeaklyContDiff.add`, `.neg`, `.sub`, `.sum`, `.smul`, `.map`, `.comp_contDiff`: closure
  properties.
* `WeaklyContDiff.contDiff_bilin`, `WeaklyContDiff.bilin`, `WeaklyContDiff.linearMap_comp`: a
  bilinear map out of a finite-dimensional space takes weakly `C^n` maps to weakly `C^n` maps.
* `weaklyContDiff_iff_contDiff`: into a finite-dimensional normed space, weakly `C^n` is `C^n`.
* `WeaklyContDiff.isBigO_toContinuousLinearMap_sub`,
  `WeaklyContDiff.isBigO_toContinuousLinearMap_of_eq_zero`: a weakly `C¹` family of linear maps
  between finite-dimensional normed spaces is, in operator norm, `O` of the distance to a point
  near that point.
* `WeaklyContDiff.continuous`, `weaklyContDiff_zero_iff_continuous`: into a finite-dimensional
  space with its module topology, a weakly `C^n` map is continuous, and weakly `C^0` is continuous.
-/

@[expose] public section

open scoped ContDiff

variable {𝕜 X Y M N P : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [AddCommGroup M] [Module 𝕜 M] [AddCommGroup N]
  [Module 𝕜 N] [AddCommGroup P] [Module 𝕜 P] {n m : WithTop ℕ∞} {f g : X → M}

variable (𝕜 n) in
/-- **A weakly `C^n` map**: every `𝕜`-linear form of `f` is `C^n` over `ℝ`.  Into a
finite-dimensional normed space this is `ContDiff ℝ n f` (`weaklyContDiff_iff_contDiff`).

The notion is meant for finite-dimensional `M`: the forms are all the algebraic linear forms, so
in infinite dimensions it is much stronger than smoothness against the continuous linear forms. -/
def WeaklyContDiff (f : X → M) : Prop :=
  ∀ φ : M →ₗ[𝕜] 𝕜, ContDiff ℝ n fun x ↦ φ (f x)

theorem WeaklyContDiff.weaklyContDiffAt (hf : WeaklyContDiff 𝕜 n f) (x : X) :
    WeaklyContDiffAt 𝕜 n f x :=
  fun φ ↦ (hf φ).contDiffAt

/-- **A map is weakly `C^n` iff it is weakly `C^n` at every point.** -/
theorem weaklyContDiff_iff_forall_weaklyContDiffAt :
    WeaklyContDiff 𝕜 n f ↔ ∀ x, WeaklyContDiffAt 𝕜 n f x :=
  ⟨WeaklyContDiff.weaklyContDiffAt, fun h φ ↦ contDiff_iff_contDiffAt.2 fun x ↦ h x φ⟩

theorem weaklyContDiff_const (c : M) : WeaklyContDiff 𝕜 n fun _ : X ↦ c :=
  fun _ ↦ contDiff_const

/-- A `C^n` scalar times a constant vector is weakly `C^n`. -/
theorem ContDiff.weaklyContDiff_smul_const {c : X → 𝕜} (hc : ContDiff ℝ n c) (v : M) :
    WeaklyContDiff 𝕜 n fun x ↦ c x • v := fun φ ↦ by
  simpa only [map_smul, smul_eq_mul] using hc.mul contDiff_const

namespace WeaklyContDiff

theorem contDiff_apply (hf : WeaklyContDiff 𝕜 n f) (φ : M →ₗ[𝕜] 𝕜) :
    ContDiff ℝ n fun x ↦ φ (f x) :=
  hf φ

theorem of_le (hf : WeaklyContDiff 𝕜 n f) (h : m ≤ n) : WeaklyContDiff 𝕜 m f :=
  fun φ ↦ (hf φ).of_le h

theorem add (hf : WeaklyContDiff 𝕜 n f) (hg : WeaklyContDiff 𝕜 n g) :
    WeaklyContDiff 𝕜 n fun x ↦ f x + g x := fun φ ↦ by
  simpa only [map_add] using (hf φ).add (hg φ)

theorem neg (hf : WeaklyContDiff 𝕜 n f) : WeaklyContDiff 𝕜 n fun x ↦ -f x := fun φ ↦ by
  simpa only [map_neg] using (hf φ).neg

theorem sub (hf : WeaklyContDiff 𝕜 n f) (hg : WeaklyContDiff 𝕜 n g) :
    WeaklyContDiff 𝕜 n fun x ↦ f x - g x := fun φ ↦ by
  simpa only [map_sub] using (hf φ).sub (hg φ)

theorem sum {ι : Type*} {s : Finset ι} {f : ι → X → M} (h : ∀ i ∈ s, WeaklyContDiff 𝕜 n (f i)) :
    WeaklyContDiff 𝕜 n fun x ↦ ∑ i ∈ s, f i x := fun φ ↦ by
  simpa only [map_sum] using ContDiff.sum fun i hi ↦ h i hi φ

theorem smul {c : X → 𝕜} (hc : ContDiff ℝ n c) (hf : WeaklyContDiff 𝕜 n f) :
    WeaklyContDiff 𝕜 n fun x ↦ c x • f x := fun φ ↦ by
  simpa only [map_smul, smul_eq_mul] using hc.mul (hf φ)

theorem comp_contDiff {g : Y → X} (hf : WeaklyContDiff 𝕜 n f) (hg : ContDiff ℝ n g) :
    WeaklyContDiff 𝕜 n fun y ↦ f (g y) :=
  fun φ ↦ (hf φ).comp hg

theorem map (hf : WeaklyContDiff 𝕜 n f) (L : M →ₗ[𝕜] N) : WeaklyContDiff 𝕜 n fun x ↦ L (f x) :=
  fun φ ↦ hf (φ ∘ₗ L)

/-- A weakly `C^n` family of linear maps composed on the right with a fixed linear map. -/
theorem linearMap_comp_right {f : X → N →ₗ[𝕜] P} (hf : WeaklyContDiff 𝕜 n f) (g : M →ₗ[𝕜] N) :
    WeaklyContDiff 𝕜 n fun x ↦ f x ∘ₗ g :=
  hf.map (LinearMap.lcomp 𝕜 P g)

/-- A weakly `C^n` family of linear maps composed on the left with a fixed linear map. -/
theorem linearMap_comp_left {g : X → M →ₗ[𝕜] N} (f : N →ₗ[𝕜] P) (hg : WeaklyContDiff 𝕜 n g) :
    WeaklyContDiff 𝕜 n fun x ↦ f ∘ₗ g x :=
  hg.map (LinearMap.llcomp 𝕜 M N P f)

/-- **A bilinear form out of a finite-dimensional space takes weakly `C^n` maps to a `C^n`
function** (`WeaklyContDiffAt.contDiffAt_bilin` at each point). -/
theorem contDiff_bilin [Module.Finite 𝕜 M] {g : X → N} (B : M →ₗ[𝕜] N →ₗ[𝕜] 𝕜)
    (hf : WeaklyContDiff 𝕜 n f) (hg : WeaklyContDiff 𝕜 n g) :
    ContDiff ℝ n fun x ↦ B (f x) (g x) :=
  contDiff_iff_contDiffAt.2 fun x ↦
    (hf.weaklyContDiffAt x).contDiffAt_bilin B (hg.weaklyContDiffAt x)

/-- **A bilinear map out of a finite-dimensional space takes weakly `C^n` maps to a weakly `C^n`
map.** -/
theorem bilin [Module.Finite 𝕜 M] {g : X → N} (B : M →ₗ[𝕜] N →ₗ[𝕜] P)
    (hf : WeaklyContDiff 𝕜 n f) (hg : WeaklyContDiff 𝕜 n g) :
    WeaklyContDiff 𝕜 n fun x ↦ B (f x) (g x) :=
  fun φ ↦ contDiff_bilin (B.compr₂ φ) hf hg

/-- **The composite of weakly `C^n` families of linear maps is weakly `C^n`**, the outer ones
acting between finite-dimensional spaces. -/
theorem linearMap_comp [Module.Finite 𝕜 (N →ₗ[𝕜] P)] {f : X → N →ₗ[𝕜] P} {g : X → M →ₗ[𝕜] N}
    (hf : WeaklyContDiff 𝕜 n f) (hg : WeaklyContDiff 𝕜 n g) :
    WeaklyContDiff 𝕜 n fun x ↦ f x ∘ₗ g x :=
  bilin (LinearMap.llcomp 𝕜 M N P) hf hg

end WeaklyContDiff

/-- **A map into a finite product is weakly `C^n` iff its components are.** -/
theorem weaklyContDiff_pi {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommGroup (M i)]
    [∀ i, Module 𝕜 (M i)] {f : X → ∀ i, M i} :
    WeaklyContDiff 𝕜 n f ↔ ∀ i, WeaklyContDiff 𝕜 n fun x ↦ f x i := by
  simp only [weaklyContDiff_iff_forall_weaklyContDiffAt, weaklyContDiffAt_pi]
  exact forall_comm

section Normed

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedSpace ℝ F]
  [IsScalarTower ℝ 𝕜 F] [FiniteDimensional 𝕜 F] {f : X → F}

/-- Into a finite-dimensional normed space, a weakly `C^n` map is `C^n`
(`WeaklyContDiffAt.contDiffAt` at each point). -/
theorem WeaklyContDiff.contDiff (hf : WeaklyContDiff 𝕜 n f) : ContDiff ℝ n f :=
  contDiff_iff_contDiffAt.2 fun x ↦ (hf.weaklyContDiffAt x).contDiffAt

/-- A `C^n` map into a finite-dimensional normed space is weakly `C^n`: its linear forms are
continuous. -/
theorem ContDiff.weaklyContDiff (hf : ContDiff ℝ n f) : WeaklyContDiff 𝕜 n f := fun φ ↦
  ((LinearMap.toContinuousLinearMap φ).restrictScalars ℝ).contDiff.comp hf

/-- **Into a finite-dimensional normed space, weakly `C^n` is `C^n`.** -/
theorem weaklyContDiff_iff_contDiff : WeaklyContDiff 𝕜 n f ↔ ContDiff ℝ n f :=
  ⟨WeaklyContDiff.contDiff, ContDiff.weaklyContDiff⟩

end Normed

section LinearMaps

open Asymptotics Filter
open scoped Topology

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [FiniteDimensional 𝕜 V]
  [NormedAddCommGroup W] [NormedSpace 𝕜 W] [NormedSpace ℝ W] [IsScalarTower ℝ 𝕜 W]
  [FiniteDimensional 𝕜 W] {f : X → V →ₗ[𝕜] W}

/-- **A weakly `C¹` family of linear maps is Lipschitz near each point**, in operator norm: between
finite-dimensional spaces, `x ↦ f x` is `C¹` in operator norm (`WeaklyContDiff.contDiff`), so
`f x - f x₀ = O(x - x₀)` near `x₀` (`DifferentiableAt.isBigO_sub`). -/
theorem WeaklyContDiff.isBigO_toContinuousLinearMap_sub (hf : WeaklyContDiff 𝕜 n f) (hn : n ≠ 0)
    (x₀ : X) :
    (fun x ↦ LinearMap.toContinuousLinearMap (f x) - LinearMap.toContinuousLinearMap (f x₀))
      =O[𝓝 x₀] fun x ↦ x - x₀ :=
  ((hf.map (LinearMap.toContinuousLinearMap : (V →ₗ[𝕜] W) ≃ₗ[𝕜] V →L[𝕜] W).toLinearMap
    ).contDiff.differentiable hn x₀).isBigO_sub

/-- **A weakly `C¹` family of linear maps which vanishes at a point is `O` of the distance to that
point**, along any map `g` tending to it (`WeaklyContDiff.isBigO_toContinuousLinearMap_sub`). -/
theorem WeaklyContDiff.isBigO_toContinuousLinearMap_of_eq_zero (hf : WeaklyContDiff 𝕜 n f)
    (hn : n ≠ 0) {x₀ : X} (h : f x₀ = 0) {α : Type*} {l : Filter α} {g : α → X}
    (hg : Tendsto g l (𝓝 x₀)) :
    (fun y ↦ LinearMap.toContinuousLinearMap (f (g y))) =O[l] fun y ↦ g y - x₀ := by
  have h' := (hf.isBigO_toContinuousLinearMap_sub hn x₀).comp_tendsto hg
  simp only [h, map_zero, sub_zero] at h'
  exact h'

end LinearMaps

section ModuleTopology

variable [Module.Finite 𝕜 M] [TopologicalSpace M] [IsModuleTopology 𝕜 M]

/-- **A weakly `C^n` map into a finite-dimensional space is continuous**, for the module topology:
it is the sum of its coordinates in a basis, which are `C^n`, times the basis vectors. -/
theorem WeaklyContDiff.continuous (hf : WeaklyContDiff 𝕜 n f) : Continuous f := by
  have := IsModuleTopology.toContinuousAdd 𝕜 M
  set b := Module.finBasis 𝕜 M
  rw [show f = fun x ↦ ∑ i, b.coord i (f x) • b i from funext fun x ↦ (b.sum_coord_smul _).symm]
  exact continuous_finsetSum _ fun i _ ↦ (hf (b.coord i)).continuous.smul continuous_const

omit [Module.Finite 𝕜 M] in
/-- A continuous map into a space with its module topology is weakly `C^0`: its linear forms are
continuous. -/
theorem Continuous.weaklyContDiff_zero (hf : Continuous f) : WeaklyContDiff 𝕜 0 f := fun φ ↦
  contDiff_zero.2 ((IsModuleTopology.continuous_of_linearMap φ).comp hf)

/-- **Into a finite-dimensional space with its module topology, weakly `C^0` is continuous.** -/
theorem weaklyContDiff_zero_iff_continuous : WeaklyContDiff 𝕜 0 f ↔ Continuous f :=
  ⟨WeaklyContDiff.continuous, Continuous.weaklyContDiff_zero⟩

end ModuleTopology
