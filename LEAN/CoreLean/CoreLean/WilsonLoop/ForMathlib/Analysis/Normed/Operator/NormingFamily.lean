module

public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Module.DoubleDual

/-!
# Norming families of continuous linear maps

A family of continuous linear maps `φ i : W →L[𝕜] F` **norms** `W` if the norm of every vector is
at most the supremum of the norms of its images, `‖w‖ ≤ sup_i ‖φ i w‖`.  A bound on `w` then
follows from bounds on its *tests* `φ i w`, which may be scalars: this is how estimates proved for
scalar functions (Cauchy's estimate on a disc, for instance) pass to vectors and operators.

## Main definitions

* `IsNormingFamily φ`: `‖w‖ ≤ C` whenever `‖φ i w‖ ≤ C` for every `i`.

## Main statements

* `isNormingFamily_closedBall_strongDual`: the unit ball of the dual norms a normed space over
  `ℝ` or `ℂ` (Hahn–Banach).
* `isNormingFamily_innerSL`: the maps `w ↦ ⟪u, w⟫`, `‖u‖ ≤ 1`, norm an inner product space.
* `IsNormingFamily.comp_left`: the composition with a map which does not decrease the norms, such
  as the inclusion `ℝ → ℂ`, of a norming family norms.
* `IsNormingFamily.comp_apply`: if the `φ i` norm `E'`, the maps `T ↦ φ i (T v)`, `‖v‖ ≤ 1`,
  norm the operators `E →L[𝕜] E'`.
* `isNormingFamily_inner_apply`: the matrix elements `T ↦ ⟪u, T w⟫`, `‖u‖, ‖w‖ ≤ 1`, norm the
  operators between inner product spaces.

## Implementation notes

The bound `C` is not assumed nonnegative, so that an empty family norms no space; every family
of this file contains the zero vector of its index ball, and `IsNormingFamily.nonempty` records
that the index type of a norming family is nonempty.  Upstream's
`CoreLean.RetainedSmallField.IsSupOf` is the related notion of a function `q` which is the supremum
of the norms of complex linear maps, used for Cauchy's estimates in a complex Banach space; this
file has no completeness, no complex structure, and no function `q`.

A Mathlib candidate, for `Mathlib/Analysis/Normed/Operator/`.
-/

@[expose] public section

open Metric

variable {𝕜 W F G : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup W]
  [NormedSpace 𝕜 W] [SeminormedAddCommGroup F] [NormedSpace 𝕜 F] [SeminormedAddCommGroup G]
  [NormedSpace 𝕜 G] {ι : Type*}

/-- **A norming family**: the continuous linear maps `φ i : W →L[𝕜] F` norm `W` if
`‖w‖ ≤ sup_i ‖φ i w‖` for every `w` (and `ι` is nonempty), that is, `‖w‖ ≤ C` whenever
`‖φ i w‖ ≤ C` for every `i`. -/
def IsNormingFamily (φ : ι → W →L[𝕜] F) : Prop :=
  ∀ (w : W) (C : ℝ), (∀ i, ‖φ i w‖ ≤ C) → ‖w‖ ≤ C

namespace IsNormingFamily

variable {φ : ι → W →L[𝕜] F}

/-- A vector whose tests by a norming family are bounded by `C` has norm at most `C`. -/
theorem norm_le (hφ : IsNormingFamily φ) {w : W} {C : ℝ} (h : ∀ i, ‖φ i w‖ ≤ C) : ‖w‖ ≤ C :=
  hφ w C h

/-- A norming family is not empty. -/
theorem nonempty (hφ : IsNormingFamily φ) : Nonempty ι := by
  by_contra h
  exact absurd (hφ.norm_le (w := 0) (C := -1) fun i ↦ (h ⟨i⟩).elim) (by simp)

/-- **Composition on the left**: the composition of a norming family with a map `L` which does
not decrease the norms is a norming family. -/
theorem comp_left (hφ : IsNormingFamily φ) (L : F →L[𝕜] G) (hL : ∀ y, ‖y‖ ≤ ‖L y‖) :
    IsNormingFamily fun i ↦ L.comp (φ i) :=
  fun _ _ h ↦ hφ.norm_le fun i ↦ (hL _).trans (h i)

/-- **The tests of the operators**: if the `φ i` norm `E'`, the maps `T ↦ φ i (T v)`, with
`‖v‖ ≤ 1`, norm the continuous linear maps `E →L[𝕜] E'`. -/
theorem comp_apply [NormedAlgebra ℝ 𝕜] {E E' : Type*} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup E'] [NormedSpace 𝕜 E'] {φ : ι → E' →L[𝕜] F}
    (hφ : IsNormingFamily φ) :
    IsNormingFamily fun p : ι × closedBall (0 : E) 1 ↦
      (φ p.1).comp (ContinuousLinearMap.apply 𝕜 E' (p.2 : E)) := by
  intro T C h
  obtain ⟨i⟩ := hφ.nonempty
  have hC : 0 ≤ C := by simpa using h (i, ⟨0, mem_closedBall_self zero_le_one⟩)
  exact T.opNorm_le_of_unit_norm hC fun v hv ↦ hφ.norm_le fun i ↦
    h (i, ⟨v, mem_closedBall_zero_iff.2 hv.le⟩)

end IsNormingFamily

section RCLike

variable (𝕜 : Type*) [RCLike 𝕜]

/-- **The unit ball of the dual norms the space** (Hahn–Banach): for `𝕜 = ℝ` or `ℂ`, the
functionals of norm at most `1` norm `W`; this is `NormedSpace.norm_le_dual_bound`. -/
theorem isNormingFamily_closedBall_strongDual (W : Type*) [SeminormedAddCommGroup W]
    [NormedSpace 𝕜 W] :
    IsNormingFamily fun f : closedBall (0 : StrongDual 𝕜 W) 1 ↦ (f : StrongDual 𝕜 W) := by
  intro w C h
  have hC : 0 ≤ C := by simpa using h ⟨0, mem_closedBall_self zero_le_one⟩
  refine NormedSpace.norm_le_dual_bound 𝕜 w hC fun f ↦ ?_
  rcases eq_or_ne ‖f‖ 0 with hf | hf
  · simpa [hf] using f.le_opNorm w
  have hf' : (‖f‖⁻¹ : 𝕜) • f ∈ closedBall (0 : StrongDual 𝕜 W) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
      inv_mul_cancel₀ hf]
  have := h ⟨_, hf'⟩
  rwa [FunLike.coe_smul, Pi.smul_apply, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
    inv_mul_le_iff₀ ((norm_nonneg f).lt_of_ne' hf), mul_comm] at this

/-- **The inner products with the unit ball norm an inner product space**: the maps
`w ↦ ⟪u, w⟫`, `‖u‖ ≤ 1`, norm `E`. -/
theorem isNormingFamily_innerSL (E : Type*) [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] :
    IsNormingFamily fun u : closedBall (0 : E) 1 ↦ innerSL 𝕜 (u : E) := by
  intro w C h
  have hC : 0 ≤ C := by simpa using h ⟨0, mem_closedBall_self zero_le_one⟩
  rw [← innerSL_apply_norm 𝕜]
  refine (innerSL 𝕜 w).opNorm_le_of_unit_norm hC fun u hu ↦ ?_
  rw [innerSL_apply_apply, norm_inner_symm]
  simpa using h ⟨u, mem_closedBall_zero_iff.2 hu.le⟩

/-- **The matrix elements norm the operators between inner product spaces**: the maps
`T ↦ ⟪u, T w⟫`, `‖u‖, ‖w‖ ≤ 1`, norm `E →L[𝕜] E'`.  Compare Mathlib's
`ContinuousLinearMap.opNorm_le_of_re_inner_le`, the bound of an operator between two inner product
spaces by the real parts of its matrix elements between unit vectors. -/
theorem isNormingFamily_inner_apply (E E' : Type*) [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
    [SeminormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] :
    IsNormingFamily fun p : closedBall (0 : E') 1 × closedBall (0 : E) 1 ↦
      (innerSL 𝕜 (p.1 : E')).comp (ContinuousLinearMap.apply 𝕜 E' (p.2 : E)) :=
  (isNormingFamily_innerSL 𝕜 E').comp_apply

end RCLike
