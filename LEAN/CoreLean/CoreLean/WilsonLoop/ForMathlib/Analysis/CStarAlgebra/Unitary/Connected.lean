module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.CStarAlgebra.Exponential
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.FieldTheory.IsAlgClosed.Spectrum
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.Separation.Connected
public import Mathlib.Analysis.Complex.Polynomial.Basic

@[expose] public section

/-!
# Unitaries with a gap in their spectrum; `U(n)` and `SU(n)` are path connected

`Mathlib.Analysis.CStarAlgebra.Unitary.Connected` joins a unitary `u` of a unital C⋆-algebra to
`1` when `-1 ∉ σ(u)`.  Rotating `u` by a scalar of modulus one, the same holds when any point of the
unit circle is missing from `σ(u)`; in particular when `σ(u)` is finite, as for matrices.

## Main statements

* `Unitary.joined_one_of_notMem_spectrum`: a unitary whose spectrum misses a point of the unit
  circle is joined to `1` in the unitary group.
* `Unitary.joined_one_of_finite_spectrum`, `Unitary.pathConnectedSpace_of_finite_spectrum`: the
  same when the spectrum is finite; the unitary group is path connected when every unitary has
  finite spectrum, for instance in a finite-dimensional C⋆-algebra
  (`spectrum.finite_of_finiteDimensional`, `Unitary.instPathConnectedSpaceOfFiniteDimensional`).
* `Matrix.isPathConnected_unitaryGroup`: **the unitary group `U(n)` is path connected.**
* `Matrix.isPathConnected_specialUnitaryGroup`: **the special unitary group `SU(n)` is path
  connected**, as the image of `U(n)` under the retraction `U ↦ U diag(det U⁻¹, 1, …, 1)`.

## Implementation notes

The statements on matrices are about the usual (entrywise) topology on `Matrix n n ℂ`.  Their
proofs use the C⋆-algebra structure of `Matrix n n ℂ` given by the `ℓ²` operator norm (the scoped
instances of `Matrix.Norms.L2Operator`), whose topology is the entrywise one.
-/

open Complex Metric selfAdjoint

/-- **The spectrum of an element of a finite-dimensional algebra over an algebraically closed field
is finite**: it lies in the roots of the minimal polynomial. -/
theorem spectrum.finite_of_finiteDimensional {𝕜 B : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [Ring B]
    [Algebra 𝕜 B] [FiniteDimensional 𝕜 B] (a : B) : (spectrum 𝕜 a).Finite := by
  nontriviality B
  have hp : minpoly 𝕜 a ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
  refine ((minpoly 𝕜 a).rootSet_finite 𝕜).subset fun z hz ↦ ?_
  have h := spectrum.map_polynomial_aeval_of_nonempty a (minpoly 𝕜 a) ⟨z, hz⟩
  rw [minpoly.aeval, spectrum.zero_eq] at h
  have : (minpoly 𝕜 a).eval z ∈ ({0} : Set 𝕜) := h ▸ ⟨z, hz, rfl⟩
  rw [Polynomial.mem_rootSet_of_ne hp]
  simpa using this

variable {A : Type*} [CStarAlgebra A]

namespace Unitary

/-- **A unitary whose spectrum misses a point of the unit circle is joined to `1`.**  If
`z ∉ σ(u)` with `|z| = 1`, then `-1 ∉ σ(-z̄ u)`, so `u` is joined to the scalar unitary `-z`
(`Unitary.joined`), which is joined to `1` through scalars. -/
theorem joined_one_of_notMem_spectrum {u : unitary A} {z : ℂ} (hz : ‖z‖ = 1)
    (hzu : z ∉ spectrum ℂ (u : A)) : Joined 1 u := by
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, exp (θ * I) = -z := by
    rw [← Set.mem_range, range_exp_mul_I, mem_sphere_zero_iff_norm, norm_neg, hz]
  set s := expUnitary (θ • (1 : selfAdjoint A))
  refine (joined_one_expUnitary _).trans (Unitary.joined s u ?_)
  rw [Unitary.norm_sub_eq, Unitary.norm_sub_one_lt_two_iff (u * star s).2]
  have hzz : starRingEnd ℂ z * z = 1 := by
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, hz]
    norm_num
  have hus : ((u * star s : unitary A) : A) = (-starRingEnd ℂ z) • (u : A) := by
    rw [Submonoid.coe_mul, Unitary.coe_star, coe_expUnitary_smul_one, hθ, ← algebraMap_star_comm,
      ← Algebra.commutes, ← Algebra.smul_def, star_neg, Complex.star_def]
  have hne : -starRingEnd ℂ z ≠ 0 := by
    intro h
    rw [neg_eq_zero] at h
    rw [h, zero_mul] at hzz
    exact zero_ne_one hzz
  rw [hus]
  intro h
  refine hzu ((spectrum.smul_mem_smul_iff (r := Units.mk0 _ hne)).1 ?_)
  convert h using 1
  · simp [Units.smul_def]
  · simpa [Units.smul_def] using hzz

/-- The unit circle of `ℂ` is infinite. -/
private theorem infinite_sphere_zero_one : (sphere (0 : ℂ) 1).Infinite := by
  have h := isPreconnected_range (f := fun x : ℝ ↦ exp (x * I)) (by fun_prop)
  rw [range_exp_mul_I] at h
  exact IsPreconnected.infinite_of_nontrivial h ⟨1, by simp, -1, by simp, by norm_num⟩

/-- **A unitary with finite spectrum is joined to `1`.** -/
theorem joined_one_of_finite_spectrum {u : unitary A} (hu : (spectrum ℂ (u : A)).Finite) :
    Joined 1 u := by
  obtain ⟨z, hz, hzu⟩ := (infinite_sphere_zero_one.sdiff hu).nonempty
  exact joined_one_of_notMem_spectrum (mem_sphere_zero_iff_norm.1 hz) hzu

/-- **The unitary group is path connected if every unitary has finite spectrum**, for instance
in a finite-dimensional C⋆-algebra. -/
theorem pathConnectedSpace_of_finite_spectrum (h : ∀ u : unitary A, (spectrum ℂ (u : A)).Finite) :
    PathConnectedSpace (unitary A) where
  nonempty := ⟨1⟩
  joined u v :=
    (joined_one_of_finite_spectrum (h u)).symm.trans (joined_one_of_finite_spectrum (h v))

/-- **The unitary group of a finite-dimensional C⋆-algebra is path connected.** -/
instance instPathConnectedSpaceOfFiniteDimensional [FiniteDimensional ℂ A] :
    PathConnectedSpace (unitary A) :=
  pathConnectedSpace_of_finite_spectrum fun _ ↦ spectrum.finite_of_finiteDimensional _

end Unitary

namespace Matrix

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **The unitary group `U(n)` is path connected.** -/
theorem isPathConnected_unitaryGroup : IsPathConnected (unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  have h : PathConnectedSpace (unitaryGroup n ℂ) := by
    open scoped Matrix.Norms.L2Operator in
    exact Unitary.pathConnectedSpace_of_finite_spectrum fun u ↦ finite_spectrum _
  exact isPathConnected_iff_pathConnectedSpace.2 h

instance instPathConnectedSpaceUnitaryGroup : PathConnectedSpace (unitaryGroup n ℂ) :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_unitaryGroup

/-- The retraction `U ↦ U diag(det U⁻¹, 1, …, 1)` of `U(n)` onto `SU(n)` (with `det U⁻¹` in the
place `i`) maps `U(n)` onto `SU(n)`. -/
private theorem image_unitaryGroup_eq_specialUnitaryGroup (i : n) :
    (fun U : Matrix n n ℂ ↦ U * diagonal (Function.update 1 i (star U.det))) ''
      unitaryGroup n ℂ = specialUnitaryGroup n ℂ := by
  ext V
  constructor
  · rintro ⟨U, hU, rfl⟩
    have hdet : starRingEnd ℂ U.det * U.det = 1 :=
      Unitary.star_mul_self_of_mem (det_of_mem_unitary hU)
    refine mem_specialUnitaryGroup_iff.2 ⟨mul_mem hU (diagonal_mem_unitary.2 ?_), ?_⟩
    · rw [Unitary.mem_iff]
      constructor <;> ext j <;> rcases eq_or_ne j i with rfl | hj <;>
        simp [Function.update_of_ne, *, mul_comm U.det]
    · rw [det_mul, det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
      simp [mul_comm U.det, hdet]
  · intro hV
    refine ⟨V, hV.1, ?_⟩
    simp [(mem_specialUnitaryGroup_iff.1 hV).2]

/-- **The special unitary group `SU(n)` is path connected**: it is the image of `U(n)` under the
retraction `U ↦ U diag(det U⁻¹, 1, …, 1)`. -/
theorem isPathConnected_specialUnitaryGroup :
    IsPathConnected (specialUnitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  rcases isEmpty_or_nonempty n with hn | ⟨⟨i⟩⟩
  · rw [Set.subsingleton_of_subsingleton.eq_singleton_of_mem (one_mem _)]
    exact isPathConnected_singleton 1
  rw [← image_unitaryGroup_eq_specialUnitaryGroup i]
  exact isPathConnected_unitaryGroup.image (by fun_prop)

instance instPathConnectedSpaceSpecialUnitaryGroup :
    PathConnectedSpace (specialUnitaryGroup n ℂ) :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_specialUnitaryGroup

end Matrix
