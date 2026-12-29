module

public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.TraceForm
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Trace

/-!
# The Killing forms of `𝔤𝔩(n)` and `𝔰𝔩(n)`; double commutators and `star`

## Main statements

* `LieAlgebra.SpecialLinear.mem_sl`: `X ∈ 𝔰𝔩(n)` if and only if `Tr X = 0`.
* `IsSelfAdjoint.star_lie_lie`: `star ⁅a, ⁅b, z⁆⁆ = ⁅a, ⁅b, star z⁆⁆` in a star ring, for
  self-adjoint `a`, `b`.
* `Matrix.killingForm_apply_apply`: on `𝔤𝔩(n, R)`, `K(X, Y) = 2n Tr(XY) - 2 Tr X Tr Y`.
* `LieAlgebra.SpecialLinear.killingForm_apply_apply`: on `𝔰𝔩(n, R)`, `K(X, Y) = 2n Tr(XY)`, for
  `R` a principal ideal domain (for instance a field).

The real form `𝔰𝔲(n)` of `𝔰𝔩(n, ℂ)` has the same Killing form `K(X, Y) = 2n Tr(XY)`; this is the
part `κ = 2N²` of [WL] `lem:invariant-forms`, proved in
`CoreLean.WilsonLoop.GaugeGroup.SpecialUnitary` from `Matrix.killingForm_apply_apply`.

## Implementation notes

The Killing form of `𝔤𝔩(n)` comes from `ad X = L_X - R_X` (`Matrix.ad_comp_ad`) and the trace
`Tr (Z ↦ A Z B) = Tr A Tr B` (`Matrix.trace_mulLeft_comp_mulRight`).  The maps
`ad X ∘ ad Y` take values in `𝔰𝔩(n)`, so that their traces on `𝔤𝔩(n)` and on `𝔰𝔩(n)` agree
(`LinearMap.trace_restrict_eq_of_forall_mem`).

The Lie algebra structure of `Matrix n n R` is the commutator one, `LieRing.ofAssociativeRing`,
which Mathlib does not make a global instance: the statements on `𝔤𝔩(n)` here are made with
`attribute [local instance 100] LieRing.ofAssociativeRing`, and their users need the same local
instance (as for Mathlib's `LieAlgebra.SpecialLinear.sl`).
-/

@[expose] public section

open LinearMap LieAlgebra

/-- **`star ⁅a, ⁅b, z⁆⁆ = ⁅a, ⁅b, star z⁆⁆`** for self-adjoint `a`, `b` in a star ring, with the
commutator bracket `⁅x, y⁆ = xy - yx` (`Ring.lie_def`). -/
theorem IsSelfAdjoint.star_lie_lie {A : Type*} [Ring A] [StarRing A] {a b : A}
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (z : A) :
    star ⁅a, ⁅b, z⁆⁆ = ⁅a, ⁅b, star z⁆⁆ := by
  simp only [Ring.lie_def, star_sub, star_mul, ha.star_eq, hb.star_eq]
  noncomm_ring

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Matrix

variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]

/-- `ad X ∘ ad Y = L_{XY} R_1 - L_X R_Y - L_Y R_X + L_1 R_{YX}` on `𝔤𝔩(n)`. -/
theorem ad_comp_ad (X Y : Matrix n n R) :
    ad R (Matrix n n R) X ∘ₗ ad R (Matrix n n R) Y =
      mulLeft R (X * Y) ∘ₗ mulRight R 1 - mulLeft R X ∘ₗ mulRight R Y -
        mulLeft R Y ∘ₗ mulRight R X + mulLeft R 1 ∘ₗ mulRight R (Y * X) := by
  ext1 Z
  simp only [LinearMap.comp_apply, ad_apply, Ring.lie_def, LinearMap.sub_apply,
    LinearMap.add_apply, mulLeft_apply, mulRight_apply]
  noncomm_ring

/-- **The Killing form of `𝔤𝔩(n)`**: `K(X, Y) = 2n Tr(XY) - 2 Tr X Tr Y`. -/
theorem killingForm_apply_apply (X Y : Matrix n n R) :
    killingForm R (Matrix n n R) X Y =
      2 * Fintype.card n * (X * Y).trace - 2 * X.trace * Y.trace := by
  rw [_root_.killingForm_apply_apply, ad_comp_ad]
  simp only [map_add, map_sub, trace_mulLeft_comp_mulRight, trace_one, trace_mul_comm Y X]
  ring

end Matrix

namespace LieAlgebra.SpecialLinear

/-- `X ∈ 𝔰𝔩(n)` if and only if `Tr X = 0`. -/
@[simp]
theorem mem_sl {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n] {X : Matrix n n R} :
    X ∈ sl n R ↔ X.trace = 0 :=
  Iff.rfl

variable {R n : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] [Fintype n]
  [DecidableEq n]

/-- **The Killing form of `𝔰𝔩(n)`**: `K(X, Y) = 2n Tr(XY)`, for `R` a principal ideal domain.

The hypothesis that `R` is a principal ideal domain is that of
`LinearMap.trace_restrict_eq_of_forall_mem`, which makes `𝔰𝔩(n)` a free module and compares the
traces on `𝔰𝔩(n)` and on `𝔤𝔩(n)`; it covers fields, the case of interest. -/
theorem killingForm_apply_apply (X Y : sl n R) :
    killingForm R (sl n R) X Y = 2 * Fintype.card n * ((X : Matrix n n R) * Y).trace := by
  have hX : (X : Matrix n n R).trace = 0 := X.2
  have hmem (Z : Matrix n n R) :
      (ad R (Matrix n n R) X ∘ₗ ad R (Matrix n n R) Y) Z ∈ (sl n R).toSubmodule := by
    simp [sl, Ring.lie_def, Matrix.trace_mul_comm (X : Matrix n n R)]
  have h : ad R (sl n R) X ∘ₗ ad R (sl n R) Y =
      (ad R (Matrix n n R) X ∘ₗ ad R (Matrix n n R) Y).restrict fun Z _ ↦ hmem Z := by
    ext
    rfl
  rw [_root_.killingForm_apply_apply, h]
  refine (trace_restrict_eq_of_forall_mem (sl n R).toSubmodule _ hmem).trans ?_
  rw [← _root_.killingForm_apply_apply, Matrix.killingForm_apply_apply, hX]
  ring

end LieAlgebra.SpecialLinear
