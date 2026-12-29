module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Module.Projective

/-!
# The chart `ker T × F ≃ E` of a right inverse of `T : E → F`

A right inverse `s` of a linear map `T : E →ₗ[R] F` (`T ∘ₗ s = id`) splits the exact sequence
`0 → ker T → E → F`, so it identifies `E` with `ker T × F` through `(z, y) ↦ z + s y`, with inverse
`x ↦ (x - s (T x), T x)`.  The fibre `T⁻¹(y)` is the image of `ker T × {y}`.

## Main definitions

* `LinearMap.fiberChart T s hs : (ker T × F) ≃ₗ[R] E`, `(z, y) ↦ z + s y`: Mathlib's
  `Function.Exact.splitSurjectiveEquiv` for `ker T → E → F` (`LinearMap.exact_subtype_ker_map`),
  inverted, with its `simp` API.

## Main statements

* `LinearMap.fiberChart_apply`, `LinearMap.fiberChart_symm_apply`: the chart and its inverse.
* `LinearMap.apply_fiberChart`: `T (z + s y) = y`.
* `LinearMap.exists_rightInverse_iff_surjective`: a linear map to a projective module has a right
  inverse if and only if it is surjective.

## Implementation notes

A Mathlib candidate, for `Mathlib/Algebra/Exact/Basic.lean`.  It is the chart in which fibre
integrals `∫ δ(Tx − y) f(x) dx` are computed (`LinearMap.fiberIntegral`).
-/

@[expose] public section

open Function

namespace LinearMap

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]
  (T : E →ₗ[R] F) (s : F →ₗ[R] E) (hs : T ∘ₗ s = id)

/-- **The chart `(z, y) ↦ z + s y` of `E` adapted to `T`**, from `ker T × F`, for a right inverse
`s` of `T`; its inverse is `x ↦ (x - s (T x), T x)` (`LinearMap.fiberChart_symm_apply`).  It is
the inverse of the splitting `Function.Exact.splitSurjectiveEquiv` of `0 → ker T → E → F`. -/
noncomputable def fiberChart : (ker T × F) ≃ₗ[R] E :=
  ((T.exact_subtype_ker_map.splitSurjectiveEquiv (ker T).injective_subtype) ⟨s, hs⟩).1.symm

@[simp]
theorem fiberChart_apply (p : ker T × F) : T.fiberChart s hs p = p.1 + s p.2 :=
  rfl

include hs in
/-- The chart of a right inverse is adapted to `T`: `T (z + s y) = y`. -/
theorem apply_fiberChart (p : ker T × F) : T (T.fiberChart s hs p) = p.2 := by
  simpa [mem_ker.1 p.1.2] using congr($hs p.2)

include hs in
/-- `x - s (T x)` lies in `ker T`. -/
theorem sub_apply_mem_ker (x : E) : x - s (T x) ∈ ker T := by
  simp [show T (s (T x)) = T x from congr($hs (T x))]

/-- The inverse of the chart of a right inverse: `x ↦ (x - s (T x), T x)`. -/
theorem fiberChart_symm_apply (x : E) :
    (T.fiberChart s hs).symm x = (⟨x - s (T x), T.sub_apply_mem_ker s hs x⟩, T x) := by
  rw [LinearEquiv.symm_apply_eq, fiberChart_apply, sub_add_cancel]

@[simp]
theorem coe_fst_fiberChart_symm_apply (x : E) : ((T.fiberChart s hs).symm x).1 = x - s (T x) := by
  rw [fiberChart_symm_apply]

@[simp]
theorem snd_fiberChart_symm_apply (x : E) : ((T.fiberChart s hs).symm x).2 = T x := by
  rw [fiberChart_symm_apply]

/-- **A linear map to a projective module has a right inverse if and only if it is surjective**;
in particular over a field. -/
theorem exists_rightInverse_iff_surjective [Module.Projective R F] {T : E →ₗ[R] F} :
    (∃ s : F →ₗ[R] E, T ∘ₗ s = id) ↔ Surjective T :=
  ⟨fun ⟨s, hs⟩ y ↦ ⟨s y, congr($hs y)⟩,
    fun h ↦ T.exists_rightInverse_of_surjective (range_eq_top.2 h)⟩

end LinearMap
