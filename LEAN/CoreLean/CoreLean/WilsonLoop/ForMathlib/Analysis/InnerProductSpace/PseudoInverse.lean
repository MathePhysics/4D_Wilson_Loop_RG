module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.DrazinInverse

@[expose] public section

/-!
# The Moore–Penrose pseudo-inverse of a linear map

For a linear map `T : E → F` of inner product spaces whose kernel and range admit orthogonal
projections (for instance, `E` finite-dimensional), the pseudo-inverse `T⁺ : F → E` inverts `T`
from the range to the orthogonal complement of the kernel: `T⁺ y` is the unique `x ∈ (ker T)ᗮ`
with `T x = P_{ran T} y` (`eq_pinv_apply_iff`).  For an injective `T` of finite-dimensional spaces
it is the solution `(T^* T)⁻¹ T^*` of the normal equations (`pinv_eq_of_injective`).

## Main definitions

* `LinearMap.pinv T`: the pseudo-inverse `T⁺`.

## Main statements

* `LinearMap.eq_pinv_apply_iff`: the characterisation of `T⁺ y`.
* `LinearMap.comp_pinv`: `T T⁺ = P_{ran T}`, the orthogonal projection onto the range.
* `LinearMap.pinv_comp`: `T⁺ T = P_{(ker T)ᗮ}`, and `T⁺ T = 1` for an injective `T`
  (`LinearMap.pinv_comp_of_injective`).
* `LinearMap.ker_pinv`, `LinearMap.range_pinv`: `ker T⁺ = (ran T)ᗮ` and `ran T⁺ = (ker T)ᗮ`.
* `LinearMap.adjoint_comp_comp_pinv`: `T^* T T⁺ = T^*`, the normal equations.
* `LinearMap.pinv_eq_of_injective`: `T⁺ = (T^* T)⁻¹ T^*` for an injective `T`, and
  `LinearMap.pinv_eq_drazinInverse_comp_adjoint`: `T⁺ = (T^* T)ᴰ T^*` for every `T`, with the
  Drazin inverse (`Module.End.drazinInverse`).

## Implementation notes

The definition composes the orthogonal projection onto the range with the inverse of Mathlib's
linear equivalence `LinearMap.kerComplementEquivRange` of `(ker T)ᗮ` with the range.  The
adjoint enters only in the normal equations, where both spaces are finite-dimensional.
-/

open Submodule
open scoped InnerProductSpace

noncomputable section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

section HasOrthogonalProjection

variable (T : E →ₗ[𝕜] F) [(ker T).HasOrthogonalProjection] [(range T).HasOrthogonalProjection]

/-- **The Moore–Penrose pseudo-inverse** `T⁺` of a linear map of inner product spaces whose kernel
and range admit orthogonal projections: `T⁺ y` is the vector of `(ker T)ᗮ` which `T` maps to the
orthogonal projection of `y` onto the range of `T` (`eq_pinv_apply_iff`). -/
def pinv : F →ₗ[𝕜] E :=
  (ker T)ᗮ.subtype ∘ₗ
    (T.kerComplementEquivRange (ker T).isCompl_orthogonal.symm).symm.toLinearMap ∘ₗ
    ((range T).orthogonalProjectionOnto : F →ₗ[𝕜] range T)

omit [(range T).HasOrthogonalProjection] in
/-- `T` maps `x` and its projection onto `(ker T)ᗮ` to the same vector. -/
theorem apply_starProjection_orthogonal_ker (x : E) : T ((ker T)ᗮ.starProjection x) = T x := by
  have h := (ker T).starProjection_add_starProjection_orthogonal x
  have h0 : T ((ker T).starProjection x) = 0 := (ker T).starProjection_apply_mem x
  conv_rhs => rw [← h]
  rw [map_add, h0, zero_add]

/-- `T⁺` takes its values in `(ker T)ᗮ`. -/
theorem pinv_apply_mem (y : F) : T.pinv y ∈ (ker T)ᗮ :=
  Submodule.coe_mem _

/-- **`T T⁺ = P_{ran T}`.** -/
theorem apply_pinv_apply (y : F) : T (T.pinv y) = (range T).starProjection y := by
  simp only [pinv, comp_apply, Submodule.subtype_apply, LinearEquiv.coe_coe]
  rw [← kerComplementEquivRange_apply_coe T (ker T).isCompl_orthogonal.symm,
    LinearEquiv.apply_symm_apply]
  rfl

theorem comp_pinv : T ∘ₗ T.pinv = ((range T).starProjection : F →ₗ[𝕜] F) :=
  LinearMap.ext (apply_pinv_apply T)

/-- **The characterisation of `T⁺`**: `T⁺ y` is the unique `x ∈ (ker T)ᗮ` with
`T x = P_{ran T} y`. -/
theorem eq_pinv_apply_iff {x : E} {y : F} :
    x = T.pinv y ↔ x ∈ (ker T)ᗮ ∧ T x = (range T).starProjection y := by
  refine ⟨fun h ↦ h ▸ ⟨pinv_apply_mem T y, apply_pinv_apply T y⟩, fun ⟨hx, hTx⟩ ↦ ?_⟩
  have hk : x - T.pinv y ∈ ker T := by
    rw [mem_ker, map_sub, hTx, apply_pinv_apply, sub_self]
  have h : x - T.pinv y ∈ ker T ⊓ (ker T)ᗮ := ⟨hk, sub_mem hx (pinv_apply_mem T y)⟩
  rw [inf_orthogonal_eq_bot, mem_bot] at h
  exact sub_eq_zero.1 h

/-- **`T⁺ T = P_{(ker T)ᗮ}`.** -/
theorem pinv_apply_apply (x : E) : T.pinv (T x) = (ker T)ᗮ.starProjection x :=
  ((eq_pinv_apply_iff T).2 ⟨starProjection_apply_mem _ x, by
    rw [apply_starProjection_orthogonal_ker,
      starProjection_eq_self_iff.2 (mem_range_self T x)]⟩).symm

theorem pinv_comp : T.pinv ∘ₗ T = ((ker T)ᗮ.starProjection : E →ₗ[𝕜] E) :=
  LinearMap.ext (pinv_apply_apply T)

/-- **`T⁺ T = 1` for an injective `T`.** -/
theorem pinv_comp_of_injective (hT : Function.Injective T) : T.pinv ∘ₗ T = LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, pinv_apply_apply, id_apply]
  exact starProjection_eq_self_iff.2 fun u hu ↦ by
    rw [ker_eq_bot.2 hT, mem_bot] at hu
    simp [hu]

/-- **`ker T⁺ = (ran T)ᗮ`.** -/
theorem ker_pinv : ker T.pinv = (range T)ᗮ := by
  ext y
  rw [mem_ker, ← starProjection_apply_eq_zero_iff, eq_comm, eq_pinv_apply_iff, map_zero, eq_comm]
  exact and_iff_right (zero_mem _)

/-- `T⁺` vanishes on `(ran T)ᗮ`. -/
theorem pinv_apply_eq_zero_of_mem {y : F} (hy : y ∈ (range T)ᗮ) : T.pinv y = 0 := by
  rwa [← mem_ker, ker_pinv]

/-- **`ran T⁺ = (ker T)ᗮ`.** -/
theorem range_pinv : range T.pinv = (ker T)ᗮ := by
  refine le_antisymm (fun _ ⟨y, hy⟩ ↦ hy ▸ pinv_apply_mem T y) fun x hx ↦ ⟨T x, ?_⟩
  rw [pinv_apply_apply, starProjection_eq_self_iff.2 hx]

/-- The pseudo-inverse of the zero map is zero. -/
@[simp]
theorem pinv_zero [(ker (0 : E →ₗ[𝕜] F)).HasOrthogonalProjection]
    [(range (0 : E →ₗ[𝕜] F)).HasOrthogonalProjection] : (0 : E →ₗ[𝕜] F).pinv = 0 := by
  refine LinearMap.ext fun y ↦ pinv_apply_eq_zero_of_mem _ ?_
  rw [range_zero]
  simp

end HasOrthogonalProjection

section FiniteDimensional

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] (T : E →ₗ[𝕜] F)

/-- **The normal equations**: `T^* T T⁺ = T^*`. -/
theorem adjoint_comp_comp_pinv : adjoint T ∘ₗ T ∘ₗ T.pinv = adjoint T := by
  refine LinearMap.ext fun y ↦ ext_inner_left 𝕜 fun x ↦ ?_
  rw [comp_apply, comp_apply, apply_pinv_apply, adjoint_inner_right, adjoint_inner_right,
    ← sub_eq_zero, ← inner_sub_right]
  have hy : (range T).starProjection y - y ∈ (range T)ᗮ := by
    rw [← neg_mem_iff, neg_sub]
    exact sub_starProjection_mem_orthogonal y
  exact inner_right_of_mem_orthogonal (mem_range_self T x) hy

/-- `T^* T` is injective where `T` is. -/
theorem injective_adjoint_comp_self {T : E →ₗ[𝕜] F} (hT : Function.Injective T) :
    Function.Injective (adjoint T ∘ₗ T) := by
  rw [← ker_eq_bot, ker_adjoint_comp_self, ker_eq_bot.2 hT]

/-- **`T⁺ = (T^* T)⁻¹ T^*` for an injective `T`**: the pseudo-inverse is the solution of the
normal equations, with `T^* T` invertible. -/
theorem pinv_eq_of_injective (hT : Function.Injective T) :
    T.pinv = (LinearEquiv.ofInjectiveEndo (adjoint T ∘ₗ T)
      (injective_adjoint_comp_self hT)).symm.toLinearMap ∘ₗ adjoint T := by
  refine LinearMap.ext fun y ↦ ?_
  rw [comp_apply, LinearEquiv.coe_coe, LinearEquiv.eq_symm_apply,
    LinearEquiv.coe_ofInjectiveEndo, ← comp_apply, comp_assoc,
    adjoint_comp_comp_pinv]

/-- `T^*` takes its values in `(ker T)ᗮ`. -/
theorem adjoint_apply_mem_orthogonal_ker (y : F) : adjoint T y ∈ (ker T)ᗮ :=
  (orthogonal_ker T).symm ▸ mem_range_self _ y

/-- **`T⁺ = (T^* T)ᴰ T^*`**, for every `T`, injective or not: the pseudo-inverse is the Drazin
inverse of `T^* T` (`Module.End.drazinInverse`) after `T^*`.  `T^* T` maps `(ker T)ᗮ`, which
contains the range of `T^*`, into itself and is injective there, so that its Drazin inverse
inverts it there; the solution of the normal equations in `(ker T)ᗮ` is `T⁺ y`.  This identifies
the generalised inverses of the normal operator, taken with the Drazin inverse (which needs no
inner product), with the pseudo-inverse. -/
theorem pinv_eq_drazinInverse_comp_adjoint :
    T.pinv = Module.End.drazinInverse (adjoint T ∘ₗ T) ∘ₗ adjoint T := by
  have hp : ∀ x ∈ (ker T)ᗮ, (adjoint T ∘ₗ T) x ∈ (ker T)ᗮ := fun x _ ↦
    adjoint_apply_mem_orthogonal_ker T (T x)
  have hinj : Disjoint (ker T)ᗮ (ker (adjoint T ∘ₗ T)) := by
    rw [ker_adjoint_comp_self]
    exact (orthogonal_disjoint _).symm
  refine LinearMap.ext fun y ↦ ((eq_pinv_apply_iff T).2 ⟨?_, ?_⟩).symm
  · exact Module.End.drazinInverse_apply_mem_of_mem hp hinj (adjoint_apply_mem_orthogonal_ker T y)
  · have h := Module.End.apply_drazinInverse_apply_of_mem hp hinj
      (adjoint_apply_mem_orthogonal_ker T y)
    refine (eq_starProjection_of_mem_of_inner_eq_zero (mem_range_self T _) fun w hw ↦ ?_).symm
    obtain ⟨u, rfl⟩ := hw
    rw [← adjoint_inner_left, map_sub, comp_apply, ← comp_apply (adjoint T) T, h, sub_self,
      inner_zero_left]

end FiniteDimensional

end LinearMap
