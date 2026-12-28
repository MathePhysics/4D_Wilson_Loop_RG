module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Compression
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.PseudoInverse

/-!
# Bounds of the pseudo-inverse of a coercive map

Let `T : E → F` be a linear map of inner product spaces with `c ‖x‖ ≤ ‖T x‖` for the `x`
orthogonal to `ker T`, `c > 0`.  Then the pseudo-inverse `T⁺` (`LinearMap.pinv`) has the norm at
most `c⁻¹`, and `T T⁺` is an orthogonal projection, of norm at most `1`.  For an injective `T` the
inverse of the normal operator is `(T^* T)⁻¹ = T⁺ (T⁺)^*`.  So the inverse `G = (T^* T)⁻¹` of a
form `‖T x‖²` is bounded by `c⁻²`, `T G` by `c⁻¹` and `T G T^*` by `1`, without a square root of
`G`.

The last bound for the parts of a sum of squares does not need the pseudo-inverse: if the forms
`‖A x‖²` and `‖C x‖²` are at most `re ⟪x, H x⟫`, then `‖A H⁻¹ C^* y‖ ≤ ‖y‖`
(`LinearMap.norm_apply_le_of_inner_apply_self_eq`).  This is the energy estimate for the solution
`x` of `H x = C^* y`.

## Main definitions

* `ContinuousLinearMap.pinv T`: the pseudo-inverse of a map of finite-dimensional spaces, as a
  continuous linear map.

## Main statements

* `LinearMap.norm_pinv_apply_le`, `LinearMap.norm_apply_pinv_apply_le`: `‖T⁺ y‖ ≤ c⁻¹ ‖y‖` and
  `‖T T⁺ y‖ ≤ ‖y‖`.
* `LinearMap.norm_apply_le_of_inner_apply_self_eq`: the energy estimate.
* `ContinuousLinearMap.ringInverse_adjoint_comp_self`: `(T^* T)⁻¹ = T⁺ (T⁺)^*` for an injective
  `T` (`LinearMap.ringInverse_adjoint_comp_self`), and
  `ContinuousLinearMap.comp_ringInverse_adjoint_comp_self`: `T (T^* T)⁻¹ = (T⁺)^*`.
* `ContinuousLinearMap.comp_pinv_comp_self`, `ContinuousLinearMap.pinv_comp_comp_pinv`,
  `ContinuousLinearMap.adjoint_pinv_comp_adjoint`, `ContinuousLinearMap.adjoint_pinv_comp_self`: the
  identities of Moore and Penrose, `T T⁺ T = T`, `T⁺ T T⁺ = T⁺`, `(T T⁺)^* = T T⁺`,
  `(T⁺ T)^* = T⁺ T`.
* `ContinuousLinearMap.pinv_smul`: `(c T)⁺ = c⁻¹ T⁺`.
* `ContinuousLinearMap.pinv_sub_pinv`: the exact difference of the pseudo-inverses of two injective
  maps, `S⁺ - T⁺ = -S⁺ (S - T) T⁺ + S⁺ (S⁺)^* (S - T)^* (1 - T T⁺)`.
* `ContinuousLinearMap.norm_pinv_le`, `ContinuousLinearMap.norm_ringInverse_adjoint_comp_self_le`:
  the bounds of the operator norms.

## Implementation notes

A Mathlib candidate, with `Analysis/InnerProductSpace/PseudoInverse.lean`, for a new file
`Mathlib/Analysis/InnerProductSpace/PseudoInverse.lean`.

## References

* Supplement (`BALABAN_SUPPLEMENT.tex`) `S-prop:top-level` (c), where the energies of the
  constrained covariance are used in this way, and `S-prop:current-terms` (d).
-/

@[expose] public section

open Submodule
open scoped InnerProductSpace

noncomputable section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

section HasOrthogonalProjection

variable (T : E →ₗ[𝕜] F) [(ker T).HasOrthogonalProjection] [(range T).HasOrthogonalProjection]

/-- **`T T⁺` does not increase the norm**: it is the orthogonal projection onto the range. -/
theorem norm_apply_pinv_apply_le (y : F) : ‖T (T.pinv y)‖ ≤ ‖y‖ := by
  rw [apply_pinv_apply]
  exact (range T).norm_starProjection_apply_le y

variable {T} in
/-- **The bound of the pseudo-inverse**: `‖T⁺ y‖ ≤ c⁻¹ ‖y‖` if `c ‖x‖ ≤ ‖T x‖` for the `x`
orthogonal to the kernel. -/
theorem norm_pinv_apply_le {c : ℝ} (hc : 0 < c) (hT : ∀ x ∈ (ker T)ᗮ, c * ‖x‖ ≤ ‖T x‖) (y : F) :
    ‖T.pinv y‖ ≤ c⁻¹ * ‖y‖ :=
  (le_inv_mul_iff₀ hc).2 ((hT _ (pinv_apply_mem T y)).trans (norm_apply_pinv_apply_le T y))

end HasOrthogonalProjection

/-- **The energy estimate**: let `‖A z‖²` and `‖C z‖²` be at most `re ⟪z, H z⟫` at `z = x`.  If
`x` solves `H x = C^* y`, of which only `⟪x, H x⟫ = ⟪C x, y⟫` is used, then `‖A x‖ ≤ ‖y‖`.  So
`A H⁻¹ C^*` has the norm at most `1`.  With `A = c • id` it bounds `H⁻¹ C^*` by `c⁻¹`. -/
theorem norm_apply_le_of_inner_apply_self_eq {F' : Type*} [NormedAddCommGroup F']
    [InnerProductSpace 𝕜 F'] {H : E →ₗ[𝕜] E} {A : E →ₗ[𝕜] F'} {C : E →ₗ[𝕜] F} {x : E} {y : F}
    (hA : ‖A x‖ ^ 2 ≤ RCLike.re ⟪x, H x⟫_𝕜) (hC : ‖C x‖ ^ 2 ≤ RCLike.re ⟪x, H x⟫_𝕜)
    (h : ⟪x, H x⟫_𝕜 = ⟪C x, y⟫_𝕜) : ‖A x‖ ≤ ‖y‖ := by
  have hy : RCLike.re ⟪x, H x⟫_𝕜 ≤ ‖C x‖ * ‖y‖ := h ▸ re_inner_le_norm _ _
  have hCy : ‖C x‖ ≤ ‖y‖ := by
    rcases (norm_nonneg (C x)).eq_or_lt' with h0 | h0
    · exact h0 ▸ norm_nonneg y
    · exact le_of_mul_le_mul_left ((sq _).symm.trans_le (hC.trans hy)) h0
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg y) |>.2
  exact hA.trans (hy.trans ((mul_le_mul_of_nonneg_right hCy (norm_nonneg y)).trans (sq _).ge))

end LinearMap

namespace ContinuousLinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The pseudo-inverse of a map of finite-dimensional inner product spaces** (`LinearMap.pinv`) as
a continuous linear map. -/
def pinv (T : E →L[𝕜] F) : F →L[𝕜] E :=
  LinearMap.toContinuousLinearMap (T : E →ₗ[𝕜] F).pinv

variable {S T : E →L[𝕜] F}

@[simp]
theorem coe_pinv (T : E →L[𝕜] F) : (T.pinv : F →ₗ[𝕜] E) = (T : E →ₗ[𝕜] F).pinv :=
  rfl

theorem pinv_apply (T : E →L[𝕜] F) (y : F) : T.pinv y = (T : E →ₗ[𝕜] F).pinv y :=
  rfl

/-- `T T⁺` is the orthogonal projection onto the range. -/
theorem comp_pinv (T : E →L[𝕜] F) : T ∘L T.pinv = T.range.starProjection :=
  ContinuousLinearMap.ext (LinearMap.apply_pinv_apply (T : E →ₗ[𝕜] F))

/-- `T⁺ T = 1` for an injective `T`. -/
theorem pinv_comp_of_injective (hT : Function.Injective T) : T.pinv ∘L T = .id 𝕜 E :=
  ContinuousLinearMap.ext
    (LinearMap.congr_fun (LinearMap.pinv_comp_of_injective (T : E →ₗ[𝕜] F) hT))

/-- `T T⁺ T = T`. -/
theorem comp_pinv_comp_self (T : E →L[𝕜] F) : T ∘L T.pinv ∘L T = T := ext fun x ↦
  (LinearMap.apply_pinv_apply (T : E →ₗ[𝕜] F) (T x)).trans
    (Submodule.starProjection_eq_self_iff.2 (LinearMap.mem_range_self (T : E →ₗ[𝕜] F) x))

/-- `T⁺ T T⁺ = T⁺`. -/
theorem pinv_comp_comp_pinv (T : E →L[𝕜] F) : T.pinv ∘L T ∘L T.pinv = T.pinv := ext fun y ↦
  (LinearMap.pinv_apply_apply (T : E →ₗ[𝕜] F) (T.pinv y)).trans
    (Submodule.starProjection_eq_self_iff.2 (LinearMap.pinv_apply_mem _ y))

/-- `(c T)⁺ = c⁻¹ T⁺`. -/
theorem pinv_smul (c : 𝕜) (T : E →L[𝕜] F) : (c • T).pinv = c⁻¹ • T.pinv := by
  refine coe_injective ?_
  rw [toLinearMap_smul, coe_pinv, coe_pinv, toLinearMap_smul,
    LinearMap.pinv_eq_drazinInverse_comp_adjoint, LinearMap.pinv_eq_drazinInverse_comp_adjoint]
  simp only [map_smulₛₗ, LinearMap.smul_comp, LinearMap.comp_smul, smul_smul,
    Module.End.drazinInverse_smul]
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc' : (starRingEnd 𝕜) c ≠ 0 := (map_ne_zero _).2 hc
    congr 1
    field_simp

/-- **`‖T T⁺‖ ≤ 1`.** -/
theorem norm_comp_pinv_le (T : E →L[𝕜] F) : ‖T ∘L T.pinv‖ ≤ 1 :=
  opNorm_le_bound _ zero_le_one fun y ↦ by
    rw [one_mul]
    exact LinearMap.norm_apply_pinv_apply_le (T : E →ₗ[𝕜] F) y

/-- **`‖1 - T T⁺‖ ≤ 1`**: the orthogonal projection onto `(ran T)ᗮ`. -/
theorem norm_id_sub_comp_pinv_le (T : E →L[𝕜] F) : ‖.id 𝕜 F - T ∘L T.pinv‖ ≤ 1 := by
  rw [comp_pinv, ← starProjection_orthogonal]
  exact T.rangeᗮ.starProjection_norm_le

variable {c : ℝ}

/-- **The bound of the pseudo-inverse of a coercive map**: `‖T⁺‖ ≤ c⁻¹` if `c ‖x‖ ≤ ‖T x‖`. -/
theorem norm_pinv_le (hc : 0 < c) (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) : ‖T.pinv‖ ≤ c⁻¹ :=
  opNorm_le_bound _ (inv_nonneg.2 hc.le) (LinearMap.norm_pinv_apply_le hc fun x _ ↦ hT x)

omit [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F] in
/-- A coercive map is injective. -/
theorem injective_of_forall_mul_norm_le (hc : 0 < c) (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) :
    Function.Injective T :=
  (injective_iff_map_eq_zero T).2 fun x hx ↦ norm_le_zero_iff.1
    (nonpos_of_mul_nonpos_right ((hT x).trans_eq (by rw [hx, norm_zero])) hc)

variable [CompleteSpace E] [CompleteSpace F]

/-- **`(T^* T)⁻¹ = T⁺ (T⁺)^*`** for an injective `T`. -/
theorem ringInverse_adjoint_comp_self (hT : Function.Injective T) :
    Ring.inverse (adjoint T ∘L T) = T.pinv ∘L adjoint T.pinv := by
  refine coe_injective ?_
  rw [coe_ringInverse, toLinearMap_comp, toLinearMap_comp, ← adjoint_toLinearMap,
    ← adjoint_toLinearMap, coe_pinv]
  exact LinearMap.ringInverse_adjoint_comp_self hT

/-- `T⁺ = (T^* T)⁻¹ T^*` for an injective `T`. -/
theorem pinv_eq_ringInverse_comp_adjoint (hT : Function.Injective T) :
    T.pinv = Ring.inverse (adjoint T ∘L T) ∘L adjoint T := by
  refine coe_injective ?_
  rw [toLinearMap_comp, coe_ringInverse, toLinearMap_comp, ← adjoint_toLinearMap, coe_pinv]
  exact LinearMap.pinv_eq_ringInverse_comp_adjoint hT

/-- `‖(T⁺)^*‖ ≤ c⁻¹` if `c ‖x‖ ≤ ‖T x‖`. -/
theorem norm_adjoint_pinv_le (hc : 0 < c) (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) : ‖adjoint T.pinv‖ ≤ c⁻¹ :=
  (LinearIsometryEquiv.norm_map _ _).trans_le (norm_pinv_le hc hT)

/-! ### Identities of the projections `T T⁺` and `T⁺ T` -/

/-- `(T⁺)^* T^* = T T⁺`. -/
theorem adjoint_pinv_comp_adjoint (T : E →L[𝕜] F) :
    adjoint T.pinv ∘L adjoint T = T ∘L T.pinv := by
  refine coe_injective ?_
  rw [toLinearMap_comp, ← adjoint_toLinearMap, ← adjoint_toLinearMap, coe_pinv]
  exact LinearMap.adjoint_pinv_comp_adjoint (T : E →ₗ[𝕜] F)

omit [CompleteSpace F] in
/-- `(T⁺ T)^* = T⁺ T`: the orthogonal projection onto `(ker T)ᗮ`. -/
theorem adjoint_pinv_comp_self (T : E →L[𝕜] F) : adjoint (T.pinv ∘L T) = T.pinv ∘L T := by
  have h : T.pinv ∘L T = (LinearMap.ker (T : E →ₗ[𝕜] F))ᗮ.starProjection :=
    ext (LinearMap.pinv_apply_apply (T : E →ₗ[𝕜] F))
  rw [h]
  exact isSelfAdjoint_starProjection _

/-- `1 - T T⁺` is self-adjoint. -/
theorem adjoint_id_sub_comp_pinv (T : E →L[𝕜] F) :
    adjoint (.id 𝕜 F - T ∘L T.pinv) = .id 𝕜 F - T ∘L T.pinv := by
  rw [map_sub, adjoint_id, adjoint_comp, adjoint_pinv_comp_adjoint]

/-- `T T⁺ (T⁺)^* = (T⁺)^*`. -/
theorem comp_pinv_comp_adjoint_pinv (T : E →L[𝕜] F) :
    T ∘L T.pinv ∘L adjoint T.pinv = adjoint T.pinv := by
  rw [← comp_assoc, ← adjoint_pinv_comp_adjoint, comp_assoc, ← adjoint_comp, ← adjoint_comp,
    comp_assoc, pinv_comp_comp_pinv]

/-- `T (T^* T)⁻¹ = (T⁺)^*` for an injective `T`. -/
theorem comp_ringInverse_adjoint_comp_self (hT : Function.Injective T) :
    T ∘L Ring.inverse (adjoint T ∘L T) = adjoint T.pinv := by
  rw [ringInverse_adjoint_comp_self hT, comp_pinv_comp_adjoint_pinv]

/-- `T^* (1 - T T⁺) = 0`: the normal equations. -/
theorem adjoint_comp_id_sub_comp_pinv (T : E →L[𝕜] F) :
    adjoint T ∘L (.id 𝕜 F - T ∘L T.pinv) = 0 := by
  rw [← adjoint_id_sub_comp_pinv, ← adjoint_comp, sub_comp, id_comp, comp_assoc,
    comp_pinv_comp_self, sub_self, map_zero]

/-- `‖A^* (1 - T T⁺)‖ ≤ ‖A‖`. -/
theorem norm_adjoint_comp_id_sub_comp_pinv_le (T A : E →L[𝕜] F) :
    ‖adjoint A ∘L (.id 𝕜 F - T ∘L T.pinv)‖ ≤ ‖A‖ :=
  (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (norm_id_sub_comp_pinv_le T)).trans_eq (LinearIsometryEquiv.norm_map _ A))

omit [CompleteSpace E] [CompleteSpace F] in
/-- `1 - T T⁺` is idempotent. -/
theorem id_sub_comp_pinv_comp_self (T : E →L[𝕜] F) :
    (.id 𝕜 F - T ∘L T.pinv) ∘L (.id 𝕜 F - T ∘L T.pinv) = .id 𝕜 F - T ∘L T.pinv := by
  rw [comp_pinv, ← starProjection_orthogonal]
  exact T.rangeᗮ.isIdempotentElem_starProjection

/-! ### The difference of two pseudo-inverses -/

/-- **The difference of the pseudo-inverses of two injective maps**:
`S⁺ - T⁺ = -S⁺ (S - T) T⁺ + S⁺ (S⁺)^* (S - T)^* (1 - T T⁺)`. -/
theorem pinv_sub_pinv (hS : Function.Injective S) :
    S.pinv - T.pinv = -(S.pinv ∘L (S - T) ∘L T.pinv) +
      S.pinv ∘L adjoint S.pinv ∘L adjoint (S - T) ∘L (.id 𝕜 F - T ∘L T.pinv) := by
  have h₁ : S.pinv ∘L (S - T) ∘L T.pinv = T.pinv - S.pinv ∘L T ∘L T.pinv := by
    rw [sub_comp, comp_sub, ← comp_assoc, pinv_comp_of_injective hS, id_comp]
  have h₂ : S.pinv ∘L adjoint S.pinv ∘L adjoint (S - T) ∘L (.id 𝕜 F - T ∘L T.pinv) =
      S.pinv - S.pinv ∘L T ∘L T.pinv := by
    rw [map_sub, sub_comp, adjoint_comp_id_sub_comp_pinv, sub_zero, ← comp_assoc (adjoint S.pinv),
      adjoint_pinv_comp_adjoint, ← comp_assoc, ← comp_assoc, pinv_comp_of_injective hS, id_comp,
      comp_sub, comp_id]
  rw [h₁, h₂]
  abel

/-! ### The inverse of the normal operator -/

/-- `T^* T` is invertible for an injective `T`. -/
theorem isUnit_adjoint_comp_self (hT : Function.Injective T) : IsUnit (adjoint T ∘L T) := by
  have h : Function.Surjective (adjoint T) := by
    rw [← coe_coe, ← adjoint_toLinearMap]
    exact LinearMap.surjective_adjoint_iff.2 hT
  simpa only [adjoint_adjoint] using isUnit_self_comp_adjoint h

/-- **The bound of the inverse of a coercive form**: `‖(T^* T)⁻¹‖ ≤ c⁻²` if `c ‖x‖ ≤ ‖T x‖`
(`norm_ringInverse_le_of_forall_mul_sq_le_re_inner`). -/
theorem norm_ringInverse_adjoint_comp_self_le {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] {T : E →L[𝕜] F} {c : ℝ} (hc : 0 < c) (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) :
    ‖Ring.inverse (adjoint T ∘L T)‖ ≤ (c ^ 2)⁻¹ :=
  norm_ringInverse_le_of_forall_mul_sq_le_re_inner (pow_pos hc 2) fun v ↦ by
    rw [comp_apply, adjoint_inner_right, inner_self_eq_norm_sq, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg v)) (hT v) 2

end ContinuousLinearMap
