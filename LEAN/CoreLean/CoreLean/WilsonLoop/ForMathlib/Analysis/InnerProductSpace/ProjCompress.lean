module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Compression
public import CoreLean.WilsonLoop.ForMathlib.RepresentationTheory.Unitary

/-!
# The compression of an operator by an orthogonal projection, as an operator of the whole space

For an operator `A` of an inner product space `E` and a subspace `K` with an orthogonal projection
`P_K`, the operator `P_K A P_K` of `E` is the compression of `A` to `K` (`LinearMap.compress`)
extended by zero on `Kᗮ`.  With `K = (ran D)ᗮ` for a map `D` into `E` it is
`(1 - Π_D) A (1 - Π_D)`, `Π_D` the orthogonal projection onto the range of `D`: the gauge
invariant part `h = (1 - Π_D) 𝐇 (1 - Π_D)` of the Hessian `𝐇` (Supplement
`S-eq:gauge-invariant-hessian`), which vanishes on `ran D` and is symmetric when `𝐇` is.

## Main definitions

* `LinearMap.projCompress A K`: the operator `P_K A P_K` of `E`.

## Main statements

* `LinearMap.projCompress_apply_eq_coe_compress`: it is the compression `A.compress K` of
  `Compression.lean`, read on `E` through `P_K`; `LinearMap.compress_projCompress`: its
  compression to `K` is that of `A`.
* `LinearMap.projCompress_apply_of_mem_orthogonal`, `LinearMap.projCompress_comp_eq_zero`: it
  vanishes on `Kᗮ`, so `P_K A P_K D = 0` when `ran D ≤ Kᗮ`.
* `LinearMap.inner_projCompress_apply_of_mem`: on `K` its form is that of `A`.
* `LinearMap.IsSymmetric.projCompress`: it is symmetric when `A` is.
* `Representation.IsUnitary.starProjection_apply`: **the orthogonal projection onto an invariant
  subspace of a unitary representation commutes with the representation**;
  `Representation.IsUnitary.orthogonal_mem_invtSubmodule`: its orthogonal complement is invariant.
* `Representation.IsIntertwiningMap.projCompress`: `P_K A P_K` commutes with a unitary
  representation which commutes with `A` and preserves `K`.

## Implementation notes

A Mathlib candidate, next to `Submodule.starProjection` in
`Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean`.
-/

@[expose] public section

open LinearMap
open scoped InnerProductSpace

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- **The compression of `A` by the orthogonal projection onto `K`**, the operator `P_K A P_K` of
the whole space: the compression `A.compress K` extended by zero on `Kᗮ`.  For `K = (ran D)ᗮ` it is
`(1 - Π_D) A (1 - Π_D)`. -/
noncomputable def projCompress (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) [K.HasOrthogonalProjection] :
    E →ₗ[𝕜] E :=
  (K.starProjection : E →ₗ[𝕜] E) ∘ₗ A ∘ₗ (K.starProjection : E →ₗ[𝕜] E)

variable (A : E →ₗ[𝕜] E) (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]

theorem projCompress_apply (x : E) :
    A.projCompress K x = K.starProjection (A (K.starProjection x)) :=
  rfl

/-- **`P_K A P_K` is the compression `A.compress K` read on `E`**:
`P_K A P_K x = ι_K (A.compress K (P_K x))`. -/
theorem projCompress_apply_eq_coe_compress [FiniteDimensional 𝕜 E] (x : E) :
    A.projCompress K x = (A.compress K (K.orthogonalProjectionOnto x) : E) := by
  rw [projCompress_apply, coe_compress_apply, Submodule.starProjection_apply]
  rfl

/-- **The compression of `P_K A P_K` to `K` is that of `A`.** -/
theorem compress_projCompress [FiniteDimensional 𝕜 E] :
    (A.projCompress K).compress K = A.compress K := by
  ext x
  rw [coe_compress_apply, coe_compress_apply, projCompress_apply,
    K.starProjection_eq_self_iff.2 x.2,
    K.starProjection_eq_self_iff.2 (K.starProjection_apply_mem _)]

/-- `P_K A P_K` vanishes on `Kᗮ`. -/
theorem projCompress_apply_of_mem_orthogonal {x : E} (hx : x ∈ Kᗮ) : A.projCompress K x = 0 := by
  rw [projCompress_apply, K.starProjection_apply_eq_zero_iff.2 hx, map_zero, map_zero]

/-- **`P_K A P_K D = 0` when the range of `D` lies in `Kᗮ`**: for `K = (ran D)ᗮ`,
`(1 - Π_D) A (1 - Π_D) D = 0`. -/
theorem projCompress_comp_eq_zero {D : F →ₗ[𝕜] E} (hD : range D ≤ Kᗮ) :
    A.projCompress K ∘ₗ D = 0 :=
  LinearMap.ext fun y ↦ A.projCompress_apply_of_mem_orthogonal K (hD (LinearMap.mem_range_self D y))

/-- **On `K` the form of `P_K A P_K` is that of `A`**: `⟪x, P_K A P_K x⟫ = ⟪x, A x⟫` for
`x ∈ K`; for `K = (ran D)ᗮ`, the gauge invariant part of the Hessian has the form of the Hessian
on the forms orthogonal to the gauge directions. -/
theorem inner_projCompress_apply_of_mem {x : E} (hx : x ∈ K) :
    ⟪x, A.projCompress K x⟫_𝕜 = ⟪x, A x⟫_𝕜 := by
  rw [projCompress_apply, K.starProjection_eq_self_iff.2 hx,
    ← K.inner_starProjection_left_eq_right, K.starProjection_eq_self_iff.2 hx]

variable {A} in
/-- **`P_K A P_K` is symmetric when `A` is.** -/
theorem IsSymmetric.projCompress (hA : A.IsSymmetric) : (A.projCompress K).IsSymmetric :=
  fun x y ↦ by
    simp only [projCompress_apply]
    rw [K.inner_starProjection_left_eq_right, hA, ← K.inner_starProjection_left_eq_right]

end LinearMap

namespace Representation

variable {𝕜 E F G : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [Group G] {ρ : Representation 𝕜 G E}

namespace IsUnitary

/-- **`ρ g` as a linear isometry equivalence**, for a unitary representation `ρ`. -/
def linearIsometryEquiv (hρ : ρ.IsUnitary) (g : G) : E ≃ₗᵢ[𝕜] E where
  toLinearMap := ρ g
  invFun := ρ g⁻¹
  left_inv := ρ.inv_self_apply g
  right_inv := ρ.self_inv_apply g
  norm_map' := hρ.norm_map g

@[simp]
theorem linearIsometryEquiv_apply (hρ : ρ.IsUnitary) (g : G) (x : E) :
    hρ.linearIsometryEquiv g x = ρ g x :=
  rfl

/-- The image of an invariant subspace under `ρ g` is the subspace. -/
theorem map_eq_of_mem_invtSubmodule (hρ : ρ.IsUnitary) {K : Submodule 𝕜 E}
    (hK : K ∈ ρ.invtSubmodule) (g : G) :
    K.map ((hρ.linearIsometryEquiv g).toLinearEquiv : E →ₗ[𝕜] E) = K := by
  rw [ρ.mem_invtSubmodule] at hK
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 (hK g)) fun x hx ↦ ⟨ρ g⁻¹ x, hK g⁻¹ hx, ?_⟩
  exact ρ.self_inv_apply g x

/-- **The orthogonal projection onto an invariant subspace of a unitary representation commutes
with the representation**: `P_K (ρ g x) = ρ g (P_K x)` (Mathlib's
`Submodule.starProjection_map_apply`, `K` being its own image under `ρ g`). -/
theorem starProjection_apply (hρ : ρ.IsUnitary) (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    (hK : K ∈ ρ.invtSubmodule) (g : G) (x : E) :
    K.starProjection (ρ g x) = ρ g (K.starProjection x) := by
  have h := Submodule.starProjection_map_apply (hρ.linearIsometryEquiv g) K (ρ g x)
  simp only [hρ.map_eq_of_mem_invtSubmodule hK] at h
  rw [h, ← hρ.linearIsometryEquiv_apply g x, LinearIsometryEquiv.symm_apply_apply]
  rfl

/-- **The orthogonal complement of an invariant subspace of a unitary representation is
invariant.** -/
theorem orthogonal_mem_invtSubmodule (hρ : ρ.IsUnitary) {K : Submodule 𝕜 E}
    (hK : K ∈ ρ.invtSubmodule) : Kᗮ ∈ ρ.invtSubmodule := by
  rw [ρ.mem_invtSubmodule] at hK ⊢
  intro g x hx w hw
  rw [← hρ g⁻¹ w (ρ g x), Representation.inv_self_apply]
  exact hx _ (hK g⁻¹ hw)

end IsUnitary

/-- **`P_K A P_K` commutes with a unitary representation which commutes with `A` and preserves
`K`.** -/
theorem IsIntertwiningMap.projCompress (hρ : ρ.IsUnitary) {A : E →ₗ[𝕜] E}
    (hA : ρ.IsIntertwiningMap ρ A) (K : Submodule 𝕜 E) [K.HasOrthogonalProjection]
    (hK : K ∈ ρ.invtSubmodule) : ρ.IsIntertwiningMap ρ (A.projCompress K) :=
  ⟨fun g x ↦ by
    simp only [LinearMap.projCompress_apply, hρ.starProjection_apply K hK, hA.isIntertwining]⟩

/-- **The range of an intertwining map is invariant.** -/
theorem IsIntertwiningMap.range_mem_invtSubmodule {σ : Representation 𝕜 G F} {D : F →ₗ[𝕜] E}
    (hD : σ.IsIntertwiningMap ρ D) : range D ∈ ρ.invtSubmodule := by
  rw [ρ.mem_invtSubmodule]
  rintro g _ ⟨y, rfl⟩
  exact ⟨σ g y, hD.isIntertwining g y⟩

/-- **The gauge invariant part `(1 - Π_D) A (1 - Π_D)` of an operator commutes with a unitary
representation which commutes with `A` and with which `D` intertwines** (Supplement
`S-eq:gauge-invariant-hessian`, `S-sec:symbols`, "Cosets": `h` commutes with `T_p` when `𝐇` and
`D` do). -/
theorem IsIntertwiningMap.projCompress_orthogonal_range [FiniteDimensional 𝕜 E]
    {σ : Representation 𝕜 G F} (hρ : ρ.IsUnitary) {A : E →ₗ[𝕜] E}
    (hA : ρ.IsIntertwiningMap ρ A) {D : F →ₗ[𝕜] E} (hD : σ.IsIntertwiningMap ρ D) :
    ρ.IsIntertwiningMap ρ (A.projCompress (range D)ᗮ) :=
  hA.projCompress hρ _ (hρ.orthogonal_mem_invtSubmodule hD.range_mem_invtSubmodule)

end Representation
