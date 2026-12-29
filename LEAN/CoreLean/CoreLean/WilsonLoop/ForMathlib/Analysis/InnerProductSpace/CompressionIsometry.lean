module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.Compression
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ProjCompress
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Determinant
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.Intertwine

/-!
# Compressions transported by a linear isometry

If a linear isometry equivalence `e : E ≃ₗᵢ E'` carries an operator `A` of `E` to an operator `A'`
of `E'` (`e ∘ A = A' ∘ e`), it carries the compression of `A` to a subspace `K` to the compression
of `A'` to `e(K)`; in particular the two compressions have the same determinant.  If moreover `e`
carries the range of a map `D` to the range of `D'`, it carries `(1 - Π_D) A (1 - Π_D)` to
`(1 - Π_{D'}) A' (1 - Π_{D'})`.

## Main statements

* `LinearMap.compress_map_submoduleMap_apply`: `A'.compress (e K) (e x) = e (A.compress K x)`.
* `LinearMap.det_compress_map_of_semiconj`: `det (A'.compress (e K)) = det (A.compress K)`.
* `LinearMap.projCompress_map_apply`: `P_{e K} A' P_{e K} (e x) = e (P_K A P_K x)`.
* `LinearMap.projCompress_orthogonal_range_map_apply`: the same for `K = (ran D)ᗮ`, when
  `D' ∘ e_F = e ∘ D`.
* `LinearMap.adjoint_comp_eq_of_comp_eq`: if `D' ∘ e_F = e ∘ D` for linear isometries `e`, `e_F`,
  then `D'ᵀ ∘ e = e_F ∘ Dᵀ`.

## Implementation notes

A Mathlib candidate, with `ProjCompress.lean`, next to `Submodule.starProjection` in
`Mathlib/Analysis/InnerProductSpace/Projection/Basic.lean`.
-/

@[expose] public section

open Function Module Submodule

namespace LinearMap

variable {𝕜 E E' : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup E'] [InnerProductSpace 𝕜 E'] {A : E →ₗ[𝕜] E} {A' : E' →ₗ[𝕜] E'}
  (e : E ≃ₗᵢ[𝕜] E')

/-- **`P_K A P_K` is transported by a linear isometry**: if `e ∘ A = A' ∘ e`, then
`P_{K'} A' P_{K'}` at `e x` is `e (P_K A P_K x)` for `K' = e(K)`. -/
theorem projCompress_map_apply (hA : Semiconj e A A') {K : Submodule 𝕜 E}
    {K' : Submodule 𝕜 E'} [K.HasOrthogonalProjection] [K'.HasOrthogonalProjection]
    (hK : K' = K.map (e.toLinearEquiv : E →ₗ[𝕜] E')) (x : E) :
    A'.projCompress K' (e x) = e (A.projCompress K x) := by
  subst hK
  simp [projCompress_apply, starProjection_map_apply, ← hA.eq]

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 E']

/-- **The compression is transported by a linear isometry**: if `e ∘ A = A' ∘ e`, then the
compression of `A'` to `e(K)` at `e x` is `e` of the compression of `A` to `K` at `x`. -/
theorem compress_map_submoduleMap_apply (hA : Semiconj e A A') (K : Submodule 𝕜 E) (x : K) :
    A'.compress (K.map (e.toLinearEquiv : E →ₗ[𝕜] E')) (e.toLinearEquiv.submoduleMap K x) =
      e.toLinearEquiv.submoduleMap K (A.compress K x) := by
  apply Subtype.ext
  rw [coe_compress_apply, LinearEquiv.submoduleMap_apply, LinearEquiv.submoduleMap_apply,
    coe_compress_apply, starProjection_map_apply]
  simp [← hA.eq]

/-- **The determinant of a compression is invariant under a linear isometry**: if
`e ∘ A = A' ∘ e`, then `det (A'.compress (e K)) = det (A.compress K)`. -/
theorem det_compress_map_of_semiconj (hA : Semiconj e A A') (K : Submodule 𝕜 E) :
    LinearMap.det (A'.compress (K.map (e.toLinearEquiv : E →ₗ[𝕜] E'))) =
      LinearMap.det (A.compress K) :=
  det_eq_of_semiconj (e.toLinearEquiv.submoduleMap K) fun x ↦
    (compress_map_submoduleMap_apply e hA K x).symm

/-- **`(1 - Π_D) A (1 - Π_D)` is transported by a linear isometry**: if `e ∘ A = A' ∘ e` and
`D' ∘ e_F = e ∘ D`, then `e` carries `(ran D)ᗮ` onto `(ran D')ᗮ`, and
`P_{(ran D')ᗮ} A' P_{(ran D')ᗮ} (e x) = e (P_{(ran D)ᗮ} A P_{(ran D)ᗮ} x)`. -/
theorem projCompress_orthogonal_range_map_apply (hA : Semiconj e A A') {F F' : Type*}
    [AddCommGroup F] [Module 𝕜 F] [AddCommGroup F'] [Module 𝕜 F'] {D : F →ₗ[𝕜] E}
    {D' : F' →ₗ[𝕜] E'} (eF : F ≃ₗ[𝕜] F')
    (hD : D' ∘ₗ (eF : F →ₗ[𝕜] F') = (e.toLinearEquiv : E →ₗ[𝕜] E') ∘ₗ D) (x : E) :
    A'.projCompress (range D')ᗮ (e x) = e (A.projCompress (range D)ᗮ x) :=
  projCompress_map_apply e hA
    (by rw [range_eq_map_of_comp_eq eF e.toLinearEquiv hD, map_orthogonal_equiv]) x

/-- **The adjoint is transported by linear isometries**: if `D' ∘ e_F = e ∘ D` for linear isometry
equivalences `e`, `e_F`, then `D'ᵀ ∘ e = e_F ∘ Dᵀ`, the adjoint of an isometry equivalence being its
inverse. -/
theorem adjoint_comp_eq_of_comp_eq {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [NormedAddCommGroup F'] [InnerProductSpace 𝕜 F'] [FiniteDimensional 𝕜 F]
    [FiniteDimensional 𝕜 F'] {D : F →ₗ[𝕜] E} {D' : F' →ₗ[𝕜] E'} (eF : F ≃ₗᵢ[𝕜] F')
    (hD : D' ∘ₗ (eF.toLinearEquiv : F →ₗ[𝕜] F') = (e.toLinearEquiv : E →ₗ[𝕜] E') ∘ₗ D) :
    D'.adjoint ∘ₗ (e.toLinearEquiv : E →ₗ[𝕜] E') =
      (eF.toLinearEquiv : F →ₗ[𝕜] F') ∘ₗ D.adjoint := by
  have hD' : D' = (e.toLinearEquiv : E →ₗ[𝕜] E') ∘ₗ D ∘ₗ (eF.symm.toLinearEquiv : F' →ₗ[𝕜] F) := by
    rw [← comp_assoc, ← hD]
    ext x
    simp
  rw [hD', adjoint_comp, adjoint_comp]
  have h1 := e.adjoint_toLinearMap_eq_symm
  have h2 := eF.symm.adjoint_toLinearMap_eq_symm
  ext x
  simp_all

end LinearMap
