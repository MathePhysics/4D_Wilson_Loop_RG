module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Conjugation by a linear isometric equivalence and adjoints

For a linear isometric equivalence `e : E ≃ₗᵢ F` the conjugation `X ↦ e X e⁻¹`
(`LinearEquiv.conj`) commutes with the adjoint and preserves the matrix elements:
`⟪e⁻¹ x, (e⁻¹ X e) (e⁻¹ y)⟫ = ⟪x, X y⟫`.  These are the changes of units between two readings of
the same fields (for instance the functions on the bonds of a layer and the `1`-forms of a
torus), where operators are carried by `e.symm.toLinearEquiv.conj`.

## Main statements

* `LinearIsometryEquiv.adjoint_conj`: `(e X e⁻¹)ᴴ = e Xᴴ e⁻¹`;
  `LinearIsometryEquiv.isSymmetric_conj_iff`: `e X e⁻¹` is symmetric iff `X` is.
* `LinearIsometryEquiv.inner_symm_conj_symm_apply_symm`: `⟪e⁻¹ x, (e⁻¹ X e)(e⁻¹ y)⟫ = ⟪x, X y⟫`,
  and its scaled form `LinearIsometryEquiv.mul_inner_symm_conj_inv_smul`.
* `LinearIsometryEquiv.inner_symm_conj_adjoint_apply`: `⟪(e⁻¹ Kᴴ e) f, f'⟫ = ⟪e f, K (e f')⟫`.
* `LinearIsometryEquiv.adjoint_comp_symm_conj_comp`: the congruence
  `Cᴴ (e⁻¹ X e) C = (e C)ᴴ X (e C)`, and
  `LinearIsometryEquiv.symm_conj_adjoint_comp_comp_symm`: `e⁻¹ ((Γ e⁻¹)ᴴ (Γ e⁻¹)) e = Γᴴ Γ`.
-/

@[expose] public section

open scoped InnerProductSpace

namespace LinearIsometryEquiv

section RCLike

variable {𝕜 E F W : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [NormedAddCommGroup W] [InnerProductSpace 𝕜 W]
  (e : E ≃ₗᵢ[𝕜] F)

/-- **Conjugation by an isometry preserves the matrix elements**:
`⟪e⁻¹ x, (e⁻¹ X e) (e⁻¹ y)⟫ = ⟪x, X y⟫`. -/
theorem inner_symm_conj_symm_apply_symm (X : Module.End 𝕜 F) (x y : F) :
    ⟪e.symm x, e.symm.toLinearEquiv.conj X (e.symm y)⟫_𝕜 = ⟪x, X y⟫_𝕜 := by
  simp [LinearEquiv.conj_apply_apply]

/-- **Conjugation by an isometry preserves symmetry**: `e X e⁻¹` is symmetric iff `X` is; the form
of `LinearMap.isSymmetric_linearIsometryEquiv_conj_iff` with `LinearEquiv.conj`. -/
theorem isSymmetric_conj_iff (X : Module.End 𝕜 E) :
    (e.toLinearEquiv.conj X).IsSymmetric ↔ X.IsSymmetric :=
  LinearMap.isSymmetric_linearIsometryEquiv_conj_iff X e

variable [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- **Conjugation by an isometry commutes with the adjoint**: `(e X e⁻¹)ᴴ = e Xᴴ e⁻¹`. -/
theorem adjoint_conj (X : Module.End 𝕜 E) :
    (e.toLinearEquiv.conj X).adjoint = e.toLinearEquiv.conj X.adjoint := by
  rw [LinearEquiv.conj_apply, LinearEquiv.conj_apply, LinearMap.adjoint_comp,
    LinearMap.adjoint_comp, ← LinearIsometryEquiv.toLinearEquiv_symm,
    adjoint_toLinearMap_eq_symm, adjoint_toLinearMap_eq_symm, LinearMap.comp_assoc]
  rfl

omit [FiniteDimensional 𝕜 E] in
/-- **The matrix elements of a conjugated adjoint**: `⟪(e⁻¹ Kᴴ e) f, f'⟫ = ⟪e f, K (e f')⟫`. -/
theorem inner_symm_conj_adjoint_apply (K : Module.End 𝕜 F) (f f' : E) :
    ⟪e.symm.toLinearEquiv.conj K.adjoint f, f'⟫_𝕜 = ⟪e f, K (e f')⟫_𝕜 := by
  change ⟪e.symm (K.adjoint (e f)), f'⟫_𝕜 = _
  rw [← e.inner_map_map, e.apply_symm_apply, LinearMap.adjoint_inner_left]

variable [FiniteDimensional 𝕜 W]

/-- **A congruence through an isometry**: `Cᴴ (e⁻¹ X e) C = (e C)ᴴ X (e C)`. -/
theorem adjoint_comp_symm_conj_comp (X : Module.End 𝕜 F) (C : W →ₗ[𝕜] E) :
    C.adjoint ∘ₗ e.symm.toLinearEquiv.conj X ∘ₗ C =
      (e.toLinearEquiv.toLinearMap ∘ₗ C).adjoint ∘ₗ X ∘ₗ e.toLinearEquiv.toLinearMap ∘ₗ C := by
  rw [LinearMap.adjoint_comp, adjoint_toLinearMap_eq_symm]
  rfl

/-- **The Gram operator carried back through an isometry**: `e⁻¹ ((Γ e⁻¹)ᴴ (Γ e⁻¹)) e = Γᴴ Γ`. -/
theorem symm_conj_adjoint_comp_comp_symm (Γ : E →ₗ[𝕜] W) :
    e.symm.toLinearEquiv.conj
        ((Γ ∘ₗ e.symm.toLinearEquiv.toLinearMap).adjoint ∘ₗ Γ ∘ₗ e.symm.toLinearEquiv.toLinearMap) =
      Γ.adjoint ∘ₗ Γ := by
  refine LinearMap.ext fun f ↦ ?_
  rw [LinearMap.adjoint_comp, adjoint_toLinearMap_eq_symm]
  simp [LinearEquiv.conj_apply_apply]

end RCLike

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F)

/-- **The scaled matrix elements of a conjugated operator**: `c ⟪e⁻¹ u, (e⁻¹ (c⁻¹ M) e)(e⁻¹ w)⟫ =
⟪u, M w⟫` for `c ≠ 0`; a change of units which rescales the operator. -/
theorem mul_inner_symm_conj_inv_smul {c : ℝ} (hc : c ≠ 0) (M : Module.End ℝ F) (u w : F) :
    c * ⟪e.symm u, e.symm.toLinearEquiv.conj (c⁻¹ • M) (e.symm w)⟫_ℝ = ⟪u, M w⟫_ℝ := by
  rw [inner_symm_conj_symm_apply_symm, LinearMap.smul_apply, real_inner_smul_right,
    mul_inv_cancel_left₀ hc]

end LinearIsometryEquiv
