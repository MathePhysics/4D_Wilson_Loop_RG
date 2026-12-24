module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.PiTensorProduct.Isometry
public import CoreLean.WilsonLoop.ForMathlib.LinearAlgebra.PiTensorProduct.ReindexOver

@[expose] public section

/-!
# Reindexing over a base preserves the projective norm

The identification `PiTensorProduct.reindexOver : ⨂_i s (f i) ≃ ⨂_j s (g j)` along an equivalence
`e` of the index types over a base (`g ∘ e = f`) preserves the projective norms
(`PiTensorProduct.norm_reindexOver`), as `PiTensorProduct.reindex` does: it is a linear isometry
equivalence (`PiTensorProduct.reindexOverIsometry`).  The projective norm is [WL]'s norm
`eq:projective-norm` of the insertions, so reading an insertion on other places does not change
its norm.  A Mathlib candidate.

## Main definitions

* `PiTensorProduct.reindexOverIsometry`: `reindexOver` as a linear isometry equivalence.

## Main statements

* `PiTensorProduct.norm_reindexOver`: `‖reindexOver e x‖ = ‖x‖`.
* `PiTensorProduct.reindexOverIsometry_symm`, `PiTensorProduct.reindexOverIsometry_trans`: the
  inverse and the composites.

## References

* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), Section `sec:dressed-loops`(b), `eq:projective-norm`.
-/

open scoped TensorProduct

namespace PiTensorProduct

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {ι ι₂ κ : Type*} [Fintype ι] [Fintype ι₂]
  {s : κ → Type*} [∀ k, SeminormedAddCommGroup (s k)] [∀ k, NormedSpace 𝕜 (s k)] {f : ι → κ}
  {g : ι₂ → κ}

/-- **Reindexing over a base preserves the projective norm**: `‖reindexOver e x‖ = ‖x‖`. -/
@[simp]
theorem norm_reindexOver (e : ι ≃ ι₂) (he : ∀ i, g (e i) = f i) (x : ⨂[𝕜] i, s (f i)) :
    ‖reindexOver 𝕜 s e he x‖ = ‖x‖ := by
  obtain rfl : f = fun i ↦ g (e i) := (funext he).symm
  rw [reindexOver_eq_symm_reindex]
  exact norm_reindex_symm (E := fun j ↦ s (g j)) e.symm x

variable (𝕜 s) in
/-- **`reindexOver e : ⨂_i s (f i) ≃ ⨂_j s (g j)` as a linear isometry equivalence** for the
projective norms. -/
noncomputable def reindexOverIsometry (e : ι ≃ ι₂) (he : ∀ i, g (e i) = f i) :
    (⨂[𝕜] i, s (f i)) ≃ₗᵢ[𝕜] ⨂[𝕜] j, s (g j) :=
  ⟨reindexOver 𝕜 s e he, norm_reindexOver e he⟩

@[simp]
theorem coe_reindexOverIsometry (e : ι ≃ ι₂) (he : ∀ i, g (e i) = f i) :
    ⇑(reindexOverIsometry 𝕜 s e he) = reindexOver 𝕜 s e he :=
  rfl

@[simp]
theorem toLinearEquiv_reindexOverIsometry (e : ι ≃ ι₂) (he : ∀ i, g (e i) = f i) :
    (reindexOverIsometry 𝕜 s e he).toLinearEquiv = reindexOver 𝕜 s e he :=
  rfl

/-- **The inverse of `reindexOverIsometry e` is `reindexOverIsometry e.symm`.** -/
@[simp]
theorem reindexOverIsometry_symm (e : ι ≃ ι₂) (he : ∀ i, g (e i) = f i) :
    (reindexOverIsometry 𝕜 s e he).symm =
      reindexOverIsometry 𝕜 s e.symm fun j ↦
        (he (e.symm j)).symm.trans (congrArg g (e.apply_symm_apply j)) :=
  LinearIsometryEquiv.ext fun x ↦ congr($(reindexOver_symm (R := 𝕜) (s := s) e he) x)

/-- **`reindexOverIsometry` along a composite is the composite.** -/
theorem reindexOverIsometry_trans {ι₃ : Type*} [Fintype ι₃] {h : ι₃ → κ} (e : ι ≃ ι₂)
    (e' : ι₂ ≃ ι₃) (he : ∀ i, g (e i) = f i) (he' : ∀ j, h (e' j) = g j) :
    (reindexOverIsometry 𝕜 s e he).trans (reindexOverIsometry 𝕜 s e' he') =
      reindexOverIsometry 𝕜 s (e.trans e') fun i ↦ (he' (e i)).trans (he i) :=
  LinearIsometryEquiv.ext fun x ↦ congr($(reindexOver_trans (R := 𝕜) (s := s) e e' he he') x)

end PiTensorProduct
