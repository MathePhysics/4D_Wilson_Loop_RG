module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.PiTensorProduct.ProjectiveSeminorm
public import Mathlib.LinearAlgebra.PiTensorProduct.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Finite

/-!
# The projective norm on a tensor product of finite-dimensional spaces

The projective seminorm on the tensor product `⨂[𝕜] i, E i` of a finite family of normed spaces
(Mathlib's `PiTensorProduct.projectiveSeminorm`, the instance
`SeminormedAddCommGroup (⨂[𝕜] i, E i)`) is a norm when the spaces are finite-dimensional over a
complete field: the coordinates of a tensor in a product basis are the values of continuous
multilinear maps, products of coordinate functionals, at the tensor, and are bounded by its
seminorm (`PiTensorProduct.norm_eval_le_projectiveSeminorm`).  The tensor product is then a
finite-dimensional normed space, hence complete, and every multilinear map on the family is
continuous, through the tensor product.

Mathlib lists the separation of the projective seminorm as a TODO, under `SeparatingDual`
(`Mathlib/Analysis/Normed/Module/PiTensorProduct/ProjectiveSeminorm.lean`); this is the
finite-dimensional case.  A Mathlib candidate.

## Main statements

* `PiTensorProduct.eq_zero_of_norm_eq_zero`: the projective seminorm separates points.
* `PiTensorProduct.normedAddCommGroup`: the instance `NormedAddCommGroup (⨂[𝕜] i, E i)`.
* `PiTensorProduct.completeSpace`: the tensor product is complete.
* `MultilinearMap.continuous_of_finiteDimensional`: a multilinear map on a finite family of
  finite-dimensional normed spaces is continuous; `MultilinearMap.toContinuousMultilinearMap`,
  the equivalence of multilinear and continuous multilinear maps there.

## References

* The Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), `def:fluctuation-data`: the
  marked factors take values in the tensor product of finite-dimensional spaces with the
  projective norm.
-/

@[expose] public section

open Module

open scoped TensorProduct

variable {ι 𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)] [∀ i, FiniteDimensional 𝕜 (E i)]

namespace PiTensorProduct

variable [Fintype ι]

/-- **The projective seminorm separates points** on a tensor product of finite-dimensional normed
spaces over a complete field: a coordinate `p` of a tensor in the product of bases `b i` is the
value at the tensor of the continuous multilinear map `m ↦ Π_i (b i).coord (p i) (m i)`, bounded
by the seminorm of the tensor. -/
theorem eq_zero_of_norm_eq_zero {x : ⨂[𝕜] i, E i} (hx : ‖x‖ = 0) : x = 0 := by
  let b i := finBasis 𝕜 (E i)
  refine (Basis.piTensorProduct b).repr.map_eq_zero_iff.1 (Finsupp.ext fun p ↦ ?_)
  let f : ContinuousMultilinearMap 𝕜 E 𝕜 :=
    (ContinuousMultilinearMap.mkPiAlgebra 𝕜 ι 𝕜).compContinuousLinearMap fun i ↦
      LinearMap.toContinuousLinearMap ((b i).coord (p i))
  have hf : lift f.toMultilinearMap = Finsupp.lapply p ∘ₗ (Basis.piTensorProduct b).repr := by
    ext m
    simp [f, Basis.piTensorProduct_repr_tprod_apply]
  have h := LinearMap.congr_fun hf x
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, Finsupp.lapply_apply] at h
  rw [Finsupp.zero_apply, ← h, ← norm_eq_zero]
  exact le_antisymm ((norm_eval_le_projectiveSeminorm f x).trans_eq (by rw [hx, mul_zero]))
    (norm_nonneg _)

/-- **The tensor product of finite-dimensional normed spaces is a normed space** with the
projective norm. -/
noncomputable instance normedAddCommGroup : NormedAddCommGroup (⨂[𝕜] i, E i) :=
  .ofSeparation fun _ ↦ eq_zero_of_norm_eq_zero

/-- The tensor product of finite-dimensional normed spaces over a complete field is complete. -/
instance completeSpace : CompleteSpace (⨂[𝕜] i, E i) :=
  FiniteDimensional.completeSpace 𝕜 _

end PiTensorProduct

namespace MultilinearMap

variable [Finite ι] {G : Type*} [AddCommGroup G] [Module 𝕜 G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [ContinuousSMul 𝕜 G]

open PiTensorProduct in
/-- **A multilinear map on a finite family of finite-dimensional normed spaces is continuous**:
it is a linear map on the finite-dimensional tensor product after the continuous `tprodL`. -/
theorem continuous_of_finiteDimensional (f : (Π i, E i) →ₘₗ[𝕜] G) : Continuous f := by
  have := Fintype.ofFinite ι
  have : ⇑f = lift f ∘ tprodL 𝕜 := funext fun m ↦ by simp
  rw [this]
  exact (lift f).continuous_of_finiteDimensional.comp (tprodL 𝕜).cont

variable (𝕜 E G) in
/-- **The multilinear maps on a finite family of finite-dimensional normed spaces are
continuous**, as a linear equivalence: the multilinear analogue of
`LinearMap.toContinuousLinearMap`. -/
noncomputable def toContinuousMultilinearMap :
    ((Π i, E i) →ₘₗ[𝕜] G) ≃ₗ[𝕜] ContinuousMultilinearMap 𝕜 E G where
  toFun f := ⟨f, f.continuous_of_finiteDimensional⟩
  invFun f := f.toMultilinearMap
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem coe_toContinuousMultilinearMap (f : (Π i, E i) →ₘₗ[𝕜] G) :
    ⇑(toContinuousMultilinearMap 𝕜 E G f) = f :=
  rfl

@[simp]
theorem toContinuousMultilinearMap_symm_apply (f : ContinuousMultilinearMap 𝕜 E G) :
    (toContinuousMultilinearMap 𝕜 E G).symm f = f.toMultilinearMap :=
  rfl

end MultilinearMap
