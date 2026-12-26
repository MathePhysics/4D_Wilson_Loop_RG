module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.ConstrainedMinimum
public import CoreLean.WilsonLoop.ForMathlib.Analysis.InnerProductSpace.DrazinInverseAdjoint

/-!
# The covariance of an average and its inverse, with Drazin inverses

`LinearMap.averageCovariance T Q = Q T⁻¹ Q^*` and `LinearMap.blockFormInverse T Q = (Q T⁻¹ Q^*)⁻¹`
(`ConstrainedMinimum.lean`) take their inverses with `Ring.inverse`, which is `0` as soon as the
operator is singular anywhere.  An operator which commutes with the translations of a torus is
block-diagonal on the Bloch blocks, and the Supplement takes its inverses block by block
(`S-sec:symbols`, "Symbols": "inverses, projections, and Schur complements are taken
fibrewise"): an operator singular on one block still has its inverse on the others.

This file defines the same operators with the Drazin inverse (`Module.End.drazinInverse`) in place
of `Ring.inverse`:

* `LinearMap.drazinAverageCovariance T Q = Q Tᴰ Q^*`;
* `LinearMap.drazinBlockFormInverse T Q = (Q Tᴰ Q^*)ᴰ`.

They are the operators with `Ring.inverse` wherever those inverses exist
(`drazinAverageCovariance_of_isUnit`, `drazinBlockFormInverse_of_isUnit`), they scale as those do,
for every scalar (`drazinAverageCovariance_smul`, `drazinBlockFormInverse_smul`), they are symmetric
or positive with `T` (`IsSymmetric.drazinBlockFormInverse`, `IsPositive.drazinBlockFormInverse`,
from `IsPositive.drazinInverse`), and their Bloch
blocks are the operators of the blocks with no invertibility at all
(`Representation.IsKerIntertwining.blochBlockMap_drazinBlockFormInverse`,
`RepresentationTheory/AverageCovarianceDrazin.lean`).

## Main definitions

* `LinearMap.drazinAverageCovariance`, `LinearMap.drazinBlockFormInverse`.

## Main statements

* `LinearMap.drazinAverageCovariance_of_isUnit`, `LinearMap.drazinBlockFormInverse_of_isUnit`.
* `LinearMap.drazinAverageCovariance_smul`, `LinearMap.drazinBlockFormInverse_smul`.
* `LinearMap.IsSymmetric.drazinAverageCovariance`, `LinearMap.IsSymmetric.drazinBlockFormInverse`,
  `LinearMap.IsPositive.drazinAverageCovariance`, `LinearMap.IsPositive.drazinBlockFormInverse`.

## References

* Core (`BALABAN_CORE.tex`) `eq:unit-form`; Supplement (`BALABAN_SUPPLEMENT.tex`)
  `S-sec:symbols` ("Symbols", "Cosets").
-/

@[expose] public section

noncomputable section

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]

/-- **The covariance of an average with the Drazin inverse** `Q Tᴰ Q^*`: the covariance of the
average `Q T⁻¹ Q^*` (`LinearMap.averageCovariance`) with the inverse of `T` taken on its Fitting
range, block by block (`drazinAverageCovariance_of_isUnit`). -/
def drazinAverageCovariance (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) : F →ₗ[𝕜] F :=
  Q ∘ₗ Module.End.drazinInverse T ∘ₗ Q.adjoint

/-- **The inverse of the covariance of an average with Drazin inverses** `(Q Tᴰ Q^*)ᴰ`: the
coefficient `(Q T⁻¹ Q^*)⁻¹` of the constrained minimum (`LinearMap.blockFormInverse`) with the
inverses taken block by block (`drazinBlockFormInverse_of_isUnit`). -/
def drazinBlockFormInverse (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) : F →ₗ[𝕜] F :=
  Module.End.drazinInverse (T.drazinAverageCovariance Q)

variable {T : E →ₗ[𝕜] E}

/-- For an invertible `T`, `Q Tᴰ Q^* = Q T⁻¹ Q^*`. -/
theorem drazinAverageCovariance_of_isUnit (hT : IsUnit T) (Q : E →ₗ[𝕜] F) :
    T.drazinAverageCovariance Q = T.averageCovariance Q := by
  rw [drazinAverageCovariance, Module.End.drazinInverse_of_isUnit _ hT, averageCovariance]

/-- For `T` and `Q T⁻¹ Q^*` invertible, `(Q Tᴰ Q^*)ᴰ = (Q T⁻¹ Q^*)⁻¹`. -/
theorem drazinBlockFormInverse_of_isUnit (hT : IsUnit T) {Q : E →ₗ[𝕜] F}
    (hS : IsUnit (T.averageCovariance Q)) :
    T.drazinBlockFormInverse Q = T.blockFormInverse Q := by
  rw [drazinBlockFormInverse, drazinAverageCovariance_of_isUnit hT,
    Module.End.drazinInverse_of_isUnit _ hS, blockFormInverse]

/-- The covariance of the average for `c T` is `c⁻¹` times that for `T`, for every `c`. -/
theorem drazinAverageCovariance_smul (c : 𝕜) (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) :
    (c • T).drazinAverageCovariance Q = c⁻¹ • T.drazinAverageCovariance Q := by
  rw [drazinAverageCovariance, Module.End.drazinInverse_smul, smul_comp, comp_smul,
    drazinAverageCovariance]

/-- `(Q Tᴰ Q^*)ᴰ` for `c T` is `c` times that for `T`, for every `c`. -/
theorem drazinBlockFormInverse_smul (c : 𝕜) (T : E →ₗ[𝕜] E) (Q : E →ₗ[𝕜] F) :
    (c • T).drazinBlockFormInverse Q = c • T.drazinBlockFormInverse Q := by
  rw [drazinBlockFormInverse, drazinAverageCovariance_smul, Module.End.drazinInverse_smul, inv_inv,
    drazinBlockFormInverse]

/-! ### Symmetry and positivity

These are API, the Drazin versions of `LinearMap.IsSymmetric.blockFormInverse` and
`LinearMap.IsPositive.blockFormInverse` (`ConstrainedMinimum.lean`), for the coefficients of the
quadratic forms of constrained minima on the Bloch blocks; no open statement uses them yet. -/

/-- `Q Tᴰ Q^*` is symmetric if `T` is (`IsSymmetric.drazinInverse`). -/
theorem IsSymmetric.drazinAverageCovariance (hT : T.IsSymmetric) (Q : E →ₗ[𝕜] F) :
    (T.drazinAverageCovariance Q).IsSymmetric :=
  hT.drazinInverse.conj_adjoint Q

/-- `(Q Tᴰ Q^*)ᴰ` is symmetric if `T` is. -/
theorem IsSymmetric.drazinBlockFormInverse (hT : T.IsSymmetric) (Q : E →ₗ[𝕜] F) :
    (T.drazinBlockFormInverse Q).IsSymmetric :=
  (hT.drazinAverageCovariance Q).drazinInverse

/-- `Q Tᴰ Q^*` is positive if `T` is (`IsPositive.drazinInverse`). -/
theorem IsPositive.drazinAverageCovariance (hT : T.IsPositive) (Q : E →ₗ[𝕜] F) :
    (T.drazinAverageCovariance Q).IsPositive :=
  hT.drazinInverse.conj_adjoint Q

/-- **`(Q Tᴰ Q^*)ᴰ` is positive if `T` is**: the coefficient of the quadratic form of the
constrained minimum taken with Drazin inverses is positive. -/
theorem IsPositive.drazinBlockFormInverse (hT : T.IsPositive) (Q : E →ₗ[𝕜] F) :
    (T.drazinBlockFormInverse Q).IsPositive :=
  (hT.drazinAverageCovariance Q).drazinInverse

end LinearMap
