module

public import CoreLean.PropagatorsCorKernelProduct
public import CoreLean.WilsonLoop.Core.ReblockInvariance

/-!
# The inverse of the block operator does not involve the block size

The Core remarks in the proof of `thm:unit-lattice` ("The background") that the operators of
`def:operators` "do not involve the block size, which enters only the hypotheses of the two
theorems". `Core/ReblockInvariance.lean` proves this for the operators of `thm:landau-operators`.
This file adds the inverse `(Q'G'²Q'^*)⁻¹` of `def:operators`(iii), in the three forms in which
upstream uses it, so that the bound of its kernel in `thm:propagators`(vii), which upstream proves
for sequences with a wide separation `R`, holds for every sequence with a large product `R M`.

## Main statements

* `SFBounds.blockInvD_retainedBaseReblock`: `(Q'G'²Q'^*)⁻¹` on the points of the layers.
* `WalkLocal.blockSiteInverse_retainedBaseReblock`: the same operator on the sites.
* `WalkLocal.projectionMiddleKernel_retainedBaseReblock`: its kernel.

## References

* Balaban Core (`Continuum Limit Drafts/BALABAN_CORE.tex`): `def:operators`(iii),
  `thm:propagators`(vii), the proof of `thm:unit-lattice` ("The background").
-/

@[expose] public section

noncomputable section

namespace CoreLean

open Lattices SeqDom WalkLocal

variable {N : ℕ} (S : SeqDom) {m : ℕ} (hm : m ≤ S.mM) (hC : RetainedBaseCells S m)

local notation "T" => retainedBaseReblock S m hm hC

namespace SFBounds

/-- The extension by `0` of the data on the points of the layers to the sites is that of the
sequence. -/
theorem extBL_retainedBaseReblock : extBL (N := N) T = extBL S :=
  rfl

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- **The inverse `(Q'G'²Q'^*)⁻¹` on the data of a Dirichlet domain** (Core `def:operators`(iii))
of the reblocked sequence is that of the sequence. -/
theorem blockInvD_retainedBaseReblock : blockInvD T hG = blockInvD S hG := by
  funext inN log U aa ΩD
  unfold blockInvD
  rw [piB_retainedBaseReblock]
  rfl

end SFBounds

namespace WalkLocal

open SFBounds

variable [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)

/-- The inverse `(Q'G'²Q'^*)⁻¹` on the sites of the reblocked sequence is that of the sequence. -/
theorem blockSiteInverse_retainedBaseReblock : blockSiteInverse hG T = blockSiteInverse hG S := by
  funext D U
  unfold blockSiteInverse
  rw [blockInvD_retainedBaseReblock]
  rfl

/-- **The kernel of `(Q'G'²Q'^*)⁻¹`** (Core `thm:propagators`(vii)) of the reblocked sequence is
that of the sequence. -/
theorem projectionMiddleKernel_retainedBaseReblock :
    projectionMiddleKernel (S := T) hG = projectionMiddleKernel (S := S) hG := by
  funext U D p q
  unfold projectionMiddleKernel
  rw [blockSiteInverse_retainedBaseReblock, aB_retainedBaseReblock]
  rfl

end WalkLocal

end CoreLean
