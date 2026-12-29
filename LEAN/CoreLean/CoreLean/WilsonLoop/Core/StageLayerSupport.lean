module

public import CoreLean.WilsonLoop.Core.ComponentSupport
public import CoreLean.WilsonLoop.Core.StageLayer

/-!
# The layers of the stages lie in the support `X ∩ W⁺`

The minimal configurations of the stages are formed on `X ∩ W⁺` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, the convention after `def:successive-sequences`).  The
points at which a stage is tested have a number of a scale `j ≥ h ≥ 1` of its sequence, so that they
lie in the first domain, hence in `W⁺`.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.cascadeLayer_subset_componentSupport`,
  `CoreLean.WilsonLoop.Label.IsSmallOld.stageDomain_subset_componentSupport`: the layers of the
  cascade and the sets `D_j` lie in the support.

## References

* Core, `def:successive-sequences` and the convention after it, `lem:preparatory-geometry`(iv).
-/

@[expose] public section

open Finset

namespace CoreLean.WilsonLoop.Label.IsSmallOld

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P.toOperationParams X)
include hX

/-- **The points of `X \ Ω_{i+1}` with a number of the scale `i ≥ h` lie in `X ∩ W⁺`** (Core,
`lem:preparatory-geometry`(iv)): they lie in the domain of the index `i ≥ 1` of a stage. -/
theorem cascadeLayer_subset_componentSupport (hL : 28 ≤ C.L) {i : ℕ} (hi : P.oldOrder n ≤ i) :
    ℓ.cascadeLayer P X i ⊆ ℓ.componentSupport X := fun x hx ↦ by
  refine mem_componentSupport.2 ⟨(mem_sdiff.1 (mem_sdiff.1 hx).1).1,
    (hX.hasCollar_stageSeq_supportPlus hL (i - P.oldOrder n)).Ω_one_subset
      ((hX.stageSeq hL (i - P.oldOrder n)).Ω_anti (hX.isActive.one_le_oldOrder.trans hi) ?_)⟩
  rw [stageSeq_Ω, stageΩ_of_le (by omega)]
  exact hX.cascadeLayer_subset_reducedΩ hi hx

/-- **The sets `D_j`, `h ≤ j < n`, lie in the support `X ∩ W⁺`.** -/
theorem stageDomain_subset_componentSupport (hL : 28 ≤ C.L) {j : ℕ} (hj : P.oldOrder n ≤ j)
    (hjn : j < n) : ℓ.stageDomain P.toOperationParams X j ⊆ ℓ.componentSupport X :=
  (hX.stageDomain_subset_cascadeLayer hL hj hjn).trans
    (hX.cascadeLayer_subset_componentSupport hL hj)

end CoreLean.WilsonLoop.Label.IsSmallOld

end
