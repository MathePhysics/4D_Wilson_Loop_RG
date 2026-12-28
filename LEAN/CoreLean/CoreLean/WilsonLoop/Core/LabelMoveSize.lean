module

public import CoreLean.WilsonLoop.Core.SmallOldComponents

/-!
# The size of the data of the label at a complex pair — `lem:label-data-complex`

The number `b₀` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`), by which the data of the
label at a complex pair differ from those at the centre.

## Main definitions

* `CoreLean.WilsonLoop.labelMoveSize`: the number `b₀ = K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄`.

## Main statements

* `CoreLean.WilsonLoop.le_labelMoveSize`: `(1 + C₂₄M⁷)r_⋄ ≤ b₀`.
* `CoreLean.WilsonLoop.labelMoveSize_mono`, `CoreLean.WilsonLoop.labelMoveSize_nonneg`.

## References

* Core, `lem:label-data-complex`, `cor:label-data-orders`, `lem:wilson-configurations`,
  `prop:wilson-local-complex`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

/-- **The size `b₀`** of the data of the label (Core, `lem:label-data-complex`):
`b₀ = K_⋄^{N+1}(1 + C₂₄M⁷)r_⋄`, where the component has `N + 1` stages. -/
def labelMoveSize (C : CubeSystem) (P : OperationParams) (Kc C₂₄ rc : ℝ) : ℝ :=
  Kc ^ (P.depth + 1) * ((1 + C₂₄ * (C.M : ℝ) ^ 7) * rc)

/-- `(1 + C₂₄M⁷)r_⋄ ≤ b₀`, as `K_⋄ ≥ 1`. -/
theorem le_labelMoveSize {C : CubeSystem} {P : OperationParams} {Kc C₂₄ rc : ℝ} (hKc : 1 ≤ Kc)
    (hC₂₄ : 0 ≤ C₂₄) (hrc : 0 ≤ rc) :
    (1 + C₂₄ * (C.M : ℝ) ^ 7) * rc ≤ labelMoveSize C P Kc C₂₄ rc :=
  le_mul_of_one_le_left (by positivity) (one_le_pow₀ hKc)

/-- `labelMoveSize` increases with `K_⋄` and with the radius. -/
theorem labelMoveSize_mono {C : CubeSystem} {P : OperationParams} {Kc Kc' C₂₄ rd rd' : ℝ}
    (hKc : 0 ≤ Kc) (hK : Kc ≤ Kc') (hC₂₄ : 0 ≤ C₂₄) (hrd : 0 ≤ rd) (h : rd ≤ rd') :
    labelMoveSize C P Kc C₂₄ rd ≤
      labelMoveSize C P Kc' C₂₄ rd' := by
  have := hKc.trans hK
  unfold labelMoveSize
  gcongr

/-- `b₀ ≥ 0`. -/
theorem labelMoveSize_nonneg {C : CubeSystem} {P : OperationParams} {Kc C₂₄ rd : ℝ}
    (hKc : 0 ≤ Kc) (hC₂₄ : 0 ≤ C₂₄) (hrd : 0 ≤ rd) :
    0 ≤ labelMoveSize C P Kc C₂₄ rd := by
  unfold labelMoveSize
  positivity

end CoreLean.WilsonLoop
