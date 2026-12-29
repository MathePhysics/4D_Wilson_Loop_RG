module

public import CoreLean.WilsonLoop.Core.SmallOldComponents

/-!
# The data of the operation on small regions of large fields

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `sec:r-operation`) is
formed with data fixed at the beginning of `sec:treated-regions`: the depth `N` and the width `c`
(`OperationParams`, the geometric data), and the analytic data, the thresholds `δ'_j > 0` of its
fluctuation fields, `β ∈ (0, 1/4]`, `M₀ > 0`, and the constant `a_⋆ > 0` of the regularity of the
data in the treated components (the remark after `eq:a-star`).

## Main definitions

* `CoreLean.WilsonLoop.ROperationParams`: the data of the operation, extending `OperationParams`;
  `ROperationParams.cascadeSoftness`: the softness `κ_c = κ_s/(N + 1)` of the cascade
  (`def:cascade`).

## Implementation notes

The structure sits apart from the stages of the operation (`Core/StageData.lean`), so that the
histories (`Core/History.lean`), whose clause `def:history`(iii)(c) reads the box `Λ_Y` and the
number `M₀` of the operation, and the constants of the densities (`DensityConstants`) can carry it.

## References

* Core, `sec:treated-regions`, `eq:a-star`, `def:cascade`.
-/

@[expose] public section

namespace CoreLean

namespace WilsonLoop

/-- **The data of the operation on small regions of large fields** (Core, the beginning of
`sec:treated-regions`, the remark after `eq:a-star`): besides the depth `N` and the width `c`
(`OperationParams`), the thresholds `δ'_j > 0` of the fluctuation fields of the operation,
`β ∈ (0, 1/4]`, `M₀ > 0`, and the constant `a_⋆ > 0` of the regularity of the data in the treated
components.  The Core asks also `a_⋆ ≤ a_∘` (`eq:a-star`); `a_∘` is a number of `lem:two-minimisers`
and the condition is stated where it is used. -/
structure ROperationParams extends OperationParams where
  /-- The thresholds `δ'_j` of the fluctuation fields of the operation. -/
  δ' : ℕ → ℝ
  δ'_pos : ∀ j, 0 < δ' j
  /-- The number `β` of the thresholds of the cascade (`def:cascade`). -/
  β : ℝ
  β_pos : 0 < β
  β_le : β ≤ 1 / 4
  /-- The number `M₀`. -/
  M₀ : ℝ
  M₀_pos : 0 < M₀
  /-- The constant `a_⋆` of the regularity of the data in the treated components. -/
  aStar : ℝ
  aStar_pos : 0 < aStar

namespace ROperationParams

variable (P : ROperationParams)

/-- **The softness `κ_c = κ_s/(N + 1)` of the cascade** (Core, `def:cascade`). -/
noncomputable def cascadeSoftness (κs : ℝ) : ℝ := κs / (P.depth + 1)

theorem cascadeSoftness_pos {κs : ℝ} (hκ : 0 < κs) : 0 < P.cascadeSoftness κs :=
  div_pos hκ (by positivity)

end ROperationParams

end WilsonLoop

end CoreLean
