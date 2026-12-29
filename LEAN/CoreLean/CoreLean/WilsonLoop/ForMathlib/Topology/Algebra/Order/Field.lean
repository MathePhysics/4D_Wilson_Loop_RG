module

public import Mathlib.Topology.Algebra.Order.Field

/-!
# Negative integer powers at zero from the right

## Main statements

* `tendsto_zpow_nhdsGT_zero_atTop`: `x ^ n → ∞` as `x → 0⁺`, for an integer `n < 0`, in a linearly
  ordered field with the order topology; the counterpart at zero of `tendsto_zpow_atTop_zero`.

Mathlib candidate, for `Mathlib/Topology/Algebra/Order/Field.lean`.
-/

@[expose] public section

open Filter
open scoped Topology

/-- `x ^ n → ∞` as `x → 0⁺`, for a negative integer `n`. -/
theorem tendsto_zpow_nhdsGT_zero_atTop {𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] {n : ℤ} (hn : n < 0) :
    Tendsto (fun x : 𝕜 ↦ x ^ n) (𝓝[>] 0) atTop := by
  simpa [Function.comp_def] using
    (tendsto_zpow_atTop_atTop (neg_pos.2 hn)).comp (tendsto_inv_nhdsGT_zero (𝕜 := 𝕜))
