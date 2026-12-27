module

public import Mathlib.Algebra.GroupWithZero.Defs
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Order.OrderClosed

/-!
# Multiplication near zero

* `eventually_const_mul_le_nhds_zero` bounds a constant multiple of a variable near zero by
  any positive constant, without a sign condition on the multiplier, and
  `eventually_const_mul_le_nhdsGT_zero` is the same for positive values of the variable.
-/

@[expose] public section

open Filter
open scoped Topology

/-- For fixed `a` and positive `b`, one has `a * x ≤ b` throughout a neighbourhood of zero. -/
theorem eventually_const_mul_le_nhds_zero {α : Type*} [MulZeroClass α] [LinearOrder α]
    [TopologicalSpace α] [ClosedIciTopology α] [SeparatelyContinuousMul α]
    (a : α) {b : α} (hb : 0 < b) : ∀ᶠ x in 𝓝 0, a * x ≤ b :=
  ((continuous_const_mul a).tendsto' 0 0 (mul_zero a)).eventually_le_const hb

/-- For fixed `a` and positive `b`, one has `a * x ≤ b` for all small `x > 0`. -/
theorem eventually_const_mul_le_nhdsGT_zero {α : Type*} [MulZeroClass α] [LinearOrder α]
    [TopologicalSpace α] [ClosedIciTopology α] [SeparatelyContinuousMul α]
    (a : α) {b : α} (hb : 0 < b) : ∀ᶠ x in 𝓝[>] 0, a * x ≤ b :=
  nhdsWithin_le_nhds (eventually_const_mul_le_nhds_zero a hb)
