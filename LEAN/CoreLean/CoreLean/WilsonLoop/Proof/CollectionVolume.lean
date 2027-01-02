module

public import CoreLean.WilsonLoop.Proof.StoppedScale
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Group.FinsetFiber

/-!
# Missing domains at the stopping order — collection scales and history volume

In the comparison of the flat operation values in Supplement `prop:two-run-stopping`,
assume that the cost of the missing domains at each order `j` is bounded by `B` times
the number of large-field points at `j` if `m_j > n`, and at `m_j` otherwise. Here `n`
is the stopping order and `m_j = j + D_j` is the collection scale of Core `def:collection`.

## Main statements

* `CollectionRadii.card_stoppedScale_fiber_le` counts the orders charged to one scale.
* `RegionHistory.norm_sum_le_historyVolume_of_card_fiber_le` sums costs for an arbitrary
  assignment of terms to scales in the history of a set.
* `Label.norm_sum_le_historyVolume_of_collection` bounds the sum for the two cases above
  in terms of the label volume of [WL] `eq:history-quantities`.

## Implementation notes

The fibre bound is a parameter. Core `lem:collection-count` gives `d = 2` under its
admissibility, logarithm and radius hypotheses. One more order can contribute at its
own scale. Thus the multiplier for the two cases together is `d + 1`.

## References

* Supplement `prop:two-run-stopping`, `eq:stopped-density`, the comparison of constants.
* [WL] `eq:history-quantities`, `eq:constant-difference`.
* Core `def:collection`, `lem:collection-count`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

variable {C : CubeSystem} {n : ℕ}

/-- In Supplement `prop:two-run-stopping`, an order charged to `m` either has collection
scale `m` (Core `def:collection`) or is `m` itself. The second possibility adds at most
one to the count in Core `lem:collection-count`. -/
theorem CollectionRadii.card_stoppedScale_fiber_le (R : CollectionRadii) (hn : n ≤ C.k)
    (m : ℕ) :
    #{i : Fin n | R.stoppedScale C n (i + 1) = m} ≤
      #{j ∈ range (C.k + 1) | R.collectScale C j = m} + 1 := by
  refine le_trans ?_ (card_insert_le m _)
  refine card_le_card_of_injOn (fun i ↦ i.val + 1) ?_
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ_injective h))
  intro i hi
  have he := (mem_filter.mp hi).2
  apply mem_insert.mpr
  rcases lt_or_ge n (R.collectScale C (i + 1)) with hm | hm
  · rw [CollectionRadii.stoppedScale_of_lt hm] at he
    exact Or.inl he
  · rw [CollectionRadii.stoppedScale_of_le hm] at he
    exact Or.inr (mem_filter.mpr ⟨mem_range_succ_iff.mpr (i.isLt.trans_le hn), he⟩)

@[deprecated (since := "2027-01-01")]
alias CollectionRadii.card_stopped_collectScale_le := CollectionRadii.card_stoppedScale_fiber_le

/-- A sum of costs assigned to scales in the history of `X`, with at most `d` terms per
scale, in the units of [WL] `eq:history-quantities`. Each term is bounded by `B` times
the number of large-field points in `X` at its assigned scale. -/
theorem RegionHistory.norm_sum_le_historyVolume_of_card_fiber_le (H : RegionHistory C n)
    (X : Finset (Site C.size)) {ι : Type*} (s : Finset ι) (φ : ι → ℕ)
    (hφ : ∀ i ∈ s, φ i ≤ n) (d : ℕ) (hd : ∀ m ≤ n, #{i ∈ s | φ i = m} ≤ d)
    {E : Type*} [SeminormedAddCommGroup E] (f : ι → E) {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i ∈ s, ‖f i‖ ≤ B * C.pointCount (φ i) (H.Z (φ i) ∩ X)) :
    (C.L : ℝ) ^ 4 * ‖∑ i ∈ s, f i‖ ≤ d * B * H.historyVolume X := by
  have hsum : ∑ i ∈ s, ‖f i‖ ≤
      d • ∑ m ∈ range (n + 1), B * C.pointCount m (H.Z m ∩ X) :=
    sum_le_nsmul_sum_of_card_fiber_le (φ := φ)
      (fun _ _ ↦ mul_nonneg hB (Nat.cast_nonneg _))
      (fun i hi ↦ mem_range_succ_iff.mpr (hφ i hi))
      (fun m hm ↦ hd m (mem_range_succ_iff.mp hm)) hf
  calc
    _ ≤ (C.L : ℝ) ^ 4 * (d • ∑ m ∈ range (n + 1), B * C.pointCount m (H.Z m ∩ X)) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le s f).trans hsum) (by positivity)
    _ = _ := by
      rw [nsmul_eq_mul, ← mul_sum, historyVolume, ← mul_sum, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_sum]
      ac_rfl

/-- Sum the missing-domain costs in the comparison of constants in Supplement
`eq:stopped-density` using [WL] `eq:history-quantities`. The bound per order is assumed
here (expected from the flat-value comparison in Supplement `prop:two-run-stopping`,
as in [WL] `eq:constant-difference`). The bound `d` on the collection fibres is assumed
here (expected from Core `lem:collection-count` for the radii of the construction). -/
theorem Label.norm_sum_le_historyVolume_of_collection (ℓ : Label C n) (R : CollectionRadii)
    (d : ℕ) (hd : ∀ m ≤ n, #{j ∈ range (C.k + 1) | R.collectScale C j = m} ≤ d)
    {E : Type*} [SeminormedAddCommGroup E] (f : Fin n → E)
    {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i : Fin n, ‖f i‖ ≤ B *
      C.pointCount (R.stoppedScale C n (i + 1)) (ℓ.Z (R.stoppedScale C n (i + 1)))) :
    (C.L : ℝ) ^ 4 * ‖∑ i, f i‖ ≤ ((d : ℝ) + 1) * B * ℓ.historyVolume univ := by
  rw [← Nat.cast_succ]
  refine ℓ.toRegionHistory.norm_sum_le_historyVolume_of_card_fiber_le univ univ
    (fun i : Fin n ↦ R.stoppedScale C n (i + 1)) (fun i _ ↦ R.stoppedScale_le C i.isLt)
    (d + 1) (fun m hm ↦ (R.card_stoppedScale_fiber_le ℓ.ord_le m).trans
      (Nat.succ_le_succ (hd m hm))) f hB ?_
  intro i _
  rw [toRegionHistory_Z, inter_univ]
  exact hf i

end CoreLean.WilsonLoop
