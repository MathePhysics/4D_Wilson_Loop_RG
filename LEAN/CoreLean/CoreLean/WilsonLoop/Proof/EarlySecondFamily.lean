module

public import CoreLean.WilsonLoop.Proof.HistoryRegularCost
public import CoreLean.WilsonLoop.Proof.StoppedCouplingSum

/-!
# Early orders in the stopped density — second family and operation terms

## Main statement

`TermAction.norm_sum_second_add_r_through_le` bounds the sum through order `l` of the
centred second family with its action counterterm and the centred, uncollected
operation terms. The cost is a constant times `H^(2 - b)` per determining point when
`l + H ≤ K`. The estimate is for one run and uses no comparison of the fields.

## Scale estimates

The summands are `TermAction.secondRegularPartAt` and `TermAction.rPartAt` of
[WL] `eq:regular-part` and `eq:r-bound`. Their individual bounds are assumed here,
as expected from the last two clauses of Core `eq:theorem-two` on the full inner set
`Ω = Λ_j^{∼-1}` with the cutoff of the term. The second family counts cells meeting
`Ω^∼`, while the operation terms count points in `Ω`. The theorem allows separate
sets for these counts whenever the corresponding bounds hold. For the second family,
Core needs a cutoff which vanishes outside `Ω^∼`. This holds on the full early domains,
where the cutoff is one, but not for the cutoff of a general label.

With `b = (κ₀ - 4) / 2`, the factor `ĝ_j^(-2)` in Core multiplies
`E^c_j = E^c_0 ĝ_j^(κ₀ - 4)` and `ϱ_j = ĝ_j^κ₀`, respectively. This gives the powers
`2b - 2` and `2b + 2` after absorbing `E^c_0` into the common constant `E`.
For the comparison, choose `E` uniformly before the cutoff `K`.

## Implementation notes

An index `j : Fin n` represents order `j + 1`. Only the indices with `j.val < l`
enter the triangle inequality. At each such order, extend both local counts to
the full sum of layer cardinalities, keeping layer zero in the bound. Factor this
sum out before applying `IsCouplingSlope.sum_stopped_powers_le`.

In run B use its own reference couplings with terminal order `K + 1` and cut
`l + 1`, so the same gap `H` works. Taking real parts gives a constant weight
per point for the layer comparison in Supplement `eq:stopped-density`.

## References

Supplement `prop:two-run-stopping`, `eq:stopped-density`, [WL] `eq:regular-part`,
`eq:r-bound` and Core `thm:inductive`(iii), `eq:theorem-two`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

variable {N n l : ℕ} {C : CubeSystem} {P : Type*} {G : GaugeGroup N}
  (T : TermAction N C P) (D : DensityCouplings N C) (d : Label C n)
  (a : ℂ) (hG : G.LieInput) (U : Config N C.size)

/-- A local count bounded by the size of each layer at positive orders sums to at
most the full count in Supplement `prop:two-run-stopping`. The subset of layers can
depend on the order at which the count is taken. -/
private theorem Label.sum_local_le_sum_card_layer (t : Finset (Fin n)) {f : Fin n → ℕ}
    (hf : ∀ m, f m ≤ #(d.toDomainSeq.layer (m + 1) (d.succ_le_k m))) :
    ∑ m ∈ t, (f m : ℝ) ≤
      ∑ m : Fin (n + 1),
        (#(d.toDomainSeq.layer m ((Nat.le_of_lt_succ m.isLt).trans d.ord_le)) : ℝ) := by
  exact sum_le_sum_of_injOn Fin.succ (Fin.succ_injective n).injOn (subset_univ _)
    (fun m _ ↦ Nat.cast_le.mpr (hf m)) (fun _ _ _ ↦ Nat.cast_nonneg _)

/-- The two powers in Supplement `prop:two-run-stopping` summed over the early
orders present in a term of order `n`. The scalar estimate also includes order
zero and any missing orders between `n` and `l`. -/
private theorem IsCouplingSlope.sum_early_powers_le
    {K H : ℕ} {s gbar b : ℝ} {g : ℕ → ℝ}
    (hs : IsCouplingSlope g K s gbar) (hH : 1 ≤ H) (hl : l + H ≤ K)
    (hb : 2 < b) (n : ℕ) :
    ∑ j : Fin n with j.val < l, (g (j + 1) ^ (2 * b - 2) + g (j + 1) ^ (2 * b + 2)) ≤
      2 * (s⁻¹ ^ (b - 1) * (1 + (b - 2)⁻¹)) * (H : ℝ) ^ (2 - b) := by
  refine le_trans ?_ (hs.sum_stopped_powers_le hH hl hb)
  refine sum_le_sum_of_injOn (fun j : Fin n ↦ j.val + 1)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.add_right_cancel h)) ?_ (fun _ _ ↦ le_rfl) ?_
  · intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (Nat.succ_lt_succ (mem_filter.mp hj).2)
  · intro i hi _
    have hil := Nat.le_of_lt_succ (mem_range.mp hi)
    have hg := hs.pos i (hil.trans ((Nat.le_add_right l H).trans hl))
    positivity

/-- The early second family and uncollected operation terms of one run in
Supplement `prop:two-run-stopping`. The bounds `he` and `hr` at each order through
`l` are assumed here (expected from Core `eq:theorem-two` with the powers of
[WL] `eq:regular-part` and `eq:r-bound`). No estimate is required at later orders,
and the operation domains may be nonempty. -/
theorem TermAction.norm_sum_second_add_r_through_le
    {K H : ℕ} {s gbar b E : ℝ} {g : ℕ → ℝ}
    (hs : IsCouplingSlope g K s gbar) (hH : 1 ≤ H) (hl : l + H ≤ K)
    (hb : 2 < b) (hE : 0 ≤ E)
    (X Y : Fin n → Finset (Site C.size))
    (he : ∀ j : Fin n, j.val < l →
      ‖T.secondRegularPartAt D d a hG U j‖ ≤
        E * g (j + 1) ^ (2 * b - 2) * ∑ m : Fin n with j ≤ m,
          (d.toDomainSeq.layerCellCount (d.succ_le_k m) (X j) : ℝ))
    (hr : ∀ j : Fin n, j.val < l →
      ‖T.rPartAt d a hG U j‖ ≤
        E * g (j + 1) ^ (2 * b + 2) * ∑ m : Fin n with j ≤ m,
          (d.toDomainSeq.layerCount (d.succ_le_k m) (Y j) : ℝ)) :
    ‖∑ j : Fin n with j.val < l,
        (T.secondRegularPartAt D d a hG U j + T.rPartAt d a hG U j)‖ ≤
      E * (2 * (s⁻¹ ^ (b - 1) * (1 + (b - 2)⁻¹))) * (H : ℝ) ^ (2 - b) *
        ∑ m : Fin (n + 1),
          (#(d.toDomainSeq.layer m ((Nat.le_of_lt_succ m.isLt).trans d.ord_le)) : ℝ) := by
  let V := ∑ m : Fin (n + 1),
    (#(d.toDomainSeq.layer m ((Nat.le_of_lt_succ m.isLt).trans d.ord_le)) : ℝ)
  have hV : 0 ≤ V := sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  calc
    _ ≤ ∑ j : Fin n with j.val < l,
        E * (g (j + 1) ^ (2 * b - 2) + g (j + 1) ^ (2 * b + 2)) * V := by
      refine norm_sum_le_of_le _ fun j hj ↦ ?_
      have hjl := (mem_filter.mp hj).2
      have hg := hs.pos (j.val + 1) (by omega)
      rw [mul_add, add_mul]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (he j hjl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact d.sum_local_le_sum_card_layer _ fun m ↦
          d.toDomainSeq.layerCellCount_le_card (d.succ_le_k m)
      · refine (hr j hjl).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
        exact d.sum_local_le_sum_card_layer _ fun m ↦
          d.toDomainSeq.layerCount_le_card (d.succ_le_k m)
    _ ≤ _ := by
      rw [← sum_mul, ← mul_sum, mul_assoc E (2 * _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hs.sum_early_powers_le hH hl hb n) hE) hV

end CoreLean.WilsonLoop
