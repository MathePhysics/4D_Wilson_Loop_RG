module

public import CoreLean.WilsonLoop.Cluster.HardCoreGas
import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.InfiniteSum.Real

/-!
# The Kotecký–Preiss condition from sums at roots

## Main statement

* `HardCoreGas.kp_of_roots` bounds the sum over polymers incompatible with a given polymer
  by counting the roots near its own roots.

## Implementation notes

The contact relation on roots can be directed. Its neighbourhoods may overlap, so we use
the union bound for nonnegative series. This also gives convergence on the incompatible
polymers, even for an infinite gas.

## References

[WL] `lem:root-bound`, `eq:root-bound`, `eq:kp-condition`.
-/

public section

open Finset

namespace CoreLean.WilsonLoop

/-- **Kotecký–Preiss from rooted sums** ([WL] `eq:kp-condition`). Every polymer incompatible
with `q` has a root near some root of `q`. If the sum of `w exp a` at each root converges
and is at most `E`, at most `n` neighbours per root suffice for the bound `n #X(q) E`.
In [WL] the roots are cubes and the weight `w` already includes one factor `exp a`. -/
theorem HardCoreGas.kp_of_roots {Q ι : Type*} (G : HardCoreGas Q) (X : Q → Finset ι)
    (near : ι → Finset ι) {w a : Q → ℝ} {E : ℝ} {n : ℕ} (hw : ∀ q, 0 ≤ w q)
    (hnear : ∀ x, #(near x) ≤ n)
    (hinc : ∀ q q', G.Incompatible q' q → ∃ x ∈ X q, ∃ y ∈ near x, y ∈ X q')
    (hs : ∀ y, Summable fun q : {q | y ∈ X q} ↦ w q * Real.exp (a q))
    (hE : ∀ y, ∑' q : {q | y ∈ X q}, w q * Real.exp (a q) ≤ E)
    (ha : ∀ q, (n * #(X q) : ℕ) * E ≤ a q) : G.KP w a := by
  classical
  intro q
  let T := (X q).biUnion near
  have hT : #T ≤ n * #(X q) := by
    rw [Nat.mul_comm]
    exact card_biUnion_le_card_mul _ _ _ fun x _ ↦ hnear x
  have hcov : ∀ q' ∈ {q' | G.Incompatible q' q}, ∃ y ∈ T, y ∈ X q' := by
    intro q' hq'
    obtain ⟨x, hx, y, hy, hy'⟩ := hinc q q' hq'
    exact ⟨y, mem_biUnion.2 ⟨x, hx, hy⟩, hy'⟩
  obtain ⟨y, -, -⟩ := hcov q (G.incompatible_refl q)
  have hE0 : 0 ≤ E :=
    le_trans (tsum_nonneg fun q' ↦ mul_nonneg (hw _) (Real.exp_pos _).le) (hE y)
  obtain ⟨hS, hle⟩ := summable_and_tsum_indicator_le_sum_indicator
    (f := fun q' ↦ w q' * Real.exp (a q')) (u := fun y ↦ {q' | y ∈ X q'})
    (fun _ _ q' _ ↦ mul_nonneg (hw q') (Real.exp_pos _).le) hcov
    (fun y _ ↦ summable_subtype_iff_indicator.1 (hs y))
  refine ⟨summable_subtype_iff_indicator.2 hS, ?_⟩
  simp only [← _root_.tsum_subtype] at hle
  refine hle.trans ((sum_le_sum (fun y _ ↦ hE y)).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) hE0).trans (ha q)

end CoreLean.WilsonLoop
