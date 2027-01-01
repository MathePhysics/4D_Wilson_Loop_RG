module

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Int.Interval
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Geometric tails of an integer-indexed series

`Finset.sum_Ico_int_eq_sum_rays` splits a finite interval at zero in the same order as
`tsum_of_nat_of_neg_add_one`. For an interval `[-p, q)`, the first omitted indices are
`q` and `-(p + 1)`. The estimate `norm_tsum_sub_sum_Ico_le_of_geometric` keeps both
powers in the corner sum of [WL] `eq:corner-tail-sum`.
-/

public section

open Finset

/-- Split the interval in [WL] `eq:corner-tail-sum` into two rays starting at `0` and `-1`. -/
theorem Finset.sum_Ico_int_eq_sum_rays {E : Type*} [AddCommMonoid E] (f : ℤ → E) (p q : ℕ) :
    ∑ b ∈ Ico (-(p : ℤ)) q, f b =
      (∑ b ∈ range q, f b) + ∑ b ∈ range p, f (-(b + 1)) := by
  rw [← Ico_union_Ico_eq_Ico (show -(p : ℤ) ≤ 0 by omega) (show (0 : ℤ) ≤ q by omega),
    sum_union (Ico_disjoint_Ico_consecutive _ _ _), add_comm]
  congr 1
  · symm
    refine sum_bij' (fun b _ ↦ (b : ℤ)) (fun z _ ↦ z.toNat) ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    all_goals simp only [mem_range, mem_Ico]; intros; omega
  · symm
    refine sum_bij' (fun b _ ↦ -((b : ℤ) + 1)) (fun z _ ↦ (-z - 1).toNat)
      ?_ ?_ ?_ ?_ (fun _ _ ↦ rfl)
    all_goals simp only [mem_range, mem_Ico]; intros; omega

/-- The geometric tail estimate of [WL] `eq:corner-tail-sum` before replacing the two
exponents by a common lower bound. The pointwise decay is assumed as in `lem:coefficients`(ii). -/
theorem norm_tsum_sub_sum_Ico_le_of_geometric {E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {f : ℤ → E} {B y : ℝ} (hy₀ : 0 ≤ y) (hy : y < 1)
    (hf : ∀ b, ‖f b‖ ≤ B * y ^ b.natAbs) (p q : ℕ) :
    ‖∑' b, f b - ∑ b ∈ Ico (-(p : ℤ)) q, f b‖ ≤ B * (y ^ q + y ^ (p + 1)) / (1 - y) := by
  have h₁ : ∀ n : ℕ, ‖f n‖ ≤ B * y ^ n := fun n ↦ by simpa using hf n
  have h₂ : ∀ n : ℕ, ‖f (-(n + 1))‖ ≤ B * y * y ^ n := by
    intro n
    rw [mul_assoc, ← pow_succ']
    simpa only [Int.natAbs_neg, ← Nat.cast_add_one, Int.natAbs_natCast] using hf (-(n + 1))
  have hgeo := summable_geometric_of_lt_one hy₀ hy
  have hpos := (hgeo.mul_left B).of_norm_bounded h₁
  have hneg := (hgeo.mul_left (B * y)).of_norm_bounded h₂
  have hn := norm_sub_le_of_geometric_bound_of_hasSum hy h₂ hneg.hasSum p
  rw [mul_assoc, ← pow_succ'] at hn
  rw [norm_sub_rev, sum_Ico_int_eq_sum_rays, tsum_of_nat_of_neg_add_one hpos hneg,
    add_sub_add_comm, mul_add, add_div]
  exact (norm_add_le _ _).trans
    (add_le_add (norm_sub_le_of_geometric_bound_of_hasSum hy h₁ hpos.hasSum q) hn)
