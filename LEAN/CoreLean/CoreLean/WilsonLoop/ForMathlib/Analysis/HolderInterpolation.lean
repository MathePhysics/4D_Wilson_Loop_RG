module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Interpolation.KFunctional
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Normed.Module.Mean
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Tactic.FieldSimp

/-!
# Hölder interpolation and discrete derivatives

## Main statements

* `norm_sub_le_rpow_mul_of_holder_of_bounded` interpolates a uniform bound and a Hölder bound.
* `norm_discreteDeriv_le_interp` bounds a forward derivative using its Hölder modulus and
  the supremum of the function on a finite lattice interval.
* `norm_sub_le_of_holder_below_scale` combines local and uniform bounds at a given scale.

## Implementation notes

The first bound is the real-valued form of Mathlib's `HolderWith.interpolate` with one
exponent zero. It belongs next to `Mathlib.Topology.MetricSpace.Holder`.

A segment with `⌈t / a⌉₊` bonds reaches distance `t`, but every left endpoint is closer than
`t`. This permits the use of a real comparison length even below one lattice spacing.
Near the right endpoint we reflect the segment to stay within the interval.

## References

Supplement `lem:two-run-one-cube` (e) and (ii), `def:two-run-families` and `eq:split-bounds`.
-/

public section

open Finset Real

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Interpolate a uniform bound with the Hölder modulus in Supplement
`lem:two-run-one-cube` (e), including the endpoint `β = β₀`. -/
theorem norm_sub_le_rpow_mul_of_holder_of_bounded {f : X → E} {A b β₀ β : ℝ}
    (hβ : 0 < β) (hββ₀ : β ≤ β₀) (hb₀ : 0 ≤ b)
    (hA : ∀ x, ‖f x‖ ≤ A) (hb : ∀ x y, ‖f x - f y‖ ≤ b * dist x y ^ β₀) (x y : X) :
    ‖f x - f y‖ ≤ (2 * A) ^ (1 - β / β₀) * b ^ (β / β₀) * dist x y ^ β := by
  have h₀ := hβ.trans_le hββ₀
  have hθ : β / β₀ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one h₀).2 hββ₀⟩
  have hxy : ‖f x - f y‖ ≤ 2 * A :=
    (norm_sub_le _ _).trans ((add_le_add (hA x) (hA y)).trans_eq (two_mul A).symm)
  refine (le_rpow_mul_rpow_of_le hθ (norm_nonneg _) hxy (hb x y)).trans_eq ?_
  rw [Real.mul_rpow hb₀ (by positivity), ← Real.rpow_mul dist_nonneg,
    mul_div_cancel₀ _ h₀.ne', mul_assoc]

/-- Supplement `lem:two-run-one-cube` (ii), the part below the scale in `eq:split-bounds`.
A local Hölder bound up to `ρ` and a uniform bound at `ρ` suffice at all distances. -/
theorem norm_sub_le_of_holder_below_scale {X : Type*} [PseudoMetricSpace X]
    {g : X → E} {B a ρ β β₀ : ℝ}
    (ha : 0 < a) (hρ : 0 ≤ ρ) (hB : 0 ≤ B) (hβ : 0 ≤ β) (hle : β ≤ β₀)
    (hnear : ∀ x y, dist x y ≤ ρ → ‖g x - g y‖ ≤ B * (dist x y / a) ^ β₀)
    (hbound : ∀ x, ‖g x‖ ≤ B * (ρ / a) ^ β₀) (x y : X) :
    ‖g x - g y‖ ≤ 2 * B * (dist x y / a) ^ β * (ρ / a) ^ (β₀ - β) := by
  have hδ := sub_nonneg.mpr hle
  have split (r : ℝ) (hr : 0 ≤ r) :
      r ^ β₀ = r ^ β * r ^ (β₀ - β) := by
    rw [← Real.rpow_add_of_nonneg hr hβ hδ, add_sub_cancel]
  rcases le_total (dist x y) ρ with h | h
  · refine (hnear x y h).trans ?_
    rw [split _ (by positivity), ← mul_assoc]
    gcongr
    linarith
  · refine (norm_sub_le _ _).trans ((add_le_add (hbound x) (hbound y)).trans ?_)
    rw [← two_mul, split _ (by positivity), ← mul_assoc, ← mul_assoc]
    gcongr

variable [NormedSpace ℝ E]

/-- A segment estimate for Supplement `lem:two-run-one-cube` (e). Only the two endpoint
values and the variation of the derivative from the starting point enter the bound. -/
theorem norm_discreteDeriv_le_of_segment {f : ℤ → E} {x : ℤ} {a t S R : ℝ}
    (ha : 0 < a) (ht : 0 < t) (hx : ‖f x‖ ≤ S) (hend : ‖f (x + ⌈t / a⌉₊)‖ ≤ S)
    (h : ∀ i : ℕ, i * a < t →
      ‖a⁻¹ • fwdDiff 1 f (x + i) - a⁻¹ • fwdDiff 1 f x‖ ≤ R) :
    ‖a⁻¹ • fwdDiff 1 f x‖ ≤ 2 * S / t + R := by
  let k := ⌈t / a⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (by positivity)
  have htk : t ≤ k * a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
  let D (i : ℕ) := a⁻¹ • fwdDiff 1 f (x + i)
  let M := (k : ℝ)⁻¹ • ∑ i ∈ range k, D i
  have hM : ‖M - a⁻¹ • fwdDiff 1 f x‖ ≤ R := by
    refine norm_inv_smul_sum_sub_le hk (card_range k) fun i hi ↦ h i ?_
    exact (lt_div_iff₀ ha).mp (Nat.lt_ceil.mp (mem_range.mp hi))
  have hsum : ∑ i ∈ range k, D i = a⁻¹ • (f (x + k) - f x) := by
    simp only [D, fwdDiff, ← Finset.smul_sum]
    congr 1
    simpa only [Nat.cast_succ, add_assoc, Nat.cast_zero, add_zero] using
      sum_range_sub (fun i : ℕ ↦ f (x + i)) k
  have hm : ‖M‖ ≤ 2 * S / t := by
    dsimp only [M]
    rw [hsum, smul_smul, ← mul_inv, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_eq_div]
    have hS := (norm_nonneg _).trans hx
    exact div_le_div₀ (by positivity) ((norm_sub_le _ _).trans
      ((add_le_add hend hx).trans_eq (two_mul S).symm)) ht htk
  rw [norm_sub_rev] at hM
  exact (norm_le_norm_sub_add _ M).trans ((add_le_add hM hm).trans_eq (add_comm ..))

/-- A comparison segment on a block for Supplement `lem:two-run-one-cube` (e).
For `2t ≤ Na`, at least one of the two segments of `⌈t / a⌉₊` bonds starting with the
bond at `x` stays in the block, counting that bond in either direction. -/
theorem norm_discreteDeriv_le_of_Icc {f : ℤ → E} {a t S R : ℝ} {m : ℤ} {N : ℕ}
    (ha : 0 < a) (ht : 0 < t) (htN : 2 * t ≤ N * a)
    (hS : ∀ y ∈ Set.Icc m (m + N), ‖f y‖ ≤ S) {x : ℤ} (hx : x ∈ Set.Ico m (m + N))
    (h : ∀ y ∈ Set.Ico m (m + N), a * |(y - x : ℝ)| < t →
      ‖a⁻¹ • fwdDiff 1 f y - a⁻¹ • fwdDiff 1 f x‖ ≤ R) :
    ‖a⁻¹ • fwdDiff 1 f x‖ ≤ 2 * S / t + R := by
  simp only [Set.mem_Icc, Set.mem_Ico] at hS hx h
  have hk : 2 * ⌈t / a⌉₊ ≤ N + 1 := by
    have hhalf : t / a ≤ ((N + 1) / 2 : ℕ) := by
      have : (N : ℝ) ≤ 2 * ((N + 1) / 2 : ℕ) := by exact_mod_cast (by omega)
      rw [div_le_iff₀ ha]
      nlinarith
    have := Nat.ceil_le.2 hhalf
    omega
  have hi_lt (i : ℕ) (hi : i * a < t) : i < ⌈t / a⌉₊ :=
    Nat.lt_ceil.2 ((lt_div_iff₀ ha).2 hi)
  by_cases hf : x + ⌈t / a⌉₊ ≤ m + N
  · refine norm_discreteDeriv_le_of_segment ha ht (hS x (by omega)) (hS _ (by omega))
      fun i hi ↦ ?_
    have := hi_lt i hi
    apply h (x + i) (by omega)
    simpa only [Int.cast_add, Int.cast_natCast, add_sub_cancel_left,
      Nat.abs_cast, mul_comm a] using hi
  · -- Reflect the block and negate the field so the oriented differences agree.
    let g : ℤ → E := fun y ↦ -f (x - y + 1)
    have hg (y : ℤ) : fwdDiff 1 g y = fwdDiff 1 f (x - y) := by
      simp only [g, fwdDiff, sub_add_eq_sub_sub, sub_add_cancel, neg_sub_neg]
    have hg₀ : fwdDiff 1 g 0 = fwdDiff 1 f x := by rw [hg, sub_zero]
    rw [← hg₀]
    refine norm_discreteDeriv_le_of_segment (f := g) ha ht ?_ ?_ fun i hi ↦ ?_
    · simp only [g, norm_neg]
      exact hS _ (by omega)
    · simp only [g, norm_neg]
      exact hS _ (by omega)
    · have := hi_lt i hi
      rw [hg₀, zero_add, hg]
      apply h (x - i) (by omega)
      simpa only [Int.cast_sub, Int.cast_natCast, sub_sub_cancel_left, abs_neg,
        Nat.abs_cast, mul_comm a] using hi

/-- Supplement `lem:two-run-one-cube` (e), discrete interpolation on a block of `N` bonds
of spacing `a`. The uniform bound uses only sites of the block and the Hölder bound uses
only its bonds. The comparison length `ℓ` can be any length from `2 * a` to `N * a`. -/
theorem norm_discreteDeriv_le_interp {f : ℤ → E} {a ℓ S H β : ℝ} {m : ℤ} {N : ℕ}
    (ha : 0 < a) (haℓ : 2 * a ≤ ℓ) (hN : ℓ ≤ N * a) (hβ : 0 < β) (hβ1 : β ≤ 1)
    (hS : ∀ x ∈ Set.Icc m (m + N), ‖f x‖ ≤ S)
    (hH : ∀ x ∈ Set.Ico m (m + N), ∀ y ∈ Set.Ico m (m + N),
      ‖a⁻¹ • fwdDiff 1 f x - a⁻¹ • fwdDiff 1 f y‖ ≤ H * (a * |(x - y : ℝ)|) ^ β)
    {x : ℤ} (hx : x ∈ Set.Ico m (m + N)) :
    ‖a⁻¹ • fwdDiff 1 f x‖ ≤
      4 * S ^ (β / (1 + β)) * H ^ (1 / (1 + β)) + 4 / ℓ * S := by
  have hℓ : 0 < ℓ := by linarith
  have hN₂ : 2 ≤ N := by
    have : (2 : ℝ) ≤ N := le_of_mul_le_mul_right (haℓ.trans hN) ha
    exact_mod_cast this
  simp only [Set.mem_Icc, Set.mem_Ico] at hS hH hx
  have hS₀ := (norm_nonneg _).trans (hS x (by omega))
  have hH₀ : 0 ≤ H := by
    have h := (norm_nonneg _).trans (hH (m + 1) (by omega) m (by omega))
    rw [Int.cast_add, Int.cast_one, add_sub_cancel_left, abs_one, mul_one] at h
    exact nonneg_of_mul_nonneg_left h (by positivity)
  have bound (t : ℝ) (ht : 0 < t) (htℓ : t ≤ ℓ / 2) :
      ‖a⁻¹ • fwdDiff 1 f x‖ ≤ 2 * S / t + H * t ^ β := by
    refine norm_discreteDeriv_le_of_Icc (m := m) (N := N) ha ht (by linarith) hS hx
      fun y hy hyx ↦ ?_
    exact (hH y hy x hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) hyx.le hβ.le) hH₀)
  rcases hH₀.eq_or_lt with h | hHpos
  · refine (bound (ℓ / 2) (by positivity) le_rfl).trans_eq ?_
    rw [← h, Real.zero_rpow (by positivity : 1 / (1 + β) ≠ 0)]
    ring
  rcases hS₀.eq_or_lt with h | hSpos
  · have hz := (norm_sub_le _ _).trans (add_le_add (hS (x + 1) (by omega)) (hS x (by omega)))
    rw [← h, add_zero] at hz
    rw [fwdDiff, norm_smul, le_antisymm hz (norm_nonneg _), mul_zero]
    positivity
  let t := (S / H) ^ (1 / (1 + β))
  have ht : 0 < t := by unfold t; positivity
  have hpow : H * t ^ β = S / t := by
    rw [eq_div_iff ht.ne', mul_assoc, ← Real.rpow_add_one ht.ne', add_comm β]
    unfold t
    rw [← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by positivity),
      Real.rpow_one, mul_div_cancel₀ _ hHpos.ne']
  have hbal : S / t = S ^ (β / (1 + β)) * H ^ (1 / (1 + β)) := by
    unfold t
    rw [Real.div_rpow hSpos.le hHpos.le, div_div_eq_mul_div, mul_div_right_comm,
      show β / (1 + β) = 1 - 1 / (1 + β) by field_simp; ring,
      Real.rpow_sub hSpos, Real.rpow_one]
  -- Compare over twice the balancing length, capped at half the block length.
  have hvar : H * (2 * t) ^ β ≤ 2 * (S / t) := by
    rw [Real.mul_rpow (by norm_num) ht.le, mul_left_comm, hpow]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le one_le_two hβ1).trans_eq (Real.rpow_one 2))
      (by positivity)
  have hpos : 0 ≤ S / t := by positivity
  rw [mul_assoc 4, ← hbal]
  rcases le_total (2 * t) (ℓ / 2) with h | h
  · refine (bound (2 * t) (by positivity) h).trans ?_
    rw [mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
    linarith [show 0 ≤ 4 / ℓ * S by positivity]
  · refine (bound (ℓ / 2) (by positivity) le_rfl).trans ?_
    have hle : H * (ℓ / 2) ^ β ≤ H * (2 * t) ^ β := by gcongr
    rw [show 2 * S / (ℓ / 2) = 4 / ℓ * S by ring]
    linarith
