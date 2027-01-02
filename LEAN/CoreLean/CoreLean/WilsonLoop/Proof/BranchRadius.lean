module

public import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.SchwarzPick
import CoreLean.WilsonLoop.ForMathlib.Analysis.Complex.CauchyConvex
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Group.FinsetFiber
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# A uniform radius along a branch, and the change of one boundary argument

The last comparison of Supplement `sec:composition-comparisons` follows a boundary field along a
branch of steps and operations, each a holomorphic map from one ball to the next.  If the field
starts in a quarter of its ball and the images of zero are small and summable, it stays in a third
of every later ball.  Changing the boundary fields of a term at such a point by at most `4 D` times
the radii then changes the term by at most `8 M D`, which is `eq:boundary-radius`.

## Main statements

* `Complex.artanh_norm_div_le_add_sum_of_chain`: the inequality of Schwarz and Pick along a chain of
  holomorphic maps between balls.
* `Complex.norm_le_third_of_chain_of_pos_zero`, `Complex.norm_le_third_of_chain`: the uniform
  radius.
* `Complex.norm_sub_le_eight_mul`: `eq:boundary-radius`.

## Implementation notes

The maps and the term are arbitrary holomorphic maps.  The following are assumed here:
* the start in a quarter of the first ball (expected from Core `def:other-terms`, `lem:step-term`
  and `lem:chain-boundary-fields`);
* that each map of a branch sends its full ball to the next ball (expected from Core
  `prop:boundary-potentials`, `prop:boundary-potentials-pairs`, `cor:left-behind-pairs` and, for a
  kept representative, `lem:kept-pieces`);
* the bound of its value at zero (expected from Core `prop:boundary-potentials` and `lem:step-term`
  at a step, and from `eq:boundary-field-shift` and `lem:kept-pieces` at an operation);
* the count of at most two maps for each exponent.
-/

public section

open Metric Set Finset

namespace Complex

section Chain

variable {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, NormedSpace ℂ (E k)] {r : ℕ → ℝ}
  {f : ∀ k, E k → E (k + 1)} {v : ∀ k, E k} {n : ℕ}

/-- **Schwarz–Pick along a chain**: if each `f k`, `k < n`, is holomorphic from the ball of radius
`r k` to the ball of radius `r (k + 1)`, then the orbit `v` of a point of the first ball stays in
the balls, and `artanh (‖v k‖ / r k)` grows by at most the sum of the `artanh (‖f j 0‖ / r (j + 1))`
over `j < k`. -/
theorem artanh_norm_div_le_add_sum_of_chain
    (hd : ∀ k < n, DifferentiableOn ℂ (f k) (ball 0 (r k)))
    (hm : ∀ k < n, MapsTo (f k) (ball 0 (r k)) (ball 0 (r (k + 1))))
    (hv : ∀ k < n, v (k + 1) = f k (v k)) (h₀ : v 0 ∈ ball 0 (r 0)) :
    ∀ k ≤ n, v k ∈ ball 0 (r k) ∧ Real.artanh (‖v k‖ / r k) ≤
      Real.artanh (‖v 0‖ / r 0) + ∑ j ∈ range k, Real.artanh (‖f j 0‖ / r (j + 1)) := by
  intro k
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    intro hk
    obtain ⟨hmem, hle⟩ := ih (by lia)
    rw [hv k hk, sum_range_succ, ← add_assoc]
    exact ⟨hm k hk hmem, (artanh_norm_le_add_of_mapsTo_ball (hd k hk) (hm k hk) hmem).trans
      (add_le_add_left hle _)⟩

/-- The room between a quarter and a third of the disc: `artanh (1/4) + 1/32 < artanh (1/3)`. -/
private theorem artanh_quarter_add_lt : Real.artanh (1 / 4) + 1 / 32 < Real.artanh (1 / 3) := by
  have h : Real.artanh (1 / 4) + Real.artanh (1 / 11) = Real.artanh (1 / 3) := by
    rw [Real.artanh_add_artanh (by norm_num) (by norm_num)]
    norm_num
  have hlog := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 6 / 5 by norm_num)
  have h' : Real.artanh (1 / 11) = 1 / 2 * Real.log (6 / 5) := by
    rw [Real.artanh_eq_half_log (by norm_num)]
    norm_num
  rw [← h, h']
  linarith

/-- **A uniform radius along a branch** (Supplement, the paragraph before `eq:boundary-radius`): let
`v` be the orbit of a point under holomorphic maps `f k`, `k < n`, from the ball of radius `r k` to
the ball of radius `r (k + 1)`, with `0 < r 0`.  If `v 0` lies in a quarter of its ball and
`‖f k 0‖ ≤ 2⁻¹ ^ q k / 256 * r (k + 1)`, where each exponent occurs at most twice, then every `v k`
lies in a third of its ball.

In the source the maps are those of the steps and the operations of a branch, at most one of each
for every order. -/
theorem norm_le_third_of_chain_of_pos_zero {q : ℕ → ℕ} (hr₀ : 0 < r 0)
    (hd : ∀ k < n, DifferentiableOn ℂ (f k) (ball 0 (r k)))
    (hm : ∀ k < n, MapsTo (f k) (ball 0 (r k)) (ball 0 (r (k + 1))))
    (hv : ∀ k < n, v (k + 1) = f k (v k)) (h₀ : ‖v 0‖ ≤ r 0 / 4)
    (hz : ∀ k < n, ‖f k 0‖ ≤ 2⁻¹ ^ q k / 256 * r (k + 1))
    (hq : ∀ m, #{k ∈ range n | q k = m} ≤ 2) : ∀ k ≤ n, ‖v k‖ ≤ r k / 3 := by
  -- a ball which contains the image of a nonempty ball has a positive radius
  have hr : ∀ k ≤ n, 0 < r k := fun k ↦ by
    induction k with
    | zero => exact fun _ ↦ hr₀
    | succ k ih => exact fun hk ↦ pos_of_mem_ball (hm k hk (mem_ball_self (ih (by lia))))
  intro k hk
  obtain ⟨hmem, hle⟩ := artanh_norm_div_le_add_sum_of_chain hd hm hv
    (mem_ball_zero_iff.2 (by linarith)) k hk
  have hstart : Real.artanh (‖v 0‖ / r 0) ≤ Real.artanh (1 / 4) := by
    refine Real.artanh_le_artanh (neg_one_lt_zero.trans_le (by positivity)) (by norm_num) ?_
    rw [div_le_iff₀ hr₀]
    linarith
  have hterm : ∀ j ∈ range n,
      Real.artanh (‖f j 0‖ / r (j + 1)) ≤ 1 / 128 * (2⁻¹ : ℝ) ^ q j := fun j hj ↦ by
    have hj : j < n := Finset.mem_range.1 hj
    have hrj : 0 < r (j + 1) := hr (j + 1) hj
    have hzj : ‖f j 0‖ / r (j + 1) ≤ 2⁻¹ ^ q j / 256 := (div_le_iff₀ hrj).2 (hz j hj)
    have hpow : (2⁻¹ : ℝ) ^ q j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h := Real.artanh_le_two_mul (x := ‖f j 0‖ / r (j + 1)) (by positivity) (by linarith)
    linarith
  have hpow : ∑ j ∈ range n, (2⁻¹ : ℝ) ^ q j ≤ 4 := by
    have hfib := sum_le_nsmul_sum_of_card_fiber_le (t := range n) (s := (range n).image q) (φ := q)
      (f := fun j ↦ (2⁻¹ : ℝ) ^ q j) (g := fun m ↦ 2⁻¹ ^ m) (fun _ _ ↦ by positivity)
      (fun _ ↦ mem_image_of_mem q) (fun m _ ↦ hq m) fun _ _ ↦ le_rfl
    have hgeom := summable_geometric_two.sum_le_tsum ((range n).image q) fun _ _ ↦ by positivity
    rw [tsum_geometric_two] at hgeom
    simp only [one_div] at hgeom
    rw [nsmul_eq_mul, Nat.cast_ofNat] at hfib
    linarith
  have hsum : ∑ j ∈ range k, Real.artanh (‖f j 0‖ / r (j + 1)) ≤ 1 / 32 := by
    calc ∑ j ∈ range k, Real.artanh (‖f j 0‖ / r (j + 1))
        ≤ ∑ j ∈ range n, Real.artanh (‖f j 0‖ / r (j + 1)) :=
          sum_le_sum_of_subset_of_nonneg (range_subset_range.2 hk) fun j hj _ ↦
            Real.artanh_nonneg <| div_nonneg (norm_nonneg _)
              (hr (j + 1) (Finset.mem_range.1 hj)).le
      _ ≤ 1 / 128 * ∑ j ∈ range n, (2⁻¹ : ℝ) ^ q j := (sum_le_sum hterm).trans_eq (mul_sum ..).symm
      _ ≤ 1 / 32 := by linarith
  have hrk : 0 < r k := hr k hk
  have hlt : Real.artanh (‖v k‖ / r k) < Real.artanh (1 / 3) := by
    linarith [artanh_quarter_add_lt]
  have hvk : ‖v k‖ / r k < 1 := (div_lt_one hrk).2 (mem_ball_zero_iff.1 hmem)
  rw [Real.artanh_lt_artanh_iff ⟨neg_one_lt_zero.trans_le (by positivity), hvk⟩ (by norm_num),
    div_lt_iff₀ hrk] at hlt
  linarith

/-- `Complex.norm_le_third_of_chain_of_pos_zero` with all the radii assumed positive. -/
theorem norm_le_third_of_chain {q : ℕ → ℕ} (hr : ∀ k ≤ n, 0 < r k)
    (hd : ∀ k < n, DifferentiableOn ℂ (f k) (ball 0 (r k)))
    (hm : ∀ k < n, MapsTo (f k) (ball 0 (r k)) (ball 0 (r (k + 1))))
    (hv : ∀ k < n, v (k + 1) = f k (v k)) (h₀ : ‖v 0‖ ≤ r 0 / 4)
    (hz : ∀ k < n, ‖f k 0‖ ≤ 2⁻¹ ^ q k / 256 * r (k + 1))
    (hq : ∀ m, #{k ∈ range n | q k = m} ≤ 2) : ∀ k ≤ n, ‖v k‖ ≤ r k / 3 :=
  norm_le_third_of_chain_of_pos_zero (hr 0 (Nat.zero_le n)) hd hm hv h₀ hz hq

end Chain

/-- **The change of the boundary arguments** (Supplement `eq:boundary-radius`): let `T` be
holomorphic with `‖T‖ ≤ M` on a product of balls of radii `r i`.  If `h` lies in a third of each
ball and `‖h' i - h i‖ ≤ 4 * D * r i` with `D ≤ 1 / 24`, then `‖T h' - T h‖ ≤ 8 * M * D`.

In the source the difference is at most `2 * D * d i`, and `d i / 2 ≤ r i`. -/
theorem norm_sub_le_eight_mul {ι F : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℂ (E i)] [NormedAddCommGroup F]
    [NormedSpace ℂ F] {T : (∀ i, E i) → F} {h h' : ∀ i, E i} {r : ι → ℝ} {M D : ℝ}
    (hr : ∀ i, 0 < r i) (hD : 0 ≤ D) (hD' : D ≤ 1 / 24)
    (hT : DifferentiableOn ℂ T (univ.pi fun i ↦ ball 0 (r i)))
    (hM : ∀ x ∈ univ.pi fun i ↦ ball (0 : E i) (r i), ‖T x‖ ≤ M)
    (hh : ∀ i, ‖h i‖ ≤ r i / 3) (hδ : ∀ i, ‖h' i - h i‖ ≤ 4 * D * r i) :
    ‖T h' - T h‖ ≤ 8 * M * D := by
  have := Fintype.ofFinite ι
  rcases hD.eq_or_lt with rfl | hD₀
  · have : h' = h := funext fun i ↦ sub_eq_zero.1 <| norm_le_zero_iff.1 <| by simpa using hδ i
    simp [this]
  -- the complex line through `h` and `h'` stays in the product of balls for `‖ζ‖ < 1 / (6 D)`
  have hline : MapsTo (fun ζ : ℂ ↦ h + ζ • (h' - h)) (ball 0 (1 / (6 * D)))
      (univ.pi fun i ↦ ball 0 (r i)) := fun ζ hζ i _ ↦ by
    rw [mem_ball_zero_iff, lt_div_iff₀ (by positivity)] at hζ
    rw [mem_ball_zero_iff]
    calc ‖h i + ζ • (h' i - h i)‖ ≤ r i / 3 + ‖ζ‖ * (4 * D * r i) :=
          (norm_add_le _ _).trans <| add_le_add (hh i) <| (norm_smul _ _).trans_le <|
            mul_le_mul_of_nonneg_left (hδ i) (norm_nonneg _)
      _ < r i := by nlinarith [hr i]
  have hd : DifferentiableOn ℂ (fun ζ : ℂ ↦ T (h + ζ • (h' - h))) (ball 0 (1 / (6 * D))) :=
    hT.comp ((differentiable_id.smul_const _).const_add _).differentiableOn hline
  -- the discs of radius `1 / (8 D)` about the points of the unit disc stay in this disc
  have hsub : ∀ z ∈ closedBall (0 : ℂ) 1, ball z (1 / (8 * D)) ⊆ ball 0 (1 / (6 * D)) := by
    intro z hz
    refine ball_subset_ball' ?_
    have h₁ : 1 / (6 * D) = 1 / (8 * D) + 1 / (24 * D) := by
      field_simp
      norm_num
    have h₂ : 1 ≤ 1 / (24 * D) := (one_le_div (by positivity)).2 (by linarith)
    linarith [mem_closedBall.1 hz]
  have key := (convex_closedBall (0 : ℂ) 1).norm_image_sub_le_of_forall_ball_subset
    (by positivity) hd (fun ζ hζ ↦ hM _ (hline hζ)) hsub (x := 0) (y := 1) (by simp) (by simp)
  simp only [one_smul, zero_smul, add_zero, add_sub_cancel, sub_zero, norm_one, mul_one] at key
  refine key.trans_eq ?_
  field_simp

end Complex
