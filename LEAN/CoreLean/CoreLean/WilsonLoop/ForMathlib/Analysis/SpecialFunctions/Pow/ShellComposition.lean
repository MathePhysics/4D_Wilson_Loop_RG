module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import CoreLean.WilsonLoop.ForMathlib.Algebra.Order.BigOperators.Group.FinsetFiber

/-!
# Composition of exponentially decaying kernels across shells

Let the points of an index set lie in shells, numbered by integers `m x`, and let `d` be a distance
for which the shells have the width `W`: a path from `x` to `y` crosses the shells strictly between,
so that `d x y ≥ W (|m x - m y| - 1)`.  The bounds of an operator between such points carry the
decay `e^{-κ d}` and powers `L^{p |m x - m y|}` of the ratios of the scales of the shells.  If
`p log L` is at most `W` times a part of the rate, that part absorbs the powers up to one factor
`L^p`, and the kernels compose as if the powers were absent.

In the supplement of the Wilson-loop paper (`BALABAN_SUPPLEMENT.tex`, `lem:shell-composition`) the
points are the blocks of a local sequence of domains, `d` is its weighted distance, and
`W = 2 R₀ M₀`.

## Main definitions

* `IsShellDist d m W`: `d ≥ 0` satisfies the triangle inequality, and the shells of `m` have the
  width `W` for `d`.

## Main statements

* `Real.rpow_mul_exp_neg_le_of_crossing`: one link, `L^{p k} e^{-(κ + ν) D} ≤ L^p e^{-κ D}`.  For a
  product of several kernels, apply it to each factor and then sum the chain.
* `Real.sum_le_rpow_mul_exp_neg_of_crossing`: the composition with the rate split in three arbitrary
  parts, for the distance, the crossing of the shells, and the sum.
* `IsShellDist.sum_le`: the composition with the rate split in thirds.
* `IsShellDist.sum_le_of_card_fiber_le`: the same for an intermediate space which is mapped to the
  first with at most `n` points over each point, at the cost of the factor
  `n e^{⅓ κ r}` if the map moves the points by at most `r`.
* `IsShellDist.sum_le_two_mul_of_card_fiber_le`: the form of the source, `r = 2`, `κ ≤ 1` and the
  factor `2 n`.
* `Finset.sum_exp_neg_le_of_card_fiber_le`: the comparison of the two sums over the intermediate
  points.

## Implementation notes

The source asks for `(p + 1) log L ≤ ⅔ κ R₀ M₀ = ⅓ κ W`; `p log L ≤ ⅓ κ W` suffices.  The exponent
`k w` of the power of `L` is any number which is at most one of `|m z - m w|` and `|m w - m z'|`,
which contains both forms of the lemma.  The bound `c` of the sum over the intermediate points is a
hypothesis (`lem:summation` of the Core for the blocks of a sequence of domains).

Mathlib candidates: the first statement for `Mathlib/Analysis/SpecialFunctions/Pow/Real.lean`; the
others would form a file next to it.

## References

* `Continuum Limit Manuscripts/BALABAN_SUPPLEMENT.tex`: `lem:shell-composition`,
  `eq:shell-composition`.
-/

public section

open Real
open scoped Finset

/-- **The crossing of the shells absorbs a power**: `L^{p k} e^{-(κ + ν) D} ≤ L^p e^{-κ D}` if
`D ≥ W (k - 1)` and `p log L ≤ ν W`. -/
theorem Real.rpow_mul_exp_neg_le_of_crossing {L p κ ν W k D : ℝ} (hL : 1 ≤ L) (hp : 0 ≤ p)
    (hν : 0 ≤ ν) (hD : 0 ≤ D) (hW : p * log L ≤ ν * W) (hk : W * (k - 1) ≤ D) :
    L ^ (p * k) * exp (-((κ + ν) * D)) ≤ L ^ p * exp (-(κ * D)) := by
  have hcross : p * log L * (k - 1) ≤ ν * D := by
    rcases le_total k 1 with h | h
    · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp (log_nonneg hL)) (by linarith)).trans
        (mul_nonneg hν hD)
    · calc p * log L * (k - 1) ≤ ν * W * (k - 1) := by gcongr
        _ = ν * (W * (k - 1)) := by ring
        _ ≤ ν * D := by gcongr
  rw [rpow_def_of_pos (by linarith), rpow_def_of_pos (by linarith), ← exp_add, ← exp_add]
  exact exp_le_exp.2 (by linarith)

/-- **Composition across shells, for an arbitrary division of the rate**: if
`a w ≤ C L^{p k(w)} e^{-(κ + ν + μ) (e w + e' w)}`, where `e w` and `e' w` are the distances of `w`
from two points at the distance `D ≤ e w + e' w`, the part `ν` of the rate absorbs the powers of
`L`, and `μ` gives the sum over `w`, then `∑ w, a w ≤ L^p c C e^{-κ D}`. -/
theorem Real.sum_le_rpow_mul_exp_neg_of_crossing {ι : Type*} {s : Finset ι} {a k e e' : ι → ℝ}
    {L p κ ν μ W C c D : ℝ} (hL : 1 ≤ L) (hp : 0 ≤ p) (hκ : 0 ≤ κ) (hν : 0 ≤ ν) (hμ : 0 ≤ μ)
    (hC : 0 ≤ C) (hW : p * log L ≤ ν * W) (he : ∀ w ∈ s, 0 ≤ e w) (he' : ∀ w ∈ s, 0 ≤ e' w)
    (hD : ∀ w ∈ s, D ≤ e w + e' w) (hk : ∀ w ∈ s, W * (k w - 1) ≤ e w + e' w)
    (hsum : ∑ w ∈ s, exp (-(μ * e w)) ≤ c)
    (ha : ∀ w ∈ s, a w ≤ C * L ^ (p * k w) * exp (-((κ + ν + μ) * (e w + e' w)))) :
    ∑ w ∈ s, a w ≤ L ^ p * c * C * exp (-(κ * D)) := by
  have hterm : ∀ w ∈ s, a w ≤ L ^ p * C * exp (-(κ * D)) * exp (-(μ * e w)) := fun w hw ↦ by
    have h0 : 0 ≤ e w + e' w := add_nonneg (he w hw) (he' w hw)
    calc a w ≤ C * (L ^ (p * k w) * exp (-((κ + μ + ν) * (e w + e' w)))) := by
          rw [← mul_assoc, add_right_comm κ μ ν]; exact ha w hw
      _ ≤ C * (L ^ p * exp (-((κ + μ) * (e w + e' w)))) := by
          gcongr C * ?_
          exact rpow_mul_exp_neg_le_of_crossing hL hp hν h0 hW (hk w hw)
      _ ≤ C * (L ^ p * exp (-(κ * D) + -(μ * e w))) := by
          gcongr
          linarith [mul_le_mul_of_nonneg_left (hD w hw) hκ, mul_nonneg hμ (he' w hw)]
      _ = L ^ p * C * exp (-(κ * D)) * exp (-(μ * e w)) := by rw [exp_add]; ring
  calc ∑ w ∈ s, a w ≤ L ^ p * C * exp (-(κ * D)) * ∑ w ∈ s, exp (-(μ * e w)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ L ^ p * C * exp (-(κ * D)) * c := by gcongr
    _ = L ^ p * c * C * exp (-(κ * D)) := by ring

/-- **Exponential sums over an index set mapped with bounded fibres**: if `φ` maps `t` to `s` with
at most `n` points over each point, and `e (φ i) ≤ f i + r`, then
`∑ i ∈ t, e^{-μ f i} ≤ n e^{μ r} ∑ x ∈ s, e^{-μ e x}`. -/
theorem Finset.sum_exp_neg_le_of_card_fiber_le {ι X : Type*} [DecidableEq X] {t : Finset ι}
    {s : Finset X} {φ : ι → X} {f : ι → ℝ} {e : X → ℝ} {μ r : ℝ} {n : ℕ} (hμ : 0 ≤ μ)
    (hφ : ∀ i ∈ t, φ i ∈ s) (hn : ∀ x ∈ s, #{i ∈ t | φ i = x} ≤ n)
    (hr : ∀ i ∈ t, e (φ i) ≤ f i + r) :
    ∑ i ∈ t, exp (-(μ * f i)) ≤ n * exp (μ * r) * ∑ x ∈ s, exp (-(μ * e x)) := by
  simpa [mul_assoc, Finset.mul_sum] using Finset.sum_le_nsmul_sum_of_card_fiber_le
    (g := fun x ↦ exp (μ * r) * exp (-(μ * e x))) (fun x _ ↦ by positivity) hφ hn fun i hi ↦ by
      rw [← exp_add]
      exact exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left (hr i hi) hμ])

/-- **A distance between points in shells of the width `W`**: `d` is nonnegative and satisfies the
triangle inequality, and points of the shells `m x` and `m y` lie at the distance at least
`W (|m x - m y| - 1)`, because a path between them crosses the shells strictly between. -/
structure IsShellDist {X : Type*} (d : X → X → ℝ) (m : X → ℤ) (W : ℝ) : Prop where
  /-- The distance is nonnegative. -/
  nonneg (x y : X) : 0 ≤ d x y
  /-- The triangle inequality. -/
  triangle (x y z : X) : d x z ≤ d x y + d y z
  /-- The shells strictly between two points are crossed. -/
  crossing (x y : X) : W * (|(m x : ℝ) - m y| - 1) ≤ d x y

namespace IsShellDist

variable {X : Type*} {d : X → X → ℝ} {m : X → ℤ} {W L p κ C c : ℝ} {s t : Finset X} {a k : X → ℝ}
  {z z' : X}

/-- The crossing of the shells on a path from `z` to `z'` through `w`. -/
theorem crossing_add (hd : IsShellDist d m W) (hW : 0 ≤ W) {w : X} {j : ℝ}
    (hj : j ≤ max |(m z : ℝ) - m w| |(m w : ℝ) - m z'|) : W * (j - 1) ≤ d z w + d w z' := by
  rcases le_max_iff.1 hj with h | h
  · calc W * (j - 1) ≤ W * (|(m z : ℝ) - m w| - 1) := by gcongr
      _ ≤ d z w + d w z' := le_add_of_le_of_nonneg (hd.crossing z w) (hd.nonneg w z')
  · calc W * (j - 1) ≤ W * (|(m w : ℝ) - m z'| - 1) := by gcongr
      _ ≤ d z w + d w z' := le_add_of_nonneg_of_le (hd.nonneg z w) (hd.crossing w z')

/-- **Composition across the shells** (`lem:shell-composition`): if
`a w ≤ C L^{p k(w)} e^{-κ (d(z, w) + d(w, z'))}` for the intermediate points `w`, with `k w` at most
`|m w - m z'|` or at most `|m z - m w|`, and `p log L ≤ ⅓ κ W`, then
`∑ w, a w ≤ L^p c C e^{-⅓ κ d(z, z')}`, where `c` bounds `∑ w, e^{-⅓ κ d(z, w)}`.  In the source
`a w = |S(z ← w)| |T(w ← z')|` and `C = s t`. -/
theorem sum_le (hd : IsShellDist d m W) (hL : 1 ≤ L) (hp : 0 ≤ p) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hW : p * log L ≤ 1 / 3 * κ * W) (hsum : ∑ w ∈ s, exp (-(1 / 3 * κ * d z w)) ≤ c)
    (hk : ∀ w ∈ s, k w ≤ max |(m z : ℝ) - m w| |(m w : ℝ) - m z'|)
    (ha : ∀ w ∈ s, a w ≤ C * L ^ (p * k w) * exp (-(κ * (d z w + d w z')))) :
    ∑ w ∈ s, a w ≤ L ^ p * c * C * exp (-(1 / 3 * κ * d z z')) := by
  have hκ' : 0 < 1 / 3 * κ := by positivity
  have hW0 : 0 ≤ W := nonneg_of_mul_nonneg_right ((mul_nonneg hp (log_nonneg hL)).trans hW) hκ'
  refine sum_le_rpow_mul_exp_neg_of_crossing hL hp hκ'.le hκ'.le hκ'.le hC hW
    (fun w _ ↦ hd.nonneg z w) (fun w _ ↦ hd.nonneg w z') (fun w _ ↦ hd.triangle z w z')
    (fun w hw ↦ hd.crossing_add hW0 (hk w hw)) hsum fun w hw ↦ (ha w hw).trans_eq ?_
  congr 2
  ring

/-- **Composition across the shells, for a finer intermediate space**: if the intermediate points
`t` are mapped by `φ` to the set `s`, with at most `n` points over each point and
`d(z, φ w) ≤ d(z, w) + r`, the bound of `IsShellDist.sum_le` holds with the further factor
`n e^{⅓ κ r}`, where `c` still bounds the sum over `s`. -/
theorem sum_le_of_card_fiber_le [DecidableEq X] (hd : IsShellDist d m W) (hL : 1 ≤ L) (hp : 0 ≤ p)
    (hκ : 0 < κ) (hC : 0 ≤ C) (hW : p * log L ≤ 1 / 3 * κ * W)
    (hsum : ∑ w ∈ s, exp (-(1 / 3 * κ * d z w)) ≤ c) {φ : X → X} {n : ℕ} {r : ℝ}
    (hφ : ∀ w ∈ t, φ w ∈ s) (hn : ∀ x ∈ s, #{w ∈ t | φ w = x} ≤ n)
    (hr : ∀ w ∈ t, d z (φ w) ≤ d z w + r)
    (hk : ∀ w ∈ t, k w ≤ max |(m z : ℝ) - m w| |(m w : ℝ) - m z'|)
    (ha : ∀ w ∈ t, a w ≤ C * L ^ (p * k w) * exp (-(κ * (d z w + d w z')))) :
    ∑ w ∈ t, a w ≤
      n * exp (1 / 3 * κ * r) * (L ^ p * c * C * exp (-(1 / 3 * κ * d z z'))) := by
  have hsum' : ∑ w ∈ t, exp (-(1 / 3 * κ * d z w)) ≤ n * exp (1 / 3 * κ * r) * c :=
    (Finset.sum_exp_neg_le_of_card_fiber_le (by positivity) hφ hn hr).trans (by gcongr)
  exact (hd.sum_le hL hp hκ hC hW hsum' hk ha).trans_eq (by ring)

/-- **Composition across the shells, for the blocks of a finer run** (`lem:shell-composition`, the
sum over the blocks of run B): `IsShellDist.sum_le_of_card_fiber_le` for `r = 2` and `κ ≤ 1`, where
the further factor is at most `2 n`.  In the source `n = L⁴`, the number of the blocks of the extra
shell in a block of the layer `0`, and two points of a block are at the distance at most `2`. -/
theorem sum_le_two_mul_of_card_fiber_le [DecidableEq X] (hd : IsShellDist d m W) (hL : 1 ≤ L)
    (hp : 0 ≤ p) (hκ : 0 < κ) (hκ1 : κ ≤ 1) (hC : 0 ≤ C) (hW : p * log L ≤ 1 / 3 * κ * W)
    (hsum : ∑ w ∈ s, exp (-(1 / 3 * κ * d z w)) ≤ c) {φ : X → X} {n : ℕ}
    (hφ : ∀ w ∈ t, φ w ∈ s) (hn : ∀ x ∈ s, #{w ∈ t | φ w = x} ≤ n)
    (hr : ∀ w ∈ t, d z (φ w) ≤ d z w + 2)
    (hk : ∀ w ∈ t, k w ≤ max |(m z : ℝ) - m w| |(m w : ℝ) - m z'|)
    (ha : ∀ w ∈ t, a w ≤ C * L ^ (p * k w) * exp (-(κ * (d z w + d w z')))) :
    ∑ w ∈ t, a w ≤ 2 * n * (L ^ p * c * C * exp (-(1 / 3 * κ * d z z'))) := by
  have hc : 0 ≤ c := (Finset.sum_nonneg fun _ _ ↦ (exp_pos _).le).trans hsum
  have hexp : exp (1 / 3 * κ * 2) ≤ 2 := by
    rw [← le_log_iff_exp_le two_pos]
    linarith [log_two_gt_d9]
  refine (hd.sum_le_of_card_fiber_le hL hp hκ hC hW hsum hφ hn hr hk ha).trans ?_
  rw [mul_comm (2 : ℝ)]
  gcongr

end IsShellDist
