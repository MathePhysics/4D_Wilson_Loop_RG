module

public import Mathlib.Algebra.Group.Indicator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Hölder bounds on a space with a variable scale

A function `f` on a metric space with a scale `r x ≥ 0` at each point, of size `b * r x ^ D`, which
satisfies a Hölder bound of exponent `D` for the pairs closer than `c` times the larger scale,
satisfies one for all pairs: at larger distances the two values suffice. The same holds for the
extension by zero of a function given on a set `S`, if the points of `S` at which it does not vanish
are at a distance of at least `c` times their scale from the complement of `S`.

## Main statements

* `norm_sub_le_rpow_of_mul_max_le`: the bound of a difference by the two values.
* `norm_indicator_sub_le_rpow`: the global Hölder bound of the extension by zero.
* `norm_sub_le_rpow_of_local`: the global Hölder bound of a function on the whole space.
* `holderWith_of_local_norm_sub_le` expresses the last bound using `HolderWith`.

## Implementation notes

The scale enters the hypotheses through real powers. For a single scale and a loss in the
exponent see `norm_sub_le_of_holder_below_scale`.

Mathlib candidate, for `Mathlib/Topology/MetricSpace/Holder.lean`.

## References

Supplement `eq:cut-variation`.
-/

public section

variable {X E : Type*} [PseudoMetricSpace X] [SeminormedAddCommGroup E]

/-- Two vectors of norms at most `b * r ^ D` and `b * s ^ D` differ by at most
`2 * b * c ^ (-D) * d ^ D` if `c * max r s ≤ d`. -/
theorem norm_sub_le_rpow_of_mul_max_le {u v : E} {r s b c d D : ℝ} (hD : 0 ≤ D) (hc : 0 < c)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hb : 0 ≤ b) (hu : ‖u‖ ≤ b * r ^ D) (hv : ‖v‖ ≤ b * s ^ D)
    (hd : c * max r s ≤ d) : ‖u - v‖ ≤ 2 * b * c ^ (-D) * d ^ D := by
  have hd₀ : 0 ≤ d := (mul_nonneg hc.le (le_max_of_le_left hr)).trans hd
  have key {t : ℝ} (ht : 0 ≤ t) (hle : t ≤ max r s) : t ^ D ≤ c ^ (-D) * d ^ D := by
    rw [Real.rpow_neg hc.le, ← div_eq_inv_mul, ← Real.div_rpow hd₀ hc.le]
    exact Real.rpow_le_rpow ht ((le_div_iff₀' hc).2
      ((mul_le_mul_of_nonneg_left hle hc.le).trans hd)) hD
  calc ‖u - v‖ ≤ ‖u‖ + ‖v‖ := norm_sub_le u v
    _ ≤ b * (c ^ (-D) * d ^ D) + b * (c ^ (-D) * d ^ D) :=
        add_le_add (hu.trans (mul_le_mul_of_nonneg_left (key hr (le_max_left r s)) hb))
          (hv.trans (mul_le_mul_of_nonneg_left (key hs (le_max_right r s)) hb))
    _ = 2 * b * c ^ (-D) * d ^ D := by ring

/-- **Extension by zero of a Hölder function with a variable scale.** On `S` let `f` be at most
`b * r x ^ D`, with the Hölder bound `a * dist x y ^ D` for the pairs closer than `c` times the
larger scale, and let the points of `S` with `f x ≠ 0` be at a distance of at least `c * r x` from
the complement of `S`. Then the extension of `f` by zero satisfies a Hölder bound for all pairs. -/
theorem norm_indicator_sub_le_rpow {f : X → E} {r : X → ℝ} {S : Set X} {a b c D : ℝ}
    (hD : 0 ≤ D) (hc : 0 < c) (hr : ∀ x ∈ S, 0 ≤ r x) (hb : 0 ≤ b)
    (hf : ∀ x ∈ S, ‖f x‖ ≤ b * r x ^ D)
    (hloc : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ c * max (r x) (r y) → ‖f x - f y‖ ≤ a * dist x y ^ D)
    (hS : ∀ x ∈ S, f x ≠ 0 → ∀ y ∉ S, c * r x ≤ dist x y) (x y : X) :
    ‖S.indicator f x - S.indicator f y‖ ≤ max a (2 * b * c ^ (-D)) * dist x y ^ D := by
  have hdist (x y : X) : 0 ≤ dist x y ^ D := Real.rpow_nonneg dist_nonneg D
  have hmax : 0 ≤ max a (2 * b * c ^ (-D)) := le_max_of_le_right (by positivity)
  have hfar {x y : X} (h : ‖S.indicator f x - S.indicator f y‖ ≤
      2 * b * c ^ (-D) * dist x y ^ D) :
      ‖S.indicator f x - S.indicator f y‖ ≤ max a (2 * b * c ^ (-D)) * dist x y ^ D :=
    h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (hdist x y))
  -- a pair across the boundary of `S` is a distant one, unless both values vanish
  have hcross {x y : X} (hx : x ∈ S) (hy : y ∉ S) :
      ‖S.indicator f x - S.indicator f y‖ ≤ max a (2 * b * c ^ (-D)) * dist x y ^ D := by
    by_cases hfx : f x = 0
    · simpa [hx, hy, hfx] using mul_nonneg hmax (hdist x y)
    · refine hfar (norm_sub_le_rpow_of_mul_max_le hD hc (hr x hx) le_rfl hb ?_ ?_ ?_)
      · simpa [hx] using hf x hx
      · simpa [hy] using mul_nonneg hb (Real.rpow_nonneg le_rfl D)
      · simpa [hr x hx] using hS x hx hfx y hy
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
  · rcases le_total (dist x y) (c * max (r x) (r y)) with h | h
    · simpa only [Set.indicator_of_mem hx, Set.indicator_of_mem hy] using
        (hloc x hx y hy h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hdist x y))
    · refine hfar (norm_sub_le_rpow_of_mul_max_le hD hc (hr x hx) (hr y hy) hb ?_ ?_ h)
      · simpa only [Set.indicator_of_mem hx] using hf x hx
      · simpa only [Set.indicator_of_mem hy] using hf y hy
  · exact hcross hx hy
  · rw [norm_sub_rev, dist_comm]
    exact hcross hy hx
  · simpa [hx, hy] using mul_nonneg hmax (hdist x y)

/-- **A local Hölder bound with a variable scale is a global one** for a function of size
`b * r x ^ D`: if the bound holds for the pairs closer than `c` times the larger scale, it holds for
all pairs, with the constant `max a (2 * b * c ^ (-D))`. -/
theorem norm_sub_le_rpow_of_local {f : X → E} {r : X → ℝ} {a b c D : ℝ} (hD : 0 ≤ D) (hc : 0 < c)
    (hr : ∀ x, 0 ≤ r x) (hb : 0 ≤ b) (hf : ∀ x, ‖f x‖ ≤ b * r x ^ D)
    (hloc : ∀ x y, dist x y ≤ c * max (r x) (r y) → ‖f x - f y‖ ≤ a * dist x y ^ D) (x y : X) :
    ‖f x - f y‖ ≤ max a (2 * b * c ^ (-D)) * dist x y ^ D := by
  simpa only [Set.indicator_univ] using norm_indicator_sub_le_rpow (S := Set.univ) hD hc
    (fun x _ ↦ hr x) hb (fun x _ ↦ hf x) (fun x _ y _ ↦ hloc x y)
    (fun _ _ _ y hy ↦ absurd (Set.mem_univ y) hy) x y

open scoped NNReal

/-- The Hölder bound of Supplement `eq:cut-variation` as `HolderWith`. Let `‖f x‖ ≤ b * r x ^ D`
at every point, and let `f` satisfy the bound `a * dist x y ^ D` for the pairs closer than `c` times
the larger scale. Then `f` is Hölder of exponent `D` with constant `max a (2 * b * c ^ (-D))`. -/
theorem holderWith_of_local_norm_sub_le {f : X → E} {r : X → ℝ} {a b c : ℝ} {D : ℝ≥0}
    (hc : 0 < c) (hr : ∀ x, 0 ≤ r x) (hb : 0 ≤ b)
    (hf : ∀ x, ‖f x‖ ≤ b * r x ^ (D : ℝ))
    (hloc : ∀ x y, dist x y ≤ c * max (r x) (r y) → ‖f x - f y‖ ≤ a * dist x y ^ (D : ℝ)) :
    HolderWith (max a (2 * b * c ^ (-(D : ℝ)))).toNNReal D f := by
  intro x y
  rw [edist_dist, dist_eq_norm, edist_dist, ENNReal.ofReal_rpow_of_nonneg dist_nonneg D.coe_nonneg]
  have h := norm_sub_le_rpow_of_local D.coe_nonneg hc hr hb hf hloc x y
  exact (ENNReal.ofReal_le_ofReal h).trans_eq
    (ENNReal.ofReal_mul (le_max_of_le_right (by positivity)))
