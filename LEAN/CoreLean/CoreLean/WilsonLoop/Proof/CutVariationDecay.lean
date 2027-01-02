module

public import CoreLean.WilsonLoop.Core.Scales
public import CoreLean.WilsonLoop.ForMathlib.Analysis.SpecialFunctions.ExpDecay
import CoreLean.WilsonLoop.ForMathlib.Topology.MetricSpace.LayeredHolder

/-!
# Changing the data at the cut — decay over the layers and the Hölder quotient in the old unit

In Supplement `eq:cut-variation` the change of the minimiser under a change of the data at the cut
decays over the layers `j < h` by the factor `e^{-A (h - j - 2)₊}`, `A = 27 δ₂ M_c / 2`. By
`Real.exp_neg_mul_sub_two_le_rpow`, for `A ≥ 4 log L` this is at most
`L⁸ (a_j / a_h)^{2 + D}`. This turns the bounds of the derivative in the units `a_j` of the layers
into bounds in the one unit `a_h`, also for its extension by zero through the cut.

## Main statements

* `Scales.sq_spacing_mul_norm_le_of_layer_decay`: the supremum of the derivative in the unit `a_h`.
* `Scales.rpow_spacing_mul_norm_sub_le_of_layer_decay`: the Hölder bound for two vectors.
* `Scales.rpow_spacing_mul_norm_indicator_sub_le`: its Hölder quotients in the unit `a_h`.

## Implementation notes

The field is an arbitrary function on a metric space with a layer at each point. Its bounds on the
layers are hypotheses (expected from the first inequality of `eq:cut-variation`). The indicator
estimate uses ordinary differences. The two-vector estimate also applies to the transported
differences of the source.

## References

Supplement `eq:cut-variation`; Core `def:minimal-sequence` for the condition on `M_c`.
-/

public section

namespace CoreLean.WilsonLoop

namespace Scales

variable (S : Scales) {X E : Type*} [SeminormedAddCommGroup E] {A D K : ℝ}

/-- The decay over the layers in terms of the spacings. -/
private theorem exp_neg_le_rpow_spacing (hA : 4 * Real.log S.L ≤ A) (hD : 0 ≤ D) (hD' : D ≤ 2)
    (j h : ℕ) : Real.exp (-(A * (h - j - 2 : ℕ))) ≤
      S.L ^ 8 * (S.spacing j ^ (2 + D) / S.spacing h ^ (2 + D)) := by
  rw [← Real.div_rpow (S.spacing_pos j).le (S.spacing_pos h).le, S.spacing_div_spacing]
  exact Real.exp_neg_mul_sub_two_le_rpow (by exact_mod_cast S.L_pos) hA (by linarith)
    (by linarith) j h

/-- Convert a bound with weight `a_j^{2 + D}` and layer decay to the unit `a_h`, as in
Supplement `eq:cut-variation`. The bound at layer `j` is assumed here. -/
theorem rpow_spacing_mul_le (hA : 4 * Real.log S.L ≤ A) (hD : 0 ≤ D) (hD' : D ≤ 2)
    (hK : 0 ≤ K) {j h : ℕ} {t : ℝ}
    (ht : S.spacing j ^ (2 + D) * t ≤ K * Real.exp (-(A * (h - j - 2 : ℕ)))) :
    S.spacing h ^ (2 + D) * t ≤ K * S.L ^ 8 := by
  have hj : 0 < S.spacing j ^ (2 + D) := Real.rpow_pos_of_pos (S.spacing_pos j) _
  have hh : 0 < S.spacing h ^ (2 + D) := Real.rpow_pos_of_pos (S.spacing_pos h) _
  have h₁ := ht.trans (mul_le_mul_of_nonneg_left (S.exp_neg_le_rpow_spacing hA hD hD' j h) hK)
  refine le_of_mul_le_mul_left ?_ hj
  calc _ = S.spacing h ^ (2 + D) * (S.spacing j ^ (2 + D) * t) := by ring
    _ ≤ S.spacing h ^ (2 + D) *
        (K * (S.L ^ 8 * (S.spacing j ^ (2 + D) / S.spacing h ^ (2 + D)))) := by gcongr
    _ = _ := by field_simp

/-- **The derivative in the unit `a_h`** (Supplement `eq:cut-variation`): a vector `v` on the layer
`j` with `a_j² ‖v‖ ≤ K e^{-A (h - j - 2)₊}`, `A ≥ 4 log L`, satisfies
`a_h² ‖v‖ ≤ K L⁸ (a_j / a_h)^D`, for `0 ≤ D ≤ 2`. -/
theorem sq_spacing_mul_norm_le_of_layer_decay (hA : 4 * Real.log S.L ≤ A) (hD : 0 ≤ D)
    (hD' : D ≤ 2) (hK : 0 ≤ K) {j h : ℕ} {v : E}
    (hv : S.spacing j ^ 2 * ‖v‖ ≤ K * Real.exp (-(A * (h - j - 2 : ℕ)))) :
    S.spacing h ^ 2 * ‖v‖ ≤ K * S.L ^ 8 * (S.spacing j / S.spacing h) ^ D := by
  have hj := S.spacing_pos j
  have hh := S.spacing_pos h
  have hjD : 0 < S.spacing j ^ D := Real.rpow_pos_of_pos hj D
  have hhD : 0 < S.spacing h ^ D := Real.rpow_pos_of_pos hh D
  have h₁ := S.rpow_spacing_mul_le hA hD hD' hK (t := ‖v‖ / S.spacing j ^ D) (by
    rw [Real.rpow_add hj, Real.rpow_two]
    exact (by field_simp : _ = S.spacing j ^ 2 * ‖v‖).trans_le hv)
  rw [Real.rpow_add hh, Real.rpow_two] at h₁
  rw [Real.div_rpow hj.le hh.le]
  calc _ = S.spacing h ^ 2 * S.spacing h ^ D * (‖v‖ / S.spacing j ^ D) *
        (S.spacing j ^ D / S.spacing h ^ D) := by field_simp
    _ ≤ _ := by gcongr

/-- **Two vectors with layer decay** (Supplement `eq:cut-variation`). The two supremum bounds
and, for `d < c a_{max i j}`, the local Hölder bound with the spacing and decay of the larger
layer are assumed here (expected from the first inequality of `eq:cut-variation`). For
`A ≥ 4 log L` and `0 ≤ D ≤ 2` they give a bound in the unit `a_h` for every `d ≥ 0`.
One vector may already have been transported to the frame of the other. -/
theorem rpow_spacing_mul_norm_sub_le_of_layer_decay {c d : ℝ} {h i j : ℕ} {u v : E}
    (hA : 4 * Real.log S.L ≤ A) (hD : 0 ≤ D) (hD' : D ≤ 2)
    (hK : 0 ≤ K) (hc : 0 < c) (hc' : c ≤ 1) (hd : 0 ≤ d)
    (hu : S.spacing i ^ 2 * ‖u‖ ≤ K * Real.exp (-(A * (h - i - 2 : ℕ))))
    (hv : S.spacing j ^ 2 * ‖v‖ ≤ K * Real.exp (-(A * (h - j - 2 : ℕ))))
    (hloc : d < c * S.spacing (max i j) →
      S.spacing (max i j) ^ (2 + D) * ‖u - v‖ ≤
        K * Real.exp (-(A * (h - max i j - 2 : ℕ))) * d ^ D) :
    S.spacing h ^ (2 + D) * ‖u - v‖ ≤ 2 * c ^ (-D) * S.L ^ 8 * K * d ^ D := by
  rcases le_or_gt (c * S.spacing (max i j)) d with hfar | hnear
  · -- At large distances the two supremum bounds suffice.
    have hh := S.spacing_pos h
    have hhD : 0 < S.spacing h ^ (2 + D) := Real.rpow_pos_of_pos hh _
    set b := K * S.L ^ 8 / S.spacing h ^ (2 + D) with hb
    have hval {k : ℕ} {w : E}
        (hw : S.spacing k ^ 2 * ‖w‖ ≤ K * Real.exp (-(A * (h - k - 2 : ℕ)))) :
        ‖w‖ ≤ b * S.spacing k ^ D := by
      have h₁ := S.sq_spacing_mul_norm_le_of_layer_decay hA hD hD' hK hw
      rw [Real.div_rpow (S.spacing_pos k).le hh.le] at h₁
      rw [hb, Real.rpow_add hh, Real.rpow_two]
      refine le_of_mul_le_mul_left (h₁.trans_eq ?_) (pow_pos hh 2)
      field_simp
    rw [S.spacing_monotone.map_max] at hfar
    have hsub := norm_sub_le_rpow_of_mul_max_le hD hc (S.spacing_pos i).le (S.spacing_pos j).le
      (show 0 ≤ b by positivity) (hval hu) (hval hv) hfar
    refine (mul_le_mul_of_nonneg_left hsub hhD.le).trans_eq ?_
    rw [hb]
    field_simp
  · -- Keep the factor d ^ D on the right, including when d = 0.
    have hloc' := S.rpow_spacing_mul_le hA hD hD' (mul_nonneg hK (Real.rpow_nonneg hd D))
      ((hloc hnear).trans_eq (mul_right_comm _ _ _))
    have hcD := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hc hc' (neg_nonpos.mpr hD)
    calc
      _ ≤ K * d ^ D * S.L ^ 8 := hloc'
      _ ≤ 2 * c ^ (-D) * (K * d ^ D * S.L ^ 8) :=
        le_mul_of_one_le_left (by positivity) (by linarith)
      _ = _ := by ring

/-- **The derivative has the `D` modulus `C Δ` in the unit `a_h`** (Supplement `eq:cut-variation`
and the extension by zero through the cut). Let `F` be a field on a set `Y` with the layers `j x`,
with the bounds of the second and third terms of `eq:cut-variation`, assumed here with the constant
`K = C Δ` (expected from its first inequality): the supremum bound, and the Hölder bound for the
pairs of `Y` closer than `c` times the spacing at one of the points. Let the points of `Y` with
`F x ≠ 0` be at a distance of at least `c a_{j x}` from the complement of `Y`, assumed here
(expected from Core `def:minimal-sequence`). If `A ≥ 4 log L`, the extension of `F` by zero
satisfies the Hölder bound in the unit `a_h` for all pairs, with the constant `2 c^{-D} L⁸ K`.

For the source take `c` to be the minimum of `1/4` and the surface separation constant. -/
theorem rpow_spacing_mul_norm_indicator_sub_le [PseudoMetricSpace X] {F : X → E} {Y : Set X}
    {j : X → ℕ} {h : ℕ} {c : ℝ} (hA : 4 * Real.log S.L ≤ A) (hD : 0 ≤ D) (hD' : D ≤ 2)
    (hK : 0 ≤ K) (hc : 0 < c) (hc' : c ≤ 1)
    (hF : ∀ x ∈ Y, S.spacing (j x) ^ 2 * ‖F x‖ ≤ K * Real.exp (-(A * (h - j x - 2 : ℕ))))
    (hloc : ∀ x ∈ Y, ∀ y ∈ Y, dist x y ≤ c * S.spacing (j x) →
      S.spacing (j x) ^ (2 + D) * ‖F x - F y‖ ≤
        K * Real.exp (-(A * (h - j x - 2 : ℕ))) * dist x y ^ D)
    (hY : ∀ x ∈ Y, F x ≠ 0 → ∀ y ∉ Y, c * S.spacing (j x) ≤ dist x y) (x y : X) :
    S.spacing h ^ (2 + D) * ‖Y.indicator F x - Y.indicator F y‖ ≤
      2 * c ^ (-D) * S.L ^ 8 * K * dist x y ^ D := by
  -- Across the cut use the inside layer for both values, including the zero outside.
  have hcross {x y : X} (hx : x ∈ Y) (hy : y ∉ Y) :
      S.spacing h ^ (2 + D) * ‖Y.indicator F x - Y.indicator F y‖ ≤
        2 * c ^ (-D) * S.L ^ 8 * K * dist x y ^ D := by
    rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hy]
    refine S.rpow_spacing_mul_norm_sub_le_of_layer_decay (j := j x) hA hD hD' hK hc hc'
      dist_nonneg (hF x hx) ?_ ?_
    · rw [norm_zero, mul_zero]
      positivity
    · rw [max_self]
      intro hnear
      have hzero : F x = 0 := by_contra fun hn ↦ hnear.not_ge (hY x hx hn y hy)
      rw [hzero, sub_zero, norm_zero, mul_zero]
      positivity
  by_cases hx : x ∈ Y <;> by_cases hy : y ∈ Y
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    refine S.rpow_spacing_mul_norm_sub_le_of_layer_decay hA hD hD' hK hc hc' dist_nonneg
      (hF x hx) (hF y hy) ?_
    rcases max_choice (j x) (j y) with hm | hm <;> rw [hm]
    · exact fun hnear ↦ hloc x hx y hy hnear.le
    · rw [norm_sub_rev, dist_comm]
      exact fun hnear ↦ hloc y hy x hx hnear.le
  · exact hcross hx hy
  · rw [norm_sub_rev, dist_comm]
    exact hcross hy hx
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hy, sub_zero, norm_zero, mul_zero]
    positivity

end Scales

end CoreLean.WilsonLoop
