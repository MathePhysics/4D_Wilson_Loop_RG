module

public import CoreLean.Differences
public import CoreLean.LatticePaths
public import CoreLean.WilsonLoop.Core.Scales
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import CoreLean.SupportContinuation
import CoreLean.WilsonLoop.Proof.CutVariationDecay

/-!
# Extending a field by zero through the cut — covariant differences and their transported modulus

In the proof after Supplement `eq:cut-variation` the field `A` of a change of the data at the cut is
extended by zero through the cut. The quantity needed afterwards is the covariant difference of the
extension, which is the extension of the covariant difference if the translated value vanishes on
the bonds that cross the boundary. The bounds of `eq:cut-variation` on the layers then give the
bounds of the field and of the transported differences of its derivative in the one unit `a_h`.

## Main statements

* `Dfw_indicator_of_crossing_zero`: the forward difference of the extension by zero.
* `Scales.spacing_mul_norm_le_of_layer_decay`: the supremum of the field in the unit `a_h`.
* `Scales.norm_Dfw_indicator_sub_Ad_le`: the difference of the derivative of the extension at two
  sites, transported by a unitary matrix, in the unit `a_h`.

## Implementation notes

The last statement is about one pair of sites with a given transport `T` and a given number `d` in
the place of their distance. No property of a path between the sites is used.

## References

Supplement `eq:cut-variation`; Core `def:differences`, `eq:forward-difference`,
`def:minimal-sequence`, `lem:inner-regular`, `lem:second-pair-frame`.
-/

public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open LatticePaths

variable {N n : ℕ}

local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The forward difference of an extension by zero** (Core `eq:forward-difference`, for the
extension through the cut after Supplement `eq:cut-variation`): if the bond from `x` to `x + e_μ`
does not cross the boundary of `Y`, or `f` vanishes at `x + e_μ`, then `D_{U,μ}` of the extension by
zero of `f` from `Y` is at `x` the extension by zero of `D_{U,μ} f`. The condition is on the
translated site in both directions of crossing. -/
theorem Dfw_indicator_of_crossing_zero (a : ℂ) (U : Config N n) (μ : Fin 4) (f : Form0 N n)
    (Y : Set (Site n)) (x : Site n)
    (hc : ¬ (x ∈ Y ↔ x + unit n μ ∈ Y) → f (x + unit n μ) = 0) :
    Dfw a U μ (Y.indicator f) x = Y.indicator (Dfw a U μ f) x := by
  have hAd : Ad (U μ x) 0 = 0 := by simp [Ad]
  by_cases hx : x ∈ Y <;> by_cases hy : x + unit n μ ∈ Y
  · simp [Dfw, hx, hy]
  · simp [Dfw, hx, hy, hc (by simp [hx, hy])]
  · simp [Dfw, hx, hy, hc (by simp [hx, hy]), hAd]
  · simp [Dfw, hx, hy, hAd]

namespace Scales

variable (S : Scales) {A D K : ℝ}

/-- **The field in the unit `a_h`** (Supplement `eq:cut-variation`): a vector `v` on the layer `j`
with `a_j ‖v‖ ≤ K e^{-A (h - j - 2)₊}`, `A ≥ 4 log L`, satisfies
`a_h ‖v‖ ≤ K L⁸ (a_j / a_h)^{1 + D}`, for `0 ≤ D ≤ 2`. The bound on the layer is assumed here
(expected from the first inequality of `eq:cut-variation`). -/
theorem spacing_mul_norm_le_of_layer_decay {j h : ℕ} {E : Type*} [SeminormedAddCommGroup E] {v : E}
    (hA : 4 * Real.log S.L ≤ A) (hD : 0 ≤ D) (hD' : D ≤ 2) (hK : 0 ≤ K)
    (hv : S.spacing j * ‖v‖ ≤ K * Real.exp (-(A * (h - j - 2 : ℕ)))) :
    S.spacing h * ‖v‖ ≤ K * S.L ^ 8 * (S.spacing j / S.spacing h) ^ (1 + D) := by
  have hj := S.spacing_pos j
  have hh := S.spacing_pos h
  -- the bound of the derivative, for the number `‖v‖ / a_j`
  have h₁ := S.sq_spacing_mul_norm_le_of_layer_decay hA hD hD' hK (v := ‖v‖ / S.spacing j) (by
    rw [Real.norm_of_nonneg (by positivity)]
    exact (by field_simp : _ = S.spacing j * ‖v‖).trans_le hv)
  rw [Real.norm_of_nonneg (by positivity)] at h₁
  rw [Real.rpow_add (div_pos hj hh), Real.rpow_one]
  calc S.spacing h * ‖v‖ =
        S.spacing h ^ 2 * (‖v‖ / S.spacing j) * (S.spacing j / S.spacing h) := by field_simp
    _ ≤ K * S.L ^ 8 * (S.spacing j / S.spacing h) ^ D * (S.spacing j / S.spacing h) := by gcongr
    _ = _ := by ring

/-- **The derivative of the extended field has the `D` modulus in the unit `a_h`** (Supplement
`eq:cut-variation` and the extension by zero through the cut), for one pair of sites `x`, `y`, a
unitary transport `T` and a number `d ≥ 0`, in the source the distance of the sites. The left side
uses the covariant difference of the extension by zero of `f` from `Y`. For `A ≥ 4 log L` and
`0 ≤ D ≤ 2`, the following bounds are assumed here, with `j z` the layer of the site `z`.

* `hcross` requires `f` to vanish at the translated site of each crossing bond starting at `x`
  or `y` (expected from the identity strips of Core `lem:inner-regular` and
  `lem:second-pair-frame`).
* `hsup` bounds the derivative at each site in `Y`. For two sites in `Y` with `d` at most `c`
  times the larger spacing, `hloc` bounds the transported difference with both the spacing and
  the decay of the larger layer `max (j x) (j y)` (expected from the first inequality of
  `eq:cut-variation`, with `K` in the place of `C Δ`).
* `hsep` requires `d` to be at least `c` times the spacing at a site in `Y` with nonzero derivative
  if the other site lies outside `Y` (expected from Core `def:minimal-sequence`).

In the source `c` is the smaller of `1/4` and the constant of the distance to the surface. -/
theorem norm_Dfw_indicator_sub_Ad_le {c d : ℝ} {h : ℕ}
    (hA : 4 * Real.log S.L ≤ A) (hD : 0 ≤ D) (hD' : D ≤ 2)
    (hK : 0 ≤ K) (hc : 0 < c) (hc' : c ≤ 1) (hd : 0 ≤ d)
    (a : ℂ) (U : Config N n) (μ : Fin 4) (f : Form0 N n) (Y : Set (Site n))
    (j : Site n → ℕ) (x y : Site n) {T : GLN} (hT : IsU T)
    (hcross : ∀ z ∈ ({x, y} : Set (Site n)),
      ¬ (z ∈ Y ↔ z + unit n μ ∈ Y) → f (z + unit n μ) = 0)
    (hsup : ∀ z ∈ ({x, y} : Set (Site n)), z ∈ Y →
      S.spacing (j z) ^ 2 * ‖Dfw a U μ f z‖ ≤ K * Real.exp (-(A * (h - j z - 2 : ℕ))))
    (hsep : ∀ z ∈ ({x, y} : Set (Site n)), z ∈ Y → Dfw a U μ f z ≠ 0 →
      (x ∉ Y ∨ y ∉ Y) → c * S.spacing (j z) ≤ d)
    (hloc : x ∈ Y → y ∈ Y → d ≤ c * S.spacing (max (j x) (j y)) →
      S.spacing (max (j x) (j y)) ^ (2 + D) * ‖Dfw a U μ f x - Ad T (Dfw a U μ f y)‖ ≤
        K * Real.exp (-(A * (h - max (j x) (j y) - 2 : ℕ))) * d ^ D) :
    S.spacing h ^ (2 + D) *
      ‖Dfw a U μ (Y.indicator f) x - Ad T (Dfw a U μ (Y.indicator f) y)‖ ≤
        2 * c ^ (-D) * S.L ^ 8 * K * d ^ D := by
  have hxm : x ∈ ({x, y} : Set (Site n)) := Set.mem_insert x _
  have hym : y ∈ ({x, y} : Set (Site n)) := Set.mem_insert_of_mem x rfl
  rw [Dfw_indicator_of_crossing_zero a U μ f Y x (hcross x hxm),
    Dfw_indicator_of_crossing_zero a U μ f Y y (hcross y hym)]
  classical
  set F := Dfw a U μ f
  -- Use the inside layer for both sites of a pair across the cut.
  let layer (z w : Site n) := if z ∈ Y then j z else j w
  have hval (z w : Site n) (hz : z ∈ ({x, y} : Set (Site n))) :
      S.spacing (layer z w) ^ 2 * ‖Y.indicator F z‖ ≤
        K * Real.exp (-(A * (h - layer z w - 2 : ℕ))) := by
    by_cases hzY : z ∈ Y
    · simpa only [layer, ite_eq_left hzY, Set.indicator_of_mem hzY] using hsup z hz hzY
    · rw [Set.indicator_of_notMem hzY, norm_zero, mul_zero]
      positivity
  refine S.rpow_spacing_mul_norm_sub_le_of_layer_decay (j := layer y x) hA hD hD' hK hc hc' hd
    (hval x y hxm) ?_ ?_
  · rw [SupportCont.opNorm_Ad_unitary hT]
    exact hval y x hym
  intro hnear
  by_cases hxy : x ∈ Y ∧ y ∈ Y
  · obtain ⟨hx, hy⟩ := hxy
    simp only [layer, ite_eq_left hx, ite_eq_left hy, Set.indicator_of_mem hx,
      Set.indicator_of_mem hy] at hnear ⊢
    exact hloc hx hy hnear.le
  -- On a close pair across the cut the inside derivative must vanish as well.
  have hzero {z w : Site n} (hz : z ∈ ({x, y} : Set (Site n))) (hzw : ¬ (z ∈ Y ∧ w ∈ Y))
      (hlt : d < c * S.spacing (max (layer z w) (layer w z))) : Y.indicator F z = 0 := by
    by_cases hzY : z ∈ Y
    · have hw : w ∉ Y := fun hw ↦ hzw ⟨hzY, hw⟩
      simp only [layer, ite_eq_left hzY, ite_eq_right hw, max_self] at hlt
      rw [Set.indicator_of_mem hzY]
      exact by_contra fun hn ↦ hlt.not_ge (hsep z hz hzY hn (not_and_or.1 hxy))
    · exact Set.indicator_of_notMem hzY F
  have hx := hzero hxm hxy hnear
  rw [max_comm] at hnear
  have hy := hzero hym (mt And.symm hxy) hnear
  rw [hx, hy, show Ad T 0 = 0 by simp [Ad], sub_zero, norm_zero, mul_zero]
  positivity

end Scales

end CoreLean.WilsonLoop
