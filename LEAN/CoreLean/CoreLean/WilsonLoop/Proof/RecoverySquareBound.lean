module

public import CoreLean.WilsonLoop.Proof.SquareRemainder

/-!
# The two flat remainders on the squares used to recover the step factor

## Main statement

`LoopFunctional.exists_square_remainder_bound` supplies the bound in
`LoopFunctional.exists_tendsto_squareValue`. The factorisation and the existence of the limit
on each fixed square remain separate inputs.

## Implementation notes

Measure the side `(m + 1) d` and the initial period `p` in units of the preceding step.
The perimeter is four times the side and the corner isolation is half the side. At the new
step both lengths are divided by `L`, and there are still four corners. The margin on the
cover is `L ^ c * p / (4 * L)`. Only the terms involving this margin have to vanish in `c`.

## References

[WL] `eq:flat-remainder`, `eq:r-flat-remainder`, `eq:torus-margin` and the square comparison
before `eq:recover-step`.
-/

public section

open CoreLean Filter
open scoped Topology

namespace CoreLean.WilsonLoop

/-- The two terms involving the margin in [WL] `eq:flat-remainder` and `eq:r-flat-remainder`
tend to zero through nonnegative values on the covers, for each fixed perimeter `P`. -/
private theorem tendsto_square_clearance {L p : ℕ} (hL : 2 ≤ L) (hp : 0 < p)
    {P B H M v w : ℝ} (hP : 0 ≤ P) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hM : 0 < M) (hv : 0 < v) (hw : 0 < w) :
    Tendsto (fun c : ℕ ↦
      B * P * Real.exp (-(v * ((L : ℝ) ^ c * p / (4 * L)))) +
      H * (P / L * Real.exp (-(w * ((L : ℝ) ^ c * p / (4 * L)) / M))))
      atTop (𝓝[≥] 0) := by
  have hpow : Tendsto (fun c : ℕ ↦ (L : ℝ) ^ c) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (show 1 < L from hL))
  have hmargin : Tendsto (fun c : ℕ ↦ (L : ℝ) ^ c * p / (4 * L)) atTop atTop :=
    (hpow.atTop_mul_const (by positivity : (0 : ℝ) < p)).atTop_div_const (by positivity)
  have hflat := Real.tendsto_exp_neg_atTop_nhds_zero.comp (hmargin.const_mul_atTop hv)
  have hR := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((hmargin.const_mul_atTop hw).atTop_div_const hM)
  refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun c ↦ Set.mem_Ici.mpr ?_⟩
  · simpa only [Function.comp_apply, mul_zero, add_zero] using
      (hflat.const_mul (B * P)).add ((hR.const_mul (P / L)).const_mul H)
  · positivity

/-- At any common nonnegative rate `r` below the two side rates, the remaining terms of
[WL] `eq:flat-remainder` and `eq:r-flat-remainder` have a single affine prefactor. -/
private theorem square_side_bound {L d : ℕ} {A H M u w r : ℝ}
    (hA : 0 ≤ A) (hH : 0 ≤ H) (hr : 0 ≤ r)
    (hu : r ≤ u * d) (hw : r ≤ w * d / (2 * L * M)) (m : ℕ) :
    A * (4 * ((m : ℝ) + 1) * d + 4) * Real.exp (-(u * (m + 1) * d)) +
      H * ((4 * ((m : ℝ) + 1) * d / L + 4) * Real.exp (-(w * (m + 1) * d / (2 * L * M)))) ≤
    (4 * d * (A + H / L) * m + (4 * d * (A + H / L) + 4 * (A + H))) *
      Real.exp (-(r * m)) := by
  have decay {a : ℝ} (ha : r ≤ a) :
      Real.exp (-(a * (m + 1))) ≤ Real.exp (-(r * m)) :=
    Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul ha (le_add_of_nonneg_right zero_le_one)
      (Nat.cast_nonneg m) (hr.trans ha)))
  have hflat := decay hu
  have hR := decay hw
  rw [mul_right_comm u] at hflat
  rw [div_mul_eq_mul_div, mul_right_comm w] at hR
  refine (add_le_add (mul_le_mul_of_nonneg_left hflat (by positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hR (by positivity)) hH)).trans_eq ?_
  ring

/-- The square estimate for [WL] `eq:recover-step`. The combined bound `hb` on sufficiently
large squares and their sufficiently large covers is assumed here (expected from
`eq:flat-remainder` and `eq:r-flat-remainder` by the triangle inequality). At step `j`,
`M` includes the factor `Rⱼ`. Take `H = 0` outside an `𝐑`-step.

The rate and the affine prefactor are independent of the square. The clearance error and
the threshold for the covers may depend on `m`. -/
theorem LoopFunctional.exists_square_remainder_bound
    {L d p : ℕ} (hL : 2 ≤ L) (hd : 0 < d) (hp : 0 < p)
    {A B H M u v w : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hH : 0 ≤ H)
    (hM : 0 < M) (hu : 0 < u) (hv : 0 < v) (hw : 0 < w)
    (E : ℕ → ℕ → ℂ)
    (hb : ∀ᶠ m : ℕ in atTop, ∀ᶠ c : ℕ in atTop,
      ‖E m c‖ ≤
        A * (4 * ((m : ℝ) + 1) * d + 4) * Real.exp (-(u * (m + 1) * d)) +
        B * (4 * ((m : ℝ) + 1) * d) * Real.exp (-(v * ((L : ℝ) ^ c * p / (4 * L)))) +
        H * ((4 * ((m : ℝ) + 1) * d / L + 4) *
          Real.exp (-(w * (m + 1) * d / (2 * L * M))) +
          4 * ((m : ℝ) + 1) * d / L * Real.exp (-(w * ((L : ℝ) ^ c * p / (4 * L)) / M)))) :
    ∃ r : ℝ, 0 < r ∧ ∃ U V : ℝ, ∀ᶠ m : ℕ in atTop,
      ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
        ∀ᶠ c in atTop, ‖E m c‖ ≤ (U * (m : ℝ) + V) * Real.exp (-(r * m)) + t c := by
  let r := min (u * d) (w * d / (2 * L * M))
  let U := 4 * d * (A + H / L)
  have hr : 0 < r := by
    have hL' : 0 < L := by omega
    exact lt_min (by positivity) (by positivity)
  refine ⟨r, hr, U, U + 4 * (A + H), ?_⟩
  filter_upwards [hb] with m hm
  have ht := tendsto_square_clearance hL hp (P := 4 * ((m : ℝ) + 1) * d)
    (by positivity) hB hH hM hv hw
  refine ⟨_, ht.mono_right nhdsWithin_le_nhds, ?_⟩
  filter_upwards [hm] with c hc
  apply hc.trans
  rw [mul_add H, add_add_add_comm]
  exact add_le_add (square_side_bound hA hH hr.le (min_le_left _ _) (min_le_right _ _) m)
    le_rfl

end CoreLean.WilsonLoop
