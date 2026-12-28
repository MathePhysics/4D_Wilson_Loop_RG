module

public import CoreLean.WilsonLoop.Core.GaugeFixingWeight

/-!
# The Haar measure of a ball of gauge fields

The set of the gauge fields `V` on a lattice with `m` sites per side with `‖V(b) - 1‖ < r` on every
bond `b` has Haar measure at least `(c r^d)^{4 m⁴}`, with `d = dim 𝔤` and a constant `c > 0` of the
group.  [WL] uses it for the lower bound of the term `ℓ₀`
(`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`, `eq:trivial-term-lower`: "the Haar
measure of the ball of radius `r ≤ 1` about `1` in `G` is at least `(c_G r)^{dim G}`").

## Main statements

* `exists_mul_pow_le_haar_gaugeBall`: the ball in the group.
* `haarField_forall_mem_gaugeBall`: the measure of the ball of fields is the power `4 m⁴` of that of
  the ball in the group.
* `exists_pow_le_haarField_gaugeBall`: the ball of fields.

## Implementation notes

* The bound in the group is `c r^d`, not `(c r)^d`: for a finite group, `d = 0`, the ball has the
  measure `1 / #G` for `r` small.

## References

* [WL] `eq:trivial-term-lower`; Core `lem:gauge-fixing-weight`(i).
-/

@[expose] public section

noncomputable section

open MeasureTheory

open scoped Matrix.Norms.L2Operator

namespace CoreLean

namespace WilsonLoop

open GaugeGroup LieSpace

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] (hG : G.LieInput)

/-- **The Haar measure of the ball `{‖v - 1‖ < r}` of the group** is at least `c r^d` for
`0 < r ≤ 1`, with `d = dim 𝔤` and a constant `c ∈ (0, 1]` of the group ([WL]
`eq:trivial-term-lower`). -/
theorem exists_mul_pow_le_haar_gaugeBall [NeZero N] :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c * r ^ Module.finrank ℝ (LieSpace hG)) ≤ haar G (gaugeBall G r) := by
  obtain ⟨ρ, hρ⟩ := exists_isHaarDensityRadius hG
  have hσ₀ := haarDensityZero_pos hG
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  set d := Module.finrank ℝ (LieSpace hG)
  set ω := (volume (Metric.ball (0 : LieSpace hG) 1)).toReal
  have hω : 0 < ω := ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne
  have hρ₀ : 0 < min ρ 1 := lt_min hρ.pos one_pos
  set c := haarDensityZero hG / 2 * ((min ρ 1 / Real.sqrt N) ^ d * ω)
  have hc : 0 < c := by positivity
  refine ⟨min c 1, lt_min hc one_pos, min_le_right _ _, fun r hr hr₁ ↦ ?_⟩
  have ht : 0 < min ρ 1 * r := mul_pos hρ₀ hr
  have htρ : min ρ 1 * r ≤ ρ := (mul_le_of_le_one_right hρ₀.le hr₁).trans (min_le_left _ _)
  have htr : min ρ 1 * r ≤ r := mul_le_of_le_one_left hr.le (min_le_right _ _)
  have hSr (X) (hX : X ∈ opBall hG (min ρ 1 * r)) : ‖LieSpace.val X‖ ≤ ρ := hX.le.trans htρ
  calc ENNReal.ofReal (min c 1 * r ^ d) ≤ ENNReal.ofReal (c * r ^ d) := by
        gcongr
        exact min_le_left _ _
    _ = ENNReal.ofReal (haarDensityZero hG / 2) *
          (ENNReal.ofReal ((min ρ 1 * r / Real.sqrt N) ^ d) *
            volume (Metric.ball (0 : LieSpace hG) 1)) := by
        rw [← ENNReal.ofReal_toReal (measure_ball_lt_top (μ := volume)
          (x := (0 : LieSpace hG)) (r := 1)).ne, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        simp only [c, ω, div_pow, mul_pow]
        ring
    _ ≤ ENNReal.ofReal (haarDensityZero hG / 2) * volume (opBall hG (min ρ 1 * r)) := by
        gcongr
        exact le_volume_opBall ht
    _ ≤ haar G (expChart '' opBall hG (min ρ 1 * r)) :=
        le_haar_image_expChart measurableSet_opBall (fun X hX ↦ hρ.mem_chartBall (hSr X hX))
          fun X hX ↦ hρ.half_le X (hSr X hX)
    _ ≤ haar G (gaugeBall G r) := measure_mono ((image_expChart_subset_gaugeBall _).trans
        fun _ hv ↦ (mem_gaugeBall.1 hv).trans_le htr)

omit [CompactSpace G.carrier] in
/-- The ball of the fields is the product of the balls of the bonds. -/
theorem setOf_forall_mem_gaugeBall_eq_pi (m : ℕ) (r : ℝ) :
    {V : GField G m | ∀ ν x, V ν x ∈ gaugeBall G r} =
      Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ gaugeBall G r := by
  ext V
  simp [Set.mem_pi]

omit [CompactSpace G.carrier] in
/-- The balls of the fields increase with the radius. -/
theorem setOf_forall_mem_gaugeBall_mono (m : ℕ) {r r' : ℝ} (h : r ≤ r') :
    {V : GField G m | ∀ ν x, V ν x ∈ gaugeBall G r} ⊆ {V | ∀ ν x, V ν x ∈ gaugeBall G r'} :=
  fun _ hV ν x ↦ (mem_gaugeBall.1 (hV ν x)).trans_le h

/-- **The Haar measure of the ball of the fields** is the power `4 m⁴`, the number of the bonds, of
that of the ball in the group. -/
theorem haarField_forall_mem_gaugeBall (m : ℕ) [NeZero m] (r : ℝ) :
    haarField G m {V | ∀ ν x, V ν x ∈ gaugeBall G r} = haar G (gaugeBall G r) ^ (4 * m ^ 4) := by
  rw [setOf_forall_mem_gaugeBall_eq_pi, haarField, Measure.pi_pi]
  simp only [Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_mul, mul_comm (4 : ℕ)]
  simp [Site, ZMod.card]

/-- **The Haar measure of a ball of gauge fields** ([WL] `eq:trivial-term-lower`): the fields on a
lattice with `m` sites per side with `‖V(b) - 1‖ < r` on every bond, `0 < r ≤ 1`, have Haar measure
at least `(c r^d)^{4 m⁴}`, with `d = dim 𝔤` and a constant `c ∈ (0, 1]` of the group. -/
theorem exists_pow_le_haarField_gaugeBall [NeZero N] :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (m : ℕ) [NeZero m] (r : ℝ), 0 < r → r ≤ 1 →
      ENNReal.ofReal ((c * r ^ Module.finrank ℝ (LieSpace hG)) ^ (4 * m ^ 4)) ≤
        haarField G m {V | ∀ ν x, V ν x ∈ gaugeBall G r} := by
  obtain ⟨c, hc, hc₁, h⟩ := exists_mul_pow_le_haar_gaugeBall hG
  refine ⟨c, hc, hc₁, fun m _ r hr hr₁ ↦ ?_⟩
  rw [haarField_forall_mem_gaugeBall, ENNReal.ofReal_pow (by positivity)]
  exact pow_le_pow_left₀ zero_le (h r hr hr₁) _

end WilsonLoop

end CoreLean
