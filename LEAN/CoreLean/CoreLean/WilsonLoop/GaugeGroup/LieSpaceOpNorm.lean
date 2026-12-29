module

public import CoreLean.WilsonLoop.GaugeGroup.LieSpace

/-!
# The norm of `𝔤` against the operator norm; the operator-norm balls of `𝔤`

The norm `|X| = (tr X^* X)^{1/2}` of `𝔤` (`LieSpace`, the normalised trace) is at most the operator
norm `‖X‖` (Core, `lem:norms`(i)); with `‖X‖ ≤ √N |X|` (`LieSpace.norm_val_le`) the two norms are
equivalent.  The exponential chart of `lem:logarithm` and `lem:haar-density` is read on the balls
`‖X‖ < r` of the operator norm, which therefore lie between the balls `|X| < r/√N` and `|X| < r` of
`(𝔤, |·|)`, and so does their volume.

## Main definitions

* `CoreLean.GaugeGroup.LieSpace.opBall hG r`: the operator-norm ball `{X ∈ 𝔤 | ‖X‖ < r}`.
* `CoreLean.GaugeGroup.LieSpace.opClosedBall hG r`: the closed operator-norm ball
  `{X ∈ 𝔤 | ‖X‖ ≤ r}`.

## Main statements

* `CoreLean.GaugeGroup.LieSpace.norm_le_norm_val`: `|X| ≤ ‖X‖`.
* `CoreLean.GaugeGroup.LieSpace.opBall_eq_preimage_ball`: `opBall hG r` is the preimage of the
  operator-norm ball of matrices under `val`.
* `CoreLean.GaugeGroup.LieSpace.opBall_subset_ball`,
  `CoreLean.GaugeGroup.LieSpace.ball_div_sqrt_subset_opBall`:
  `{|X| < r/√N} ⊆ {‖X‖ < r} ⊆ {|X| < r}`.
* `CoreLean.GaugeGroup.LieSpace.volume_opBall_le`, `CoreLean.GaugeGroup.LieSpace.le_volume_opBall`:
  `ω_d (r/√N)^d ≤ |{‖X‖ < r}| ≤ ω_d r^d`, `ω_d` the volume of the unit ball of `(𝔤, |·|)` and
  `d = dim 𝔤`.
* `CoreLean.GaugeGroup.LieSpace.isBounded_opClosedBall`,
  `CoreLean.GaugeGroup.LieSpace.volume_opClosedBall_lt_top`: the closed operator-norm balls are
  bounded, of finite volume.

## Implementation notes

This belongs next to `LieSpace.norm_val_le` in `GaugeGroup/LieSpace.lean`; it is in its own file
because that module is imported by most of the tree.  For `N = 0` both norms vanish.

`Metric.ball` on `LieSpace hG` is the ball of `|·|`, not of the operator norm, hence the named set
`opBall`.  The operator-norm ball also appears as the preimage of `Metric.ball 0 r` of upstream's
`RetainedUnit.lieSub hG` under `LieSpace.equivLieSub`
(`LieSpace.preimage_equivLieSub_ball_eq_opBall` in `GaugeGroup/HaarChartVolume.lean`), and the
ball `chartBall hG` of `lem:haar-density` is `opBall hG (log 2)` (`WilsonLoop.chartBall_eq_opBall`).

## References

* Core, `lem:norms`(i), `def:group`(ii), `lem:logarithm`, `lem:haar-density`, the proof of
  `lem:gauge-fixing-weight`(i).
-/

@[expose] public section

open MeasureTheory Metric

open scoped Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.LieSpace

variable {N : ℕ} {G : GaugeGroup N} {hG : G.LieInput}

/-- **`|X| ≤ ‖X‖` on `𝔤`** (Core, `lem:norms`(i)): the norm of the normalised trace is at most the
operator norm (`CoreLean.hs_le_opNorm`). -/
theorem norm_le_norm_val (X : LieSpace hG) : ‖X‖ ≤ ‖val X‖ := by
  rw [norm_eq_hs]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rw [Subsingleton.elim (val X) 0]
    simp [hs, hs2, ntr]
  · exact hs_le_opNorm hN _

/-! ### The operator-norm balls of `𝔤` -/

variable (hG) in
/-- **The operator-norm ball `{X ∈ 𝔤 | ‖X‖ < r}` of `𝔤`** (Core, `lem:logarithm`,
`lem:haar-density`, `lem:gauge-fixing-weight`): the balls of the exponential chart are measured in
the operator norm `‖·‖`, not in the norm `|·|` of `LieSpace hG`.  The ball `chartBall hG` of
`lem:haar-density` is `opBall hG (log 2)` (`WilsonLoop.chartBall_eq_opBall`). -/
def opBall (r : ℝ) : Set (LieSpace hG) := {X | ‖val X‖ < r}

variable {r r' : ℝ}

/-- Membership in the operator-norm ball: `X ∈ opBall hG r ↔ ‖X‖ < r`. -/
@[simp]
theorem mem_opBall {X : LieSpace hG} : X ∈ opBall hG r ↔ ‖val X‖ < r :=
  Iff.rfl

variable (hG r) in
/-- The operator-norm ball of `𝔤` is the preimage under `val : 𝔤 → Mat` of the ball of the
operator norm of matrices. -/
theorem opBall_eq_preimage_ball : opBall hG r = valL ⁻¹' ball (0 : Matrix (Fin N) (Fin N) ℂ) r := by
  ext X
  simp

/-- For `X ∈ opBall hG r'` and `r' ≤ r`, `‖X‖ ≤ r`. -/
theorem norm_val_le_of_mem_opBall {X : LieSpace hG} (h : r' ≤ r) (hX : X ∈ opBall hG r') :
    ‖val X‖ ≤ r :=
  (mem_opBall.1 hX).le.trans h

/-- `0` lies in the operator-norm ball of positive radius. -/
theorem zero_mem_opBall (hr : 0 < r) : 0 ∈ opBall hG r := by
  simpa using hr

/-- The operator-norm ball of positive radius is nonempty. -/
theorem opBall_nonempty (hr : 0 < r) : (opBall hG r).Nonempty :=
  ⟨0, zero_mem_opBall hr⟩

/-- The operator-norm ball is empty if and only if its radius is not positive (as
`Metric.ball_eq_empty`). -/
@[simp]
theorem opBall_eq_empty : opBall hG r = ∅ ↔ r ≤ 0 := by
  refine ⟨fun h ↦ not_lt.1 fun hr ↦ (opBall_nonempty hr).ne_empty h, fun hr ↦ ?_⟩
  exact Set.eq_empty_of_forall_notMem fun _ hX ↦
    (norm_nonneg _).not_gt ((mem_opBall.1 hX).trans_le hr)

/-- The operator-norm balls of `𝔤` increase with the radius (as `Metric.ball_subset_ball`). -/
@[gcongr]
theorem opBall_subset_opBall (h : r ≤ r') : opBall hG r ⊆ opBall hG r' := fun _ hX ↦
  mem_opBall.2 ((mem_opBall.1 hX).trans_le h)

/-- The operator-norm ball `‖X‖ < r` of `𝔤` is open. -/
theorem isOpen_opBall : IsOpen (opBall hG r) :=
  isOpen_lt (continuous_norm.comp continuous_val) continuous_const

/-- The operator-norm ball `‖X‖ < r` of `𝔤` is a Borel set. -/
theorem measurableSet_opBall : MeasurableSet (opBall hG r) :=
  isOpen_opBall.measurableSet

variable (r) in
/-- The operator-norm ball `‖X‖ < r` lies in the ball `|X| < r` of `(𝔤, |·|)` (`|X| ≤ ‖X‖`). -/
theorem opBall_subset_ball : opBall hG r ⊆ ball 0 r := fun X hX ↦
  mem_ball_zero_iff.2 ((norm_le_norm_val X).trans_lt hX)

variable (r) in
/-- The ball `|X| < r/√N` of `(𝔤, |·|)` lies in the operator-norm ball `‖X‖ < r`
(`‖X‖ ≤ √N |X|`), for `N ≥ 1`. -/
theorem ball_div_sqrt_subset_opBall [NeZero N] :
    ball 0 (r / Real.sqrt N) ⊆ opBall hG r := fun X hX ↦ by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  rw [mem_ball_zero_iff, lt_div_iff₀ hN] at hX
  exact (norm_val_le X).trans_lt (by rwa [mul_comm])

/-! ### The volume of the operator-norm balls of `𝔤` -/

variable (r) in
/-- **The volume of the operator-norm ball `‖X‖ < r` of `𝔤` is at most `ω_d r^d`**, `ω_d` the
volume of the unit ball of `(𝔤, |·|)`, `d = dim 𝔤` (Core, the proof of
`lem:gauge-fixing-weight`(i)). -/
theorem volume_opBall_le :
    volume (opBall hG r) ≤
      ENNReal.ofReal (r ^ Module.finrank ℝ (LieSpace hG)) * volume (ball (0 : LieSpace hG) 1) := by
  rcases le_or_gt r 0 with hr | hr
  · simp [opBall_eq_empty.2 hr]
  · rw [← Measure.addHaar_ball_of_pos _ 0 hr]
    exact measure_mono (opBall_subset_ball r)

/-- **The volume of the operator-norm ball `‖X‖ < r` of `𝔤` is at least `ω_d (r/√N)^d`**, `ω_d` the
volume of the unit ball of `(𝔤, |·|)`, `d = dim 𝔤`, for `r > 0` and `N ≥ 1` (Core, the proof of
`lem:gauge-fixing-weight`(i)). -/
theorem le_volume_opBall [NeZero N] (hr : 0 < r) :
    ENNReal.ofReal ((r / Real.sqrt N) ^ Module.finrank ℝ (LieSpace hG)) *
        volume (ball (0 : LieSpace hG) 1) ≤
      volume (opBall hG r) := by
  have hN : 0 < Real.sqrt N := Real.sqrt_pos.2 (Nat.cast_pos.2 (NeZero.pos N))
  rw [← Measure.addHaar_ball_of_pos _ 0 (div_pos hr hN)]
  exact measure_mono (ball_div_sqrt_subset_opBall r)

/-! ### The closed operator-norm balls of `𝔤` -/

variable (hG) in
/-- **The closed operator-norm ball `{X ∈ 𝔤 | ‖X‖ ≤ r}` of `𝔤`** (Core, `lem:stage-coordinates`,
`def:step-operation`): the coordinates of the stages and the outer variables of the steps lie in
balls `g ‖X‖ ≤ a` of the operator norm. -/
def opClosedBall (r : ℝ) : Set (LieSpace hG) := {X | ‖val X‖ ≤ r}

/-- Membership in the closed operator-norm ball: `X ∈ opClosedBall hG r ↔ ‖X‖ ≤ r`. -/
@[simp]
theorem mem_opClosedBall {X : LieSpace hG} : X ∈ opClosedBall hG r ↔ ‖val X‖ ≤ r :=
  Iff.rfl

/-- The closed operator-norm ball `‖X‖ ≤ r` of `𝔤` is closed. -/
theorem isClosed_opClosedBall : IsClosed (opClosedBall hG r) :=
  isClosed_le (continuous_norm.comp continuous_val) continuous_const

/-- The closed operator-norm ball `‖X‖ ≤ r` of `𝔤` is a Borel set. -/
theorem measurableSet_opClosedBall : MeasurableSet (opClosedBall hG r) :=
  isClosed_opClosedBall.measurableSet

variable (r) in
/-- The closed operator-norm ball `‖X‖ ≤ r` lies in the closed ball `|X| ≤ r` of `(𝔤, |·|)`
(`|X| ≤ ‖X‖`). -/
theorem opClosedBall_subset_closedBall : opClosedBall hG r ⊆ closedBall 0 r := fun X hX ↦
  mem_closedBall_zero_iff.2 ((norm_le_norm_val X).trans hX)

variable (r) in
/-- The closed operator-norm ball of `𝔤` is bounded. -/
theorem isBounded_opClosedBall : Bornology.IsBounded (opClosedBall hG r) :=
  isBounded_closedBall.subset (opClosedBall_subset_closedBall r)

variable (r) in
/-- The closed operator-norm ball of `𝔤` has finite volume. -/
theorem volume_opClosedBall_lt_top : volume (opClosedBall hG r) < ⊤ :=
  (isBounded_opClosedBall r).measure_lt_top

end CoreLean.GaugeGroup.LieSpace
