module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The volume of a small ball of an inner product space

Mathlib has the volume of a ball of a finite-dimensional inner product space in terms of the Gamma
function.  For bounds which do not depend on the dimension it is simpler to compare the ball with a
cube: the ball of the radius `1/2` lies in a cube of the side one.

## Main statements

* `InnerProductSpace.volume_ball_le_one`: the volume of a ball of a radius of at most `1/2` is at
  most one, in every dimension.

## Implementation notes

A Mathlib candidate, for `Mathlib/MeasureTheory/Measure/Lebesgue/VolumeOfBalls.lean`.
-/

@[expose] public section

open MeasureTheory

namespace InnerProductSpace

/-- **A ball of a radius of at most `1/2` has at most the volume one**, in every dimension: it lies
in the cube of the side one with the same centre, in the coordinates of an orthonormal basis. -/
theorem volume_ball_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (x : E) {r : ℝ} (hr : r ≤ 1 / 2) :
    volume (Metric.ball x r) ≤ 1 := by
  have hb := (stdOrthonormalBasis ℝ E).measurePreserving_measurableEquiv
  set b := stdOrthonormalBasis ℝ E
  have hsub : Metric.ball x r ⊆ b.measurableEquiv ⁻¹'
      (WithLp.ofLp ⁻¹' Set.univ.pi fun i ↦ Set.Icc (b.repr x i - 1 / 2) (b.repr x i + 1 / 2)) := by
    intro y hy i _
    have h : |b.repr y i - b.repr x i| < r := by
      refine lt_of_le_of_lt ?_ (mem_ball_iff_norm.1 hy)
      rw [← b.repr.norm_map, map_sub]
      exact PiLp.norm_apply_le (b.repr y - b.repr x) i
    have h := abs_lt.1 h
    change b.repr y i ∈ _
    constructor <;> linarith
  have hs : MeasurableSet
      (Set.univ.pi fun i ↦ Set.Icc (b.repr x i - 1 / 2) (b.repr x i + 1 / 2)) :=
    .univ_pi fun _ ↦ measurableSet_Icc
  refine (measure_mono hsub).trans ?_
  rw [hb.measure_preimage_equiv, (PiLp.volume_preserving_ofLp _).measure_preimage
    hs.nullMeasurableSet, volume_pi_pi]
  refine (Finset.prod_congr rfl fun i _ ↦ ?_).trans_le Finset.prod_const_one.le
  rw [Real.volume_Icc, ← ENNReal.ofReal_one]
  congr 1
  ring

end InnerProductSpace
