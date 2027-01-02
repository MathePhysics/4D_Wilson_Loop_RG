module

public import CoreLean.WilsonLoop.Proof.SingleLoopObservable
public import CoreLean.WilsonLoop.Proof.ElementaryLoops
import CoreLean.WilsonLoop.Proof.RecoveryRefinement
import CoreLean.WilsonLoop.Proof.RemainderSum

/-!
# The observables of the sampled squares and circuits — [WL] `eq:recover-step`

The recovery of the step factor ([WL] `eq:recover-step`) evaluates conditional words on squares and
on straight winding loops.  On one torus, such a loop given on the lattice of the order `i` is, on
the finer lattice of an order `j ≤ i`, the square whose side is `L^{i-j}` times as long, or the
axis circuit of that lattice.  The two readings have the same observable, as functions of the
fine field.

## Main statements

* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting.loopObservable_axis`: the axis circuits.
* `CoreLean.WilsonLoop.ParameterConstants.TubeSetting.loopObservable_square`: the squares.

## Implementation notes

The bounds which make the finer square or circuit a loop follow from those at the order `i`; they
are part of the conclusions.  The circuits need at least three sites per period already at the
order `i`: nothing is said about a winding loop of two bonds.

## References

* [WL] `eq:ensemble-observable`, `eq:lengths-at-step`, `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N L : ℕ} {G : GaugeGroup N} {PC : ParameterConstants L}

/-- **The axis circuit of the order `j ≤ i` has the observable of the axis circuit of the order
`i`** ([WL] `eq:ensemble-observable` for one loop, read on the two lattices as in
`eq:lengths-at-step`).  These are the straight winding loops of [WL] `eq:recover-step`; the lattice
of the order `i` must have at least three sites per period. -/
theorem loopObservable_axis (S : PC.TubeSetting) (π : Irrep G) (μ : Fin 4) {i j : ℕ}
    (hi : i ≤ S.mT + S.k) (hj : j ≤ i) (h : 3 ≤ S.cubeSystem.cellNum i) :
    ∃ h' : 3 ≤ S.cubeSystem.cellNum j,
      S.loopObservable π (hj.trans hi) (Loop.axis μ _ h') =
        S.ensembleObservable hi (Ensemble.singleLoop (Loop.axis μ _ h) π) := by
  have : NeZero L := ⟨S.cubeSystem.L_pos.ne'⟩
  have e := (S.cellNum_eq_cellNum_mul_pow hj hi).trans (mul_comm ..)
  have hobs := S.loopObservable_refine π hi hj (Loop.axis μ _ h) e.symm
  rw [Loop.refine_axis, Loop.cast_axis] at hobs
  exact ⟨_, hobs⟩

/-- **The square of side `L^{i-j} s` of the order `j ≤ i` has the observable of the square of side
`s` of the order `i`** ([WL] `eq:ensemble-observable` for one loop, `eq:lengths-at-step`).  In
[WL] `eq:recover-step` the sides are `s = m` and `s = m + 1` bonds of the lattice of the order `i`,
that is `m d` and `(m + 1) d` bonds of the order `j` with `d = L^{i-j}`. -/
theorem loopObservable_square (S : PC.TubeSetting) (π : Irrep G) (μ ν : Fin 4) (h : μ ≠ ν)
    {i j s : ℕ} (hi : i ≤ S.mT + S.k) (hj : j ≤ i) (hs : 0 < s)
    (hsn : s < S.cubeSystem.cellNum i) :
    ∃ (hp : 0 < L ^ (i - j) * s) (ht : L ^ (i - j) * s < S.cubeSystem.cellNum j),
      S.loopObservable π (hj.trans hi) (Loop.square μ ν h _ hp ht) =
        S.ensembleObservable hi (Ensemble.singleLoop (Loop.square μ ν h s hs hsn) π) := by
  have : NeZero L := ⟨S.cubeSystem.L_pos.ne'⟩
  have e := (S.cellNum_eq_cellNum_mul_pow hj hi).trans (mul_comm ..)
  have hobs := S.loopObservable_refine π hi hj (Loop.square μ ν h s hs hsn) e.symm
  rw [Loop.refine_square, Loop.cast_square] at hobs
  exact ⟨_, _, hobs⟩

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
