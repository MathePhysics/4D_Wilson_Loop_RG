module

public import CoreLean.WilsonLoop.GaugeGroup.Logarithm

/-!
# The logarithm on the ball of radius `r_G`

## Main statements

* `CoreLean.GaugeGroup.IsLogRadius.exists_lipschitzOnWith_logM`: the logarithm is Lipschitz on the
  ball `‖W - 1‖ ≤ r_G`.
* `CoreLean.GaugeGroup.IsLogRadius.isSelfAdjoint_smul_logM`: `(1/i) log W` is self-adjoint for `W`
  in `G` and in this ball.

## Implementation notes

* Upstream's `CoreLean.RelativeAverage.LogM_lip` is the Lipschitz bound with the constant `12` on
  the ball of radius `1/2`.  The number `r_G` of `lem:logarithm`(ii) is any number below `1` with
  the property of the lemma, and the ball `‖W - 1‖ ≤ r_G` occurs in the definition of the average
  (`eq:average`), so that the smaller ball does not suffice.  The constant here depends on `r_G`.

## References

* Core (`BALABAN_CORE.tex`), `lem:logarithm`.
-/

@[expose] public section

open Matrix Metric

open scoped Matrix.Norms.L2Operator

namespace CoreLean.GaugeGroup.IsLogRadius

variable {N : ℕ} {G : GaugeGroup N} {r : ℝ}

/-- **The logarithm is Lipschitz on the ball `‖W - 1‖ ≤ r_G`**, `r_G < 1` (Core `lem:logarithm`(i):
the series is analytic for `‖W - 1‖ < 1`). -/
theorem exists_lipschitzOnWith_logM (hr : G.IsLogRadius r) :
    ∃ K, LipschitzOnWith K (LogM (N := N)) (closedBall 1 r) := by
  refine ContDiffOn.exists_lipschitzOnWith (n := 1) ?_ one_ne_zero (convex_closedBall _ _)
    (isCompact_closedBall _ _)
  intro W hW
  have hW' : ‖W - 1‖ < 1 := (mem_closedBall_iff_norm.1 hW).trans_lt hr.lt_one
  exact ((analyticOnNhd_LogM W hW').restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt

/-- `(1/i) log W` is self-adjoint for `W ∈ G` with `‖W - 1‖ ≤ r_G` (`lem:logarithm`(ii)). -/
theorem isSelfAdjoint_smul_logM (hr : G.IsLogRadius r) {W : (Matrix (Fin N) (Fin N) ℂ)ˣ}
    (hW : W ∈ G.carrier) (hW₁ : ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r) :
    IsSelfAdjoint ((1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ)) :=
  (hr.smul_logM_mem_lie hW hW₁).1

end CoreLean.GaugeGroup.IsLogRadius
