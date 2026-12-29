module

public import CoreLean.WilsonLoop.Core.LevelOperators
public import CoreLean.WilsonLoop.Core.MultiscaleBridge

/-!
# The operators of the levels at the trivial configuration

At `U = 1` the averaged configurations are trivial, `M^j(1) = 1`
(`MultiscaleAverages.Mpow_inBall_one`), so the coarse gauge action `D̄_j(1)` of the level `j` is
the gradient of the `𝔤`-valued `0`-forms of `T^{(j)}` at its spacing `a_j = L^j`
(`levelGaugeAction_inBall_one`).  This is the form of `D̄_j(1)` in the setting
`S-eq:linear-setting`: by Core `prop:momentum-space`(i), `Q_k ∂ = ∂¹ Q'_k` at the trivial
configuration, so `D̄` is the gradient `∂¹` of the coarse lattice.  Likewise the step `Q̃_j(1)` is
the compression of `L² Q(1)` (`levelStep_inBall_one`), the straight average
(`MultiscaleAverages.sq_smul_Qstep_one_apply`).

## Main statements

* `levelGaugeAction_inBall_one`: `D̄_j(1)` is the covariant derivative at `U = 1` and at the
  spacing `L^j`.
* `levelStep_inBall_one`: `Q̃_j(1)` is the compression of `L² Q(1)`.

## References

* Supplement `S-eq:linear-setting`, `S-sec:symbols`; Core `prop:momentum-space`(i),
  `def:differences`(i), (v).
-/

@[expose] public section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput)

/-- **At `U = 1` the coarse gauge action of the level `j` is the gradient** of the `𝔤`-valued
`0`-forms of `T^{(j)}`, at its spacing `L^j`, `L = 2h + 1` (Supplement `S-eq:linear-setting`;
Core `prop:momentum-space`(i), `def:differences`(v)): the averaged configuration `M^j(1) = 1` is
trivial (`MultiscaleAverages.Mpow_inBall_one`), for every radius `r` of the averages. -/
theorem levelGaugeAction_inBall_one {h m k j : ℕ} (r : ℝ) (hj : j ≤ k) :
    levelGaugeAction hG h m k (Average.InBall r) Average.logU 1 j =
      covariantDerivative hG (((2 * h + 1 : ℕ) : ℂ) ^ j) 1 := by
  rw [levelGaugeAction, MultiscaleAverages.Mpow_inBall_one hj]

/-- **At `U = 1` the step from the level `j` to the level `j + 1` is the compression of `L² Q(1)`**,
`L = 2h + 1`, the linear part of the relative average at the trivial configuration (Supplement
`S-sec:symbols`; Core `prop:momentum-space`(i)): the averaged configuration `M^j(1) = 1` is
trivial (`MultiscaleAverages.Mpow_inBall_one`), for every radius `r` of the averages. -/
theorem levelStep_inBall_one {h m k j : ℕ} (r : ℝ) (hj : j ≤ k) :
    levelStep hG h m k (Average.InBall r) Average.logU 1 j =
      LieSpace.compressForm1L2 hG
        ((((2 * h + 1 : ℕ) : ℂ) ^ 2 • MultiscaleAverages.Qstep h m k j 1).restrictScalars ℝ) := by
  rw [levelStep, levelStepAt, MultiscaleAverages.Mpow_inBall_one hj]

end CoreLean.WilsonLoop
