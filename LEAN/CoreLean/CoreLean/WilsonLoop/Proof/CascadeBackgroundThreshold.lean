module

public import CoreLean.WilsonLoop.Proof.ConstructionSystem
import CoreLean.WilsonLoop.Proof.TubeSmallness

/-!
# The background threshold at consecutive scales of a tube

`ParameterConstants.TubeSetting.cascadeBackgroundThreshold_succ_le_two_mul` bounds
`ε̄_{k+1}` by `2 ε̄_k` for `k` below the order of the tube setting.

Write both thresholds of Core `lem:cascade-factor` as coupling thresholds of exponent
`p₀ + r_F + 1`. For this direction of [WL] `eq:tube-two-eight`, the proof of
`lem:tube-thresholds`(ii) only needs the exponent to be nonnegative.
-/

public section

namespace CoreLean.WilsonLoop

variable {L : ℕ}

/-- The background threshold grows by at most a factor of two in one step
(Core `prop:membership-background`, applied to the history thresholds as in
`prop:chain-membership`(i)). -/
theorem ParameterConstants.TubeSetting.cascadeBackgroundThreshold_succ_le_two_mul
    {PC : ParameterConstants L} (S : PC.TubeSetting) {k : ℕ} (hk : k < S.k) :
    PC.admissibleConstants.cascadeBackgroundThreshold L S.ref (k + 1) ≤
      2 * PC.admissibleConstants.cascadeBackgroundThreshold L S.ref k := by
  rw [AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold
        (S.ref_pos (k + 1)) (S.ref_lt_one (k + 1)),
      AdmissibleConstants.cascadeBackgroundThreshold_eq_couplingThreshold
        (S.ref_pos k) (S.ref_lt_one k)]
  exact S.couplingThreshold_ref_succ_le_two_mul
    (mul_nonneg (zero_le_one.trans PC.toPreCouplingConstants.one_le_cascadeCoeff) PC.A₀_pos.le)
    (add_nonneg (add_nonneg PC.p₀_nonneg PC.toPreCouplingConstants.cascadeExponent_pos.le)
      zero_le_one) hk

end CoreLean.WilsonLoop
