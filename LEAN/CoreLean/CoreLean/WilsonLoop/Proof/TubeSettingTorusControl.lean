module

public import CoreLean.WilsonLoop.Proof.TorusCoverCost
public import CoreLean.WilsonLoop.Proof.WeightedCoverComparison
import CoreLean.WilsonLoop.Proof.CubeSystem

/-!
# Comparison of successive covers at the torus rate

## Main statements

`ParameterConstants.TubeSetting.Admits.controlled_of_weighted_readings` gives the comparison
and the rooted estimate to the limit at rate `c^Z ι_{T_m,k+1}` for `c^Z = ν / (512 M)`.
`torus_cost_le_torusMargin_div` compares this rate with the exponent for embedding clusters.

## Implementation notes

`torus_cost_cover` expresses the rate as `x L^m`. The torus margin bound gives `1 ≤ x` for
a sufficiently small reference coupling. The comparison and the telescoping estimate then
follow from `TorusGasSequence.WeightedReadings` at the rate on each cover.

## References

[WL] `eq:torus-margin`, `eq:torus-margin-bound`, `prop:torus-consistency`(i)–(ii),
`eq:root-bound-pair`, `eq:torus-comparison`, `eq:torus-limit`.
-/

public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- At scale `j` the rate of [WL] `prop:torus-consistency`(ii) on the `m`-th cover is
`c^Z ι_{T_m,j} = (c^Z ι_{T,j}) L^m`, with `c^Z = ν / (512 M)` (`eq:torus-margin`). -/
theorem torus_cost_cover (S : PC.TubeSetting) {j : ℕ} (hj : j ≤ S.mT + S.k) (ν : ℝ) (m : ℕ) :
    ν / (512 * S.cubeSystem.M) * (S.cover m).cubeSystem.torusMargin j =
      ν / (512 * S.cubeSystem.M) * S.cubeSystem.torusMargin j * (L : ℝ) ^ m := by
  rw [S.torusMargin_cover m hj, mul_assoc]

/-- For `ν ≤ 32` the exponent `ι_{T_m,j}/(16 M)` of the pairs dominates the comparison rate
`c^Z ι_{T_m,j}` ([WL] `eq:root-bound-pair`, `eq:torus-comparison`). -/
theorem torus_cost_le_torusMargin_div (S : PC.TubeSetting) {ν : ℝ} (hν : ν ≤ 32) (j m : ℕ) :
    ν / (512 * S.cubeSystem.M) * (S.cover m).cubeSystem.torusMargin j ≤
      (S.cover m).cubeSystem.torusMargin j / (16 * S.cubeSystem.M) := by
  have hM : (0 : ℝ) < S.cubeSystem.M := Nat.cast_pos.2 S.cubeSystem.M_pos
  have hι : 0 ≤ (S.cover m).cubeSystem.torusMargin j := by
    unfold Scales.torusMargin; positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hι hM.le]

/-- **Control on successive covers** ([WL] `prop:torus-consistency`(ii), `eq:torus-limit`).
Assume `TorusGasSequence.WeightedReadings` at rate `c^Z ι_{T_m,k+1}`. The rooted difference
to the limit is bounded by twice the bound for consecutive covers. We derive
`1 ≤ c^Z ι_{T,k+1}` from `eq:torus-margin-bound` and the logarithmic lower bound `hr`,
assumed here for the coupling of step `k + 1`. -/
theorem Admits.controlled_of_weighted_readings (hS : S.Admits) (hL : 192 ≤ L)
    {k : ℕ} (hk : k + 1 ≤ S.k) {ν : ℝ} (hν : 0 < ν)
    (hr : 512 / ν ≤ Real.log (S.ref (k + 1) ^ (-2 : ℤ)))
    {K ι : Type*} {R : TorusGasSequence K ι} {Q Q' : ℕ → ι → Type*}
    {G : ∀ m b, HardCoreGas (Q m b)} {G' : ∀ m b, HardCoreGas (Q' m b)}
    {rooted : ∀ m b, Set (Q m b)} {D : K → ℝ} {C : ℝ}
    (h : R.WeightedReadings G G' rooted D C fun m ↦
      ν / (512 * S.cubeSystem.M) * (S.cover m).cubeSystem.torusMargin (k + 1)) :
    R.Controlled (fun m ↦ 3 * C * Real.exp (-(ν / (512 * S.cubeSystem.M) *
        (S.cover m).cubeSystem.torusMargin (k + 1)))) D C ∧
      ∀ m b, ∑' Γ, (ClusterGas.mk R.positions (R.torusWeight m - R.limitWeight)).rootNorm b Γ ≤
        2 * (3 * C) * Real.exp (-(ν / (512 * S.cubeSystem.M) *
          (S.cover m).cubeSystem.torusMargin (k + 1))) := by
  have hj : k + 1 ≤ S.mT + S.k := by omega
  simp only [S.torus_cost_cover hj ν]
  exact TorusGasSequence.controlled_of_weighted_readings
    (h.ofRateLE fun m ↦ (S.torus_cost_cover hj ν m).ge)
    (hS.one_le_torus_cost hL hν hk hr) (by exact_mod_cast (by omega : 2 ≤ L))

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
