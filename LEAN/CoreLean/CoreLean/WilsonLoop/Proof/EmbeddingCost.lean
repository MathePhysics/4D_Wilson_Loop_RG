module

public import CoreLean.WilsonLoop.Proof.TorusEmbedding

/-!
# The cost of a large dependence set

In the comparison of two tori ([WL] `prop:torus-consistency`) the clusters which do not embed in
the smaller torus are estimated by their weight. Their dependence set is wide, hence their network
is wide, by the torus condition, and the weight dominates the diameter of the network. This file
proves the resulting lower bound `(ν / (512 M)) I ≤ D` for a weight `D`, where `I` is a margin in
units of the scale `k + 1`.

## Main statements

* `CubeSystem.torus_cost_le_of_dependence_diam`: the bound for a dependence set of diameter at
  least `L I / 4`, in units of the scale `k`. The margin `I` need not be that of the torus on which
  the set lies, so the bound applies on a cover with the margin of the smaller torus.
* `CubeSystem.torus_cost_le_of_not_embeds`: the bound for a set which does not embed in its own
  torus, with `I = ι_{T,k+1}`.

## Implementation notes

The bound of the diameter by the weight, `ν diam X ≤ 64 M L D` in units of the scale `k`, is a
hypothesis of both statements (expected from [WL] `eq:network-diameter`). Diameters are in fine
units, so that a length in units of the scale `k` carries the factor `L^k`.

A set on a cover can be too wide for the smaller torus and still embed in the cover. The second
statement does not apply to it; the first does, with the smaller margin.

## References

[WL] `eq:torus-margin`, `lem:torus-condition`, `eq:network-diameter`, `prop:torus-consistency`.
-/

public section

namespace CoreLean.WilsonLoop

open Blocks RetainedVariational

namespace CubeSystem

variable {C : CubeSystem} {k : ℕ} {X : Finset (Site C.size)}

/-- **The cost of a wide dependence set** ([WL] `prop:torus-consistency`, "The other clusters").
Let `I` be a margin in units of the scale `k + 1` with `16 R^{(k)}_D ≤ L I`. If the dependence set
of `X` has diameter at least `L I / 4` in units of the scale `k`, then a weight `D` which dominates
the diameter of `X` is at least `(ν / (512 M)) I`. The torus of `X` may be a cover of the one with
the margin `I`. The bound `hD` is assumed here (expected from [WL] `eq:network-diameter`). -/
theorem torus_cost_le_of_dependence_diam {I ν D : ℝ}
    (hν : 0 ≤ ν) (hR : 16 * C.dependenceRange k ≤ C.L * I)
    (hX : C.L * I * (C.L : ℝ) ^ k / 4 ≤ dinfDiam (C.dependenceSet k X))
    (hD : ν * dinfDiam X ≤ 64 * C.M * C.L * (C.L : ℝ) ^ k * D) :
    ν / (512 * C.M) * I ≤ D := by
  have hL : (0 : ℝ) < C.L := by exact_mod_cast C.L_pos
  have hM : (0 : ℝ) < C.M := by exact_mod_cast pow_pos C.L_pos C.eM
  have hRk := mul_le_mul_of_nonneg_right hR (pow_pos hL k).le
  -- The set itself has diameter at least `L I / 8`, in units of the scale `k`.
  have hdiam : C.L * I * (C.L : ℝ) ^ k ≤ 8 * dinfDiam X := by
    linarith [dinfDiam_dependenceSet_le k X]
  have hcost : C.L * (C.L : ℝ) ^ k * (ν * I) ≤ C.L * (C.L : ℝ) ^ k * (512 * C.M * D) := by
    linarith [mul_le_mul_of_nonneg_left hdiam hν]
  rw [div_mul_eq_mul_div, div_le_iff₀' (by positivity)]
  exact le_of_mul_le_mul_left hcost (by positivity)

/-- **The cost of a set which does not embed in its torus** ([WL] `prop:torus-consistency`, "The
other clusters": `a^∘(Γ) ≥ c^Z ι_{T,k+1}` with `c^Z = ν / (512 M)`), under the condition of
[WL] `lem:torus-condition` on the numerical dependence range. The bound `hD` of the diameter of
`X` by the weight `D` is assumed here (expected from [WL] `eq:network-diameter`). -/
theorem torus_cost_le_of_not_embeds (hk : k < C.mT + C.k) (hR : C.TorusCondition k)
    (hX : ¬C.Embeds k X) {ν D : ℝ} (hν : 0 ≤ ν)
    (hD : ν * dinfDiam X ≤ 64 * C.M * C.L * (C.L : ℝ) ^ k * D) :
    ν / (512 * C.M) * C.torusMargin (k + 1) ≤ D := by
  have hL : (0 : ℝ) < (C.L : ℝ) ^ k := pow_pos (by exact_mod_cast C.L_pos) k
  refine torus_cost_le_of_dependence_diam hν ?_ ?_ hD <;> rw [C.L_mul_torusMargin_succ hk]
  · exact le_of_mul_le_mul_right
      (by simpa only [mul_assoc] using sixteen_mul_dependenceRange_mul_pow_le hR) hL
  · exact not_lt.1 hX

end CubeSystem

end CoreLean.WilsonLoop
