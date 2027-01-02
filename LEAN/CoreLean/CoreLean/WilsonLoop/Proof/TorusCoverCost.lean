module

public import CoreLean.WilsonLoop.Proof.EmbeddingCost
public import CoreLean.WilsonLoop.Proof.TorusCondition
public import CoreLean.WilsonLoop.Proof.TubeSettingCover
public import CoreLean.WilsonLoop.Proof.TubeSmallness

/-!
# The cost of a wide cluster along the covers of a torus

[WL] `prop:torus-consistency` compares the weights of a cluster on a torus `T` and on its covers
`L^m T`. The clusters which fail the diameter test are estimated by their weight, which is at least
`c^Z ι_{T,k+1}` with `c^Z = ν / (512 M)`. Along the covers the margin, and with it this cost, grows
by the factor `L^m`. The series of the differences of consecutive tori is summed with
`c^Z ι_{T,k+1} ≥ 1`. For a tube setting which admits its step, this file proves the growth of the
margin, `c^Z ι_{T,j} ≥ 1`, and the lower bound of a weight which dominates the diameter of its set.

## Main statements

* `ParameterConstants.TubeSetting.torusMargin_cover`: the margin of the `m`-th cover is
  `L^m ι_{T,j}`.
* `ParameterConstants.TubeSetting.Admits.one_le_torus_cost`: `1 ≤ (ν / (512 M)) ι_{T,j}` if
  `log ĝ_j⁻² ≥ 512 / ν`, a condition on the coupling of the step `j` alone.
* `ParameterConstants.TubeSetting.eventually_one_le_torus_cost`: the same at every step, for
  small `γ`.
* `ParameterConstants.TubeSetting.Admits.cover_cost_le_of_dependence_diam`: a set on the `n`-th
  cover which fails the diameter test of the `m`-th cover costs at least
  `(ν / (512 M)) ι_{T,k+1} L^m`.

## Implementation notes

In the comparison of the covers `m` and `m + 1` the diameter test is that of the smaller torus, on
both sides. A set on the cover `m + 1` which fails it can still embed in the cover `m + 1`. So the
cost has two indices, `m` for the margin and `n` for the torus of the set; the cases of the
comparison are `n = m` and `n = m + 1`, and no relation between them is needed.

The bound of the diameter of the set by its weight is a hypothesis (expected from [WL]
`eq:network-diameter`). Diameters are in fine units, so that a length in units of the scale `k`
carries the factor `L^k`.

## References

[WL] `eq:torus-margin`, `eq:dependence-range`, `lem:torus-condition`, `eq:torus-margin-bound`,
`eq:network-diameter`, `prop:torus-consistency`.
-/

public section

open Filter

namespace CoreLean.WilsonLoop

open Blocks

namespace ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- **The margin of the cover `L^m T` is `L^m ι_{T,j}`** ([WL] `eq:torus-margin`, as used in the
proof of `prop:torus-consistency`(ii)), at the scales `j ≤ m_T + k` of the smaller torus. -/
theorem torusMargin_cover (S : PC.TubeSetting) (m : ℕ) {j : ℕ} (hj : j ≤ S.mT + S.k) :
    (S.cover m).cubeSystem.torusMargin j = S.cubeSystem.torusMargin j * (L : ℝ) ^ m := by
  rw [Scales.torusMargin, Scales.torusMargin, S.cellNum_cover m hj, Nat.cast_mul, Nat.cast_pow]
  ring

/-- The numerical dependence range of [WL] `eq:dependence-range` is the same on all covers: it is
formed from the block sizes and the cube sizes, not from the torus. -/
@[simp]
theorem cubeSystem_cover_dependenceRange (S : PC.TubeSetting) (m j : ℕ) :
    (S.cover m).cubeSystem.dependenceRange j = S.cubeSystem.dependenceRange j := by
  simp only [CubeSystem.dependenceRange, CubeSystem.R, cubeSystem_L, cubeSystem_cover_M,
    cubeSystem_cover_eR]

/-- **`c^Z ι_{T,j} ≥ 1`** with `c^Z = ν / (512 M)` ([WL] `prop:torus-consistency`, proof of (ii),
from `eq:torus-margin-bound`), on a torus which admits the step, at every step `j ≤ k` whose
reference coupling satisfies `log ĝ_j⁻² ≥ 512 / ν`. Only the coupling of the step `j` enters. -/
theorem Admits.one_le_torus_cost (hS : S.Admits) (hL : 192 ≤ L)
    {ν : ℝ} (hν : 0 < ν) {j : ℕ} (hj : j ≤ S.k)
    (hr : 512 / ν ≤ Real.log (S.ref j ^ (-2 : ℤ))) :
    1 ≤ ν / (512 * S.cubeSystem.M) * S.cubeSystem.torusMargin j := by
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hM : (0 : ℝ) < S.cubeSystem.M := by
    exact_mod_cast pow_pos S.cubeSystem.L_pos S.cubeSystem.eM
  have hR : 512 ≤ ν * S.cubeSystem.R j := (div_le_iff₀' hν).1 (hr.trans (S.log_ref_le_R j))
  have hmargin : S.cubeSystem.M * S.cubeSystem.R j ≤ S.cubeSystem.torusMargin j := by
    refine le_trans ?_ (hS.sixteen_mul_dependenceRangeBound_le_torusMargin hL hj)
    rw [CubeSystem.dependenceRangeBound, cubeSystem_L]
    calc (S.cubeSystem.M * S.cubeSystem.R j : ℝ)
        ≤ 96 * (L : ℝ) ^ 3 * (S.cubeSystem.M * S.cubeSystem.R j) :=
          le_mul_of_one_le_left (by positivity) (by linarith [one_le_pow₀ (n := 3) hL₁])
      _ = _ := by ring
  rw [div_mul_eq_mul_div, one_le_div (by positivity)]
  calc 512 * (S.cubeSystem.M : ℝ) ≤ ν * S.cubeSystem.R j * S.cubeSystem.M := by gcongr
    _ = ν * (S.cubeSystem.M * S.cubeSystem.R j) := by ring
    _ ≤ ν * S.cubeSystem.torusMargin j := by gcongr

/-- **`c^Z ι_{T,j} ≥ 1` at every step of every admitting torus, for small `γ`**
([WL] `prop:torus-consistency`, proof of (ii)). The bound on `γ` depends on `ν` only. -/
theorem eventually_one_le_torus_cost {ν : ℝ} (hν : 0 < ν) :
    ParameterConstants.EventuallyForallTubeSettings fun {L} _ S ↦
      192 ≤ L → S.Admits → ∀ j ≤ S.k, 1 ≤ ν / (512 * S.cubeSystem.M) *
        S.cubeSystem.torusMargin j :=
  (eventually_forall_log_ref (eventually_ge_atTop (512 / ν))).mono
    fun _ _ h hL hS j hj ↦ hS.one_le_torus_cost hL hν hj (h j)

/-- **The cost of a wide set along the covers** ([WL] `prop:torus-consistency`, "The other
clusters"). Let `T` admit its step and let `X` be a set on the `n`-th cover of `T`. If the
dependence set of `X` has diameter at least a quarter of the margin of the `m`-th cover, then a
weight `D` which dominates the diameter of `X` is at least `c^Z ι_{T,k+1} L^m`, with
`c^Z = ν / (512 M)`. For `n = m + 1` the set may embed in its own torus. The bound `hD` is assumed
here (expected from [WL] `eq:network-diameter`). -/
theorem Admits.cover_cost_le_of_dependence_diam (hS : S.Admits) (hL : 192 ≤ L)
    {k : ℕ} (hk : k + 1 ≤ S.k) (m n : ℕ) {ν D : ℝ} (hν : 0 ≤ ν)
    {X : Finset (Site (S.cover n).cubeSystem.size)}
    (hX : L * (S.cover m).cubeSystem.torusMargin (k + 1) * (L : ℝ) ^ k / 4 ≤
      dinfDiam ((S.cover n).cubeSystem.dependenceSet k X))
    (hD : ν * dinfDiam X ≤ 64 * (S.cubeSystem.M : ℝ) * L * (L : ℝ) ^ k * D) :
    ν / (512 * S.cubeSystem.M) * S.cubeSystem.torusMargin (k + 1) * (L : ℝ) ^ m ≤ D := by
  have hcost := CubeSystem.torus_cost_le_of_dependence_diam (C := (S.cover n).cubeSystem) (k := k)
    (X := X) (I := (S.cover m).cubeSystem.torusMargin (k + 1)) (D := D) hν
  rw [cubeSystem_L, cubeSystem_cover_M, cubeSystem_cover_dependenceRange] at hcost
  rw [mul_assoc, ← S.torusMargin_cover m (by omega)]
  refine hcost ?_ hX hD
  -- The numerical dependence range is the same on all covers; use the condition on the `m`-th.
  have hL₁ : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have hrange := (hS.cover m).sixteen_mul_dependenceRange_le_torusMargin hL (Nat.le_of_succ_le hk)
  rw [CubeSystem.TorusCondition, cubeSystem_L, cubeSystem_cover_dependenceRange,
    ← Scales.L_mul_torusMargin_succ _ (by rw [cubeSystem_mT, cubeSystem_k, cover_k]; omega),
    cubeSystem_L, mul_right_comm] at hrange
  exact (le_mul_of_one_le_right
    (mul_nonneg (by norm_num) (S.cubeSystem.dependenceRange_nonneg k)) hL₁).trans hrange

end ParameterConstants.TubeSetting

end CoreLean.WilsonLoop
