module

public import CoreLean.WilsonLoop.Proof.LevelTubeSetting
public import CoreLean.WilsonLoop.Proof.TorusMargin

/-!
# The torus condition up to the stopping step

## Main statements

* `TubeSetting.Admits.sixteen_mul_dependenceRangeBound_le_torusMargin`
  bounds the quarter period from below at each step up to the last admitted step.
* `TubeSetting.Admits.sixteen_mul_dependenceRange_le_torusMargin` proves
  `CubeSystem.TorusCondition` throughout that same range.
* `TubeSetting.sixteen_mul_dependenceRangeBound_le_torusMargin`
  obtains the bound from the level and stopping conditions.
* `TubeSetting.dependenceRange_le_dependenceRangeBound` sums the widths of all steps.
* `TubeSetting.torus_condition` gives both inequalities of [WL] `eq:torus-condition`, and
  `TubeSetting.sixteen_mul_dependenceRange_le_torusMargin` their composite.

## Implementation notes

The torus is cubic, so its smallest period at scale `j` is `S.cubeSystem.cellNum j`.
As in the margin of the step remainder, we divide in `ℝ`. The stopping identity and the
one-step cube size bound already give `2 L⁴ M R_j ≤ N_j` via `Admits.le_cellNum`. This
makes `192 ≤ L` sufficient. For the second inequality we use the polynomial estimate
of `lem:tube-cubes`(iii) to bound the contribution from each earlier scale. The term
of lag zero in the series is the initial `1` of `eq:dependence-range`.

## References

[WL] `lem:torus-condition`, `eq:torus-margin`, `eq:dependence-range`,
`eq:stopping-identity-index`, `lem:tube-cubes`(ii)–(iii).
-/

@[expose] public section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {L : ℕ} {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- The quarter period dominates `16 L` times the upper bound in [WL] `eq:dependence-range`
on every torus admitting the step ([WL] `lem:torus-condition`, valid already for `L ≥ 192`). -/
theorem Admits.sixteen_mul_dependenceRangeBound_le_torusMargin
    (h : S.Admits) (hL : 192 ≤ L) {j : ℕ} (hj : j ≤ S.k) :
    16 * (L : ℝ) * S.cubeSystem.dependenceRangeBound j ≤ S.cubeSystem.torusMargin j := by
  rw [CubeSystem.dependenceRangeBound, cubeSystem_L, Scales.torusMargin,
    le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  have hperiod : 2 * (L : ℝ) ^ 4 * S.cubeSystem.M * S.cubeSystem.R j ≤
      S.cubeSystem.cellNum j := by exact_mod_cast h.le_cellNum hj
  refine le_trans ?_ hperiod
  calc
    _ = 2 * 192 * (L : ℝ) ^ 3 * S.cubeSystem.M * S.cubeSystem.R j := by ring
    _ ≤ 2 * (L : ℝ) * L ^ 3 * S.cubeSystem.M * S.cubeSystem.R j := by
      gcongr
      exact_mod_cast hL
    _ = _ := by ring

/-- The first inequality of [WL] `lem:torus-condition`. The ensemble enters only through
`IsLevel`, i.e. `m_T + q ≥ 1`. Take the order of the setting to be the stopping step to obtain
the estimate simultaneously for all `j ≤ K'`. -/
theorem sixteen_mul_dependenceRangeBound_le_torusMargin
    (S : PC.TubeSetting) (hL : 192 ≤ L) {q : ℕ} (hq : S.IsLevel q)
    (hk : S.k + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K)
    {j : ℕ} (hj : j ≤ S.k) :
    16 * (L : ℝ) * S.cubeSystem.dependenceRangeBound j ≤ S.cubeSystem.torusMargin j :=
  (S.admits_of_add_stoppingIndex_le hk hq).sixteen_mul_dependenceRangeBound_le_torusMargin hL hj

/-- The grid ratio at lag `m`, including `m = 0` ([WL] `eq:dependence-range`).
For positive lags use `m ^ β₀ ≤ m` in `eq:tube-two-nine`. -/
theorem R_sub_le_mul_R (S : PC.TubeSetting) {j m : ℕ} (hj : j ≤ S.K) (hm : m ≤ j) :
    (S.cubeSystem.R (j - m) : ℝ) ≤ (1 + (L + 1 : ℝ) * m) * S.cubeSystem.R j := by
  rcases m.eq_zero_or_pos with rfl | hm₀
  · simp
  rw [cubeSystem_R, cubeSystem_R, show S.K - (j - m) = S.K - j + m by omega]
  have h := StoppingData.cubeSize_add_le_succ_mul_rpow (D := PC.stoppingDataOf S.tube)
    S.tube.gbar_pos S.gbar_lt_one.le PC.β₀_pos.le PC.toTubeClass.β₀_le_one (S.K - j) hm₀
    (one_le_two.trans (S.two_le_log_upper _)) (S.r_le_mul_log_upper _) (S.b'_mul_le_upper _)
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_self_of_one_le (by exact_mod_cast hm₀) PC.toTubeClass.β₀_le_one) (by positivity)

/-- The first inequality of [WL] `eq:dependence-range`. Each preceding width costs
a factor `L⁻ᵐ` in units of scale `j`. -/
theorem dependenceRange_le_mul_tsum (S : PC.TubeSetting) {j : ℕ} (hj : j ≤ S.K) :
    S.cubeSystem.dependenceRange j ≤
      (2 * (L : ℝ) ^ 2 + 1024) * S.cubeSystem.M * S.cubeSystem.R j *
        ∑' m : ℕ, (1 + (L + 1 : ℝ) * m) * (L : ℝ)⁻¹ ^ m := by
  have hL : (1 : ℝ) < L := by exact_mod_cast PC.stoppingData.one_lt_L
  rw [CubeSystem.dependenceRange, cubeSystem_L, mul_assoc _ (S.cubeSystem.R j : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((hasSum_one_add_mul_mul_inv_pow hL).summable.sum_le_tsum (Finset.range (j + 1))
      (fun _ _ ↦ by positivity)) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun m hm ↦ ?_
  rw [← mul_assoc, mul_comm (S.cubeSystem.R j : ℝ)]
  exact mul_le_mul_of_nonneg_right
    (S.R_sub_le_mul_R hj (Nat.le_of_lt_succ (Finset.mem_range.mp hm))) (by positivity)

/-- The total range is at most `6 L² M R_j` ([WL] `eq:dependence-range`).
This numerical inequality already holds for `L ≥ 36`. -/
theorem dependenceRange_le_dependenceRangeBound (S : PC.TubeSetting) (hL : 36 ≤ L)
    {j : ℕ} (hj : j ≤ S.K) :
    S.cubeSystem.dependenceRange j ≤ S.cubeSystem.dependenceRangeBound j := by
  have h : (36 : ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (1 : ℝ) < L := by linarith
  refine (S.dependenceRange_le_mul_tsum hj).trans ?_
  rw [(hasSum_one_add_mul_mul_inv_pow h₁).tsum_eq, CubeSystem.dependenceRangeBound, cubeSystem_L,
    mul_right_comm _ (S.cubeSystem.R j : ℝ), mul_right_comm _ (S.cubeSystem.M : ℝ)]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
  have : 0 < (L : ℝ) - 1 := sub_pos.mpr h₁
  field_simp
  nlinarith [sq_nonneg ((L : ℝ) - 36)]

/-- The second inequality of [WL] `lem:torus-condition`. It uses only the numerical
dependence-range estimate, independently of the stopping step. -/
theorem sixteen_mul_dependenceRange_le_sixteen_mul_dependenceRangeBound
    (S : PC.TubeSetting) (hL : 36 ≤ L) {j : ℕ} (hj : j ≤ S.K) :
    16 * (L : ℝ) * S.cubeSystem.dependenceRange j ≤
      16 * (L : ℝ) * S.cubeSystem.dependenceRangeBound j :=
  mul_le_mul_of_nonneg_left (S.dependenceRange_le_dependenceRangeBound hL hj) (by positivity)

/-- **The torus condition** ([WL] `lem:torus-condition`, both inequalities).
At every scale up to stopping, `16 L` times the numerical radius of `eq:dependence-range` fits in
a quarter period (`dependenceRange` is a number; containment of dependence sets is not claimed
here). -/
theorem torus_condition (S : PC.TubeSetting) (hL : 192 ≤ L) {q : ℕ} (hq : S.IsLevel q)
    (hk : S.k + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K)
    {j : ℕ} (hj : j ≤ S.k) :
    16 * (L : ℝ) * S.cubeSystem.dependenceRangeBound j ≤ S.cubeSystem.torusMargin j ∧
      16 * (L : ℝ) * S.cubeSystem.dependenceRange j ≤
        16 * (L : ℝ) * S.cubeSystem.dependenceRangeBound j :=
  ⟨S.sixteen_mul_dependenceRangeBound_le_torusMargin hL hq hk hj,
    S.sixteen_mul_dependenceRange_le_sixteen_mul_dependenceRangeBound
      (by omega) (hj.trans S.le_cutoff)⟩

/-- The composite of [WL] `lem:torus-condition` on every torus admitting the step. -/
theorem Admits.sixteen_mul_dependenceRange_le_torusMargin (h : S.Admits) (hL : 192 ≤ L)
    {j : ℕ} (hj : j ≤ S.k) : S.cubeSystem.TorusCondition j := by
  rw [CubeSystem.TorusCondition, cubeSystem_L]
  exact (S.sixteen_mul_dependenceRange_le_sixteen_mul_dependenceRangeBound
    (by omega) (hj.trans S.le_cutoff)).trans
      (h.sixteen_mul_dependenceRangeBound_le_torusMargin hL hj)

/-- `16 L R_D^{(j)} ≤ ι_{T,j}` ([WL] `lem:torus-condition`, the two inequalities composed), the
form used by the embedding test ("`ι/4 - 2 R_D ≥ ι/8`"). -/
theorem sixteen_mul_dependenceRange_le_torusMargin (S : PC.TubeSetting) (hL : 192 ≤ L) {q : ℕ}
    (hq : S.IsLevel q) (hk : S.k + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K)
    {j : ℕ} (hj : j ≤ S.k) : S.cubeSystem.TorusCondition j :=
  (S.admits_of_add_stoppingIndex_le hk hq).sixteen_mul_dependenceRange_le_torusMargin hL hj

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
