module

public import CoreLean.WilsonLoop.Proof.ConditionalWord
public import CoreLean.WilsonLoop.Proof.LevelTubeSetting

/-!
# Admitting step tori for recovery — [WL] `eq:recover-step`

A loop at level `q` is read at order `j` on a lattice `L^(K - q - j)` times finer. The
torus on which the corresponding step is taken can be specified before constructing the
conditional words of the run.

## Main statements

* `ParameterConstants.IsStepSetting.isLevel_iff` detects a level from the unrefined period.
* `ParameterConstants.TubeSetting.exists_isStepSetting_of_isLevel` constructs an admitting
  setting for each step up to the stopping step of that level.
* `ParameterConstants.TubeSetting.isChainLoopAt_cellNum` puts loops of that period on the
  chain for any RG construction with the same stopping index at the level.

## Implementation notes

The exponent `S.mT + S.k` of the fine lattice stays fixed when the order changes. The grid
bound uses the stopping data of the given tube, whose window constants can vary.

## References

* [WL] `def:loop-ensemble`, `lem:stopping-index`, `lem:infinite-volume`, `eq:recover-step`.
-/

public section

namespace CoreLean.WilsonLoop

open CoreLean

namespace ParameterConstants

/-- For a step setting with period `L^(K - q - j) * n` at order `j`, the level condition of
[WL] `def:loop-ensemble` holds exactly when `n > 2`. In particular the period `n = 2`
fails the level condition. The setting need only fit the grids. -/
theorem IsStepSetting.isLevel_iff
    {L : ℕ} {PC : ParameterConstants L} {tube : Tube PC.toTubeClass}
    {S : PC.TubeSetting} {K j q n : ℕ} (hjq : j ≤ K - q)
    (hS : IsStepSetting tube K j (L ^ (K - q - j) * n) S) :
    S.IsLevel q ↔ 2 < n := by
  obtain ⟨_, hK, _, hp⟩ := hS
  change 2 * L ^ (S.mT + S.k - j) = L ^ (K - q - j) * n at hp
  have hL : 1 < L := S.cubeSystem.one_lt_L
  have hpow : 0 < L ^ (K - q - j) := pow_pos S.cubeSystem.L_pos _
  -- Compare the period at order `j` with the refinement of a two-site period.
  rw [← Nat.mul_lt_mul_left hpow, ← hp, mul_comm (L ^ _) 2, Nat.mul_lt_mul_left two_pos,
    Nat.pow_lt_pow_iff_right hL, TubeSetting.isLevel_iff, hK]
  omega

namespace TubeSetting

/-- The cube bound of [WL] `lem:stopping-index` for an arbitrary tube. At each order `i`
through the stopping step, `L³ M R_i` is at most the length of a level bond in units of
order `i`, expressed in exponents of `L`. -/
theorem add_cubeExp_add_le {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) {q i : ℕ}
    (hi : i + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K) :
    PC.m + (PC.stoppingDataOf S.tube).cubeExp S.tube.gbar (S.K - i) + 3 + q ≤ S.K - i := by
  set D := PC.stoppingDataOf S.tube
  set b := D.stoppingIndex S.tube.gbar q
  have hg := S.tube.gbar_pos
  have hg₁ := S.gbar_lt_one
  have hb := StoppingData.add_qbar_stoppingIndex_le (D := D) hg hg₁.le q
  change q + (3 + PC.m + D.cubeExp S.tube.gbar (b + 1)) ≤ b at hb
  have hmono := StoppingData.cubeExp_mono (D := D) hg hg₁.le (Nat.le_add_right b 1)
  have h := StoppingData.cubeExp_add_le (D := D) hg hg₁ S.step_le b (S.K - i - b)
  rw [Nat.add_sub_of_le (show b ≤ S.K - i by omega)] at h
  omega

/-- Each step `j + 1` through the stopping step of a level has a setting on the same torus
which admits that step ([WL] `lem:infinite-volume`). Its period at order `j` is the refined
period of the level lattice ([WL] `lem:stopping-index`). -/
theorem exists_isStepSetting_of_isLevel
    {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) {q j : ℕ} (hq : S.IsLevel q)
    (hj : j + 1 + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K) :
    ∃ T : PC.TubeSetting, IsStepSetting S.tube S.K j
      (L ^ (S.K - q - j) * S.cubeSystem.cellNum (S.K - q)) T ∧ T.IsLevel q ∧ T.Admits := by
  have hstop := StoppingData.level_le_stoppingIndex (D := PC.stoppingDataOf S.tube)
    S.tube.gbar_pos S.gbar_lt_one.le q
  have hjq : j + 1 ≤ S.K - q := by omega
  have hlevel := S.isLevel_iff.mp hq
  let T : PC.TubeSetting := {
    tube := S.tube
    K := S.K
    k := j + 1
    mT := S.mT + S.k - (j + 1)
    le_cutoff := by omega
    one_le_mT := by omega
    fits i hi := by
      have := S.add_cubeExp_add_le (q := q) (i := i) (by omega)
      omega }
  have hT : T.mT + T.k = S.mT + S.k := Nat.sub_add_cancel (hjq.trans hq.le)
  have hTq : T.IsLevel q := by
    rw [T.isLevel_iff, hT]
    exact hlevel
  refine ⟨T, ⟨rfl, rfl, rfl, ?_⟩, hTq, T.admits_of_add_stoppingIndex_le hj hTq⟩
  change 2 * L ^ (T.mT + T.k - j) =
    L ^ (S.K - q - j) * (2 * L ^ (S.mT + S.k - (S.K - q)))
  rw [hT, mul_left_comm, ← pow_add,
    show S.K - q - j + (S.mT + S.k - (S.K - q)) = S.mT + S.k - j by omega]

/-- The level lattice lies on the chain at every step used in [WL] `eq:recover-step`.
For the RG construction only agreement with the tube's stopping index at `q` is needed
([WL] `def:stopping-index`). -/
theorem isChainLoopAt_cellNum
    {N L : ℕ} {G : GaugeGroup N} [NeZero L] {PC : ParameterConstants L}
    (S : PC.TubeSetting) (rg : RGConstruction G L) {q : ℕ} (hq : S.IsLevel q)
    (he : rg.stoppingIndex S.tube.gbar q =
      (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q) :
    rg.IsChainLoopAt S.tube S.K q (S.cubeSystem.cellNum (S.K - q)) := by
  intro j hj
  rw [he] at hj
  obtain ⟨T, hT, _⟩ := S.exists_isStepSetting_of_isLevel hq (j := j) (by omega)
  exact ⟨T, hT⟩

end TubeSetting

end ParameterConstants

end CoreLean.WilsonLoop
