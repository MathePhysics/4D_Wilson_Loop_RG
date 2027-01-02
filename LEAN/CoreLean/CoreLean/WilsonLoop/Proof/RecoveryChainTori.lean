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
  chain for any RG construction with the same stopping index, even outside the levels.
* `ParameterConstants.TubeSetting.isLevelChainLoopAt_cellNum` is the form at a level, which
  `eq:recover-step` reads.

## Implementation notes

At a level the exponent `S.mT + S.k` of the fine lattice stays fixed when the order changes.
The grid bound uses the stopping data of the given tube, whose window constants can vary.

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

/-- The step setting for the period read at order `K - q` ([WL] `eq:recover-step`).
Outside the levels of `def:loop-ensemble`, the period truncates to two sites and the fine
lattice exponent is raised to `K - q` if necessary. -/
private theorem exists_isStepSetting_cellNum
    {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) {q j : ℕ}
    (hj : j + 1 + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K) :
    ∃ T : PC.TubeSetting, IsStepSetting S.tube S.K j
      (L ^ (S.K - q - j) * S.cubeSystem.cellNum (S.K - q)) T ∧
      T.mT + T.k = max (S.K - q) (S.mT + S.k) := by
  have hsize := S.add_cubeExp_add_le (q := q) (i := j + 1) hj
  let a := max (S.K - q) (S.mT + S.k)
  let T : PC.TubeSetting := {
    tube := S.tube
    K := S.K
    k := j + 1
    mT := a - (j + 1)
    le_cutoff := by omega
    one_le_mT := by omega
    fits i hi := by
      have := S.add_cubeExp_add_le (q := q) (i := i) (by omega)
      omega }
  have hT : T.mT + T.k = a := Nat.sub_add_cancel (by omega : j + 1 ≤ a)
  refine ⟨T, ⟨rfl, rfl, rfl, ?_⟩, hT⟩
  change 2 * L ^ (T.mT + T.k - j) =
    L ^ (S.K - q - j) * (2 * L ^ (S.mT + S.k - (S.K - q)))
  rw [hT, mul_left_comm, ← pow_add,
    show S.K - q - j + (S.mT + S.k - (S.K - q)) = a - j by omega]

/-- Each step `j + 1` through the stopping step of a level has a setting on the same torus
for which `q` is still a level and which admits that step ([WL] `lem:infinite-volume`). Its period
at order `j` is the refined period of the level lattice ([WL] `lem:stopping-index`). -/
theorem exists_isStepSetting_of_isLevel
    {L : ℕ} {PC : ParameterConstants L} (S : PC.TubeSetting) {q j : ℕ} (hq : S.IsLevel q)
    (hj : j + 1 + (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q ≤ S.K) :
    ∃ T : PC.TubeSetting, IsStepSetting S.tube S.K j
      (L ^ (S.K - q - j) * S.cubeSystem.cellNum (S.K - q)) T ∧ T.IsLevel q ∧ T.Admits := by
  obtain ⟨T, hT, ha⟩ := S.exists_isStepSetting_cellNum hj
  have hTq : T.IsLevel q := by
    rw [T.isLevel_iff, ha, hT.2.1]
    exact lt_of_lt_of_le (S.isLevel_iff.mp hq) (le_max_right _ _)
  have hk : T.k + (PC.stoppingDataOf T.tube).stoppingIndex T.tube.gbar q ≤ T.K := by
    rwa [hT.1, hT.2.1, hT.2.2.1]
  exact ⟨T, hT, hTq, T.admits_of_add_stoppingIndex_le hk hTq⟩

/-- The lattice at order `K - q` lies on the chain at every step of [WL] `eq:recover-step`
when the stopping indices agree at `q` (`def:stopping-index`). This also holds for the
two-site period outside the levels of `def:loop-ensemble`, where admission is not asserted. -/
theorem isChainLoopAt_cellNum
    {N L : ℕ} {G : GaugeGroup N} {PC : ParameterConstants L}
    (S : PC.TubeSetting) (rg : RGConstruction G L) {q : ℕ}
    (he : rg.stoppingIndex S.tube.gbar q =
      (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q) :
    rg.IsChainLoopAt S.tube S.K q (S.cubeSystem.cellNum (S.K - q)) := by
  intro j hj
  rw [he] at hj
  obtain ⟨T, hT, _⟩ := S.exists_isStepSetting_cellNum (q := q) (j := j) (by omega)
  exact ⟨T, hT⟩

/-- At a level `q` of the torus, the lattice at order `K - q` lies on the chain at every step and
has more than two sites per side, when the stopping indices agree at `q`: its loops are those on
which the recovery of [WL] `eq:recover-step` is asked for (`def:loop-ensemble`). -/
theorem isLevelChainLoopAt_cellNum
    {N L : ℕ} {G : GaugeGroup N} {PC : ParameterConstants L}
    (S : PC.TubeSetting) (rg : RGConstruction G L) {q : ℕ} (hq : S.IsLevel q)
    (he : rg.stoppingIndex S.tube.gbar q =
      (PC.stoppingDataOf S.tube).stoppingIndex S.tube.gbar q) :
    rg.IsLevelChainLoopAt S.tube S.K q (S.cubeSystem.cellNum (S.K - q)) :=
  (S.isChainLoopAt_cellNum rg he).toLevel <|
    two_lt_two_mul_pow S.cubeSystem.one_lt_L (Nat.sub_ne_zero_of_lt (S.isLevel_iff.1 hq))

end TubeSetting

end ParameterConstants

end CoreLean.WilsonLoop
