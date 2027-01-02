module

public import CoreLean.WilsonLoop.Proof.PendingReading

/-!
# The pending variables read along a tube and a chain run

## Main definitions

* `TubeSetting.pendingReading` and `TubeSetting.freshPending` read the pending variables of
  the relic regions on the terms of `ϱ^h_n` and on the fresh terms after one step.
* `ChainRunSetting.pendingReading` is the first reading for the history of a chain run.

## Implementation notes

The reading starts from the trivial family and is updated at each operation
(`RunData.pendingReading`). The step changes no relic region, so a fresh term reads the old
family at the base point of the step.

## References

[WL] `sec:old-regions`, Supplement `prop:ensemble-operation`(ii), Core `def:step-operation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {L : ℕ}

namespace TubeSetting

variable {PC : ParameterConstants L} (S : PC.TubeSetting) (𝔇 : RunData S.cubeSystem G)
  (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)

/-- The pending variables of [WL] `sec:old-regions` on the terms of `ϱ^h_n`. -/
def pendingReading (n : ℕ) (hn : n ≤ S.k) (i : (S.historyDensity 𝔇 β x n hn).Index) :
    ((S.historyDensity 𝔇 β x n hn).term i).Field → PendingFamily G S.cubeSystem :=
  (𝔇.pendingReading (Density.initialForm (S.parameterSystem x).coupling)
    (historyCoeff β x) n hn).1 i

/-- Measurability of the pending variables of [WL] `sec:old-regions`. -/
theorem measurable_pendingReading (n : ℕ) (hn : n ≤ S.k)
    (i : (S.historyDensity 𝔇 β x n hn).Index) : Measurable (S.pendingReading 𝔇 β x n hn i) :=
  (𝔇.pendingReading (Density.initialForm (S.parameterSystem x).coupling)
    (historyCoeff β x) n hn).2 i

/-- The pending variables of a fresh term are those of the old term at the base point of the
step ([WL] `sec:old-regions`, Core `def:step-operation`). -/
def freshPending (n : ℕ) (hn : n < S.k)
    (p : (𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).Index) :
    ((𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).term p).Field →
      PendingFamily G S.cubeSystem :=
  Density.stepOptPending (S.pendingReading 𝔇 β x n hn.le)
    (𝔇.stepData (S.historyForm 𝔇 β x n hn.le) hn) p

/-- Measurability of the pending variables on the fresh terms ([WL] `sec:old-regions`). -/
theorem measurable_freshPending (n : ℕ) (hn : n < S.k)
    (p : (𝔇.fresh (S.historyForm 𝔇 β x n hn.le) hn (historyCoeff β x n)).Index) :
    Measurable (S.freshPending 𝔇 β x n hn p) :=
  Density.measurable_stepOptPending (S.measurable_pendingReading 𝔇 β x n hn.le) _ p

end TubeSetting

namespace ChainRunSetting

variable {PC : ParameterConstants L} {P : ZeroCouplingSetting G L} {eMc : ℕ}
  {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  (Z : PC.ChainRunSetting G P eMc O Hc) (n : ℕ) (hn : n ≤ Z.k)

/-- The pending variables of [WL] `sec:old-regions` read from the history. -/
def pendingReading (i : (Z.density n hn).Index) :
    ((Z.density n hn).term i).Field → PendingFamily G Z.setting.cubeSystem :=
  Z.setting.pendingReading Z.runData Z.run.β Z.run.x n hn i

/-- Measurability of the pending variables of [WL] `sec:old-regions`. -/
theorem measurable_pendingReading (i : (Z.density n hn).Index) :
    Measurable (Z.pendingReading n hn i) :=
  Z.setting.measurable_pendingReading Z.runData Z.run.β Z.run.x n hn i

end ChainRunSetting

end CoreLean.WilsonLoop.ParameterConstants
