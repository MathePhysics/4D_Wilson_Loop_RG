module

public import CoreLean.WilsonLoop.Proof.HistoryJointLaw

/-!
# The numbers and the joint laws shared by a history and a run of the Core

## Main definitions

* `ParameterConstants.TubeSetting.HistoryRun.HasNumbersOf`: a run of Core `thm:inductive` has the
  numbers of the run data of a history.
* `ParameterConstants.TubeSetting.HasJointLaws`: the two have the same joint laws of the block field
  and the background.

## Implementation notes

The comparisons of laws are defined below `ParameterConstants.TubeSetting.IsHistoryCoreRun`, which
has the strongest of them as a clause (`ParameterConstants.TubeSetting.HasPendingLaws`).

## References

* Core `def:history`, `thm:minimiser`, `def:step-regions`(vi), `thm:r-operation`(i),
  `eq:r-exponentiation`.
* [WL] `thm:densities`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}
  {PC : ParameterConstants L} {S : PC.TubeSetting}

/-- Agreement on the data for Core `def:history`, the constants of `thm:minimiser` and
the factor in the second threshold of `def:step-regions`(vi). The coupling-dependent radii
of Core `thm:step-density` remain those of the frame. -/
structure HistoryRun.HasNumbersOf (R : S.HistoryRun G) (𝔇 : RunData S.cubeSystem G) : Prop where
  historyNumbers_eq : R.Φ.c.historyNumbers = 𝔇.c.historyNumbers
  minimiser_eq : (⟨R.Φ.c.r, R.Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r S.cubeSystem.L) =
    ⟨𝔇.c.r, 𝔇.c.minimiser⟩
  ofReal_K₁_mul_Km : ENNReal.ofReal R.Φ.K₁ * 𝔇.Km = 1

variable (S) in
/-- The joint laws of the block field and background agree at every order, summed by
label and retained marks (Core `thm:r-operation`(i), `eq:r-exponentiation`). This condition
leaves the recorded outer fluctuations out of the comparison. -/
def HasJointLaws (𝔇 : RunData S.cubeSystem G) (β : ℕ → (ℕ → ℝ) → ℝ) (x : ℕ → ℝ)
    (R : S.HistoryRun G) : Prop :=
  ∀ n (hn : n ≤ S.k), (S.markedHistory 𝔇 β x n hn).SameJointLaw (fun _ _ ↦ 1)
    (R.density n hn).toMarkedDensity fun _ _ ↦ 1

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting
