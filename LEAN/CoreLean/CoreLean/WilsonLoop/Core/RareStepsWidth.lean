module

public import CoreLean.WilsonLoop.Core.RareSteps
public import CoreLean.WilsonLoop.Core.StepLocality

/-!
# Widths of the densities at small last coupling

`AdmissibleConstants.eventually_width_le` supplies the bounds in the remark after
Core `prop:step-locality` for the widths of every admissible system at small last
coupling. The separation of rare steps comes from `lem:component-sizes`(i).
-/

@[expose] public section

open Filter
open scoped Topology

namespace CoreLean.WilsonLoop

/-- The width is at most `312` after the operation, and at most `103` after the step,
or `31` after an ordinary step (Core, the remark after `prop:step-locality`).
The smallness of the last coupling is uniform in the system and in the widths. -/
theorem AdmissibleConstants.eventually_width_le (a : AdmissibleConstants) {L : ℕ} (hL : 11 ≤ L) :
    ∀ᶠ γ in 𝓝[>] (0 : ℝ), ∀ ⦃S : ParameterSystem⦄ ⦃ĝ : ℕ → ℝ⦄, S.IsAdmissible a ĝ →
      ĝ S.k ≤ γ → S.L = L → ∀ ⦃w : ℕ → ℕ⦄, w 0 = 3 →
        (∀ n < S.k, w (n + 1) = operationWidth (S.stepWidth n (w n))) →
        (∀ n ≤ S.k, w n ≤ 312) ∧ (∀ n < S.k, S.stepWidth n (w n) ≤ 103) ∧
          ∀ n < S.k, S.R (n + 1) = S.R n → S.stepWidth n (w n) ≤ 31 := by
  filter_upwards [a.eventually_noConsecutiveRareFrom (by omega : 1 < L)]
    with γ hγ S ĝ h hg hSL w h0 hw
  exact S.toCubeSystem.width_le (hSL.symm ▸ hL) h0 hw (hγ h hg hSL 0 S.k le_rfl)

end CoreLean.WilsonLoop
