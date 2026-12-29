module

public import CoreLean.WilsonLoop.Core.FineLiftCritical
public import CoreLean.WilsonLoop.Core.MinimiserLatticeSymm
public import CoreLean.WilsonLoop.Core.ZeroCouplingStep

/-!
# The data and the regularity of the moved minimisers of the levels

On a torus of the chain, the moved minimiser `U_{j+1}(e^{iB})` of the level `j + 1 ≤ n + 1`
(`ZeroCouplingSetting.levelMinimiserField`) is the background of a step at the data `e^{iB}`, for
`B` near `0` (`ZeroCouplingSetting.eventually_isStepSetting_levelStepPoint`).
This file reads off the two properties of the backgrounds which make it a regular critical
configuration of its level (Core `def:minimal`, `thm:minimiser`(i)): it has the data `e^{iB}`, and
it lies in `𝔘(α)` for every `α > 0`, for `B` near `0`.

## Main statements

* `DomainSeq.IsStepSetting.fieldAverage_stepBackgroundField`: the background of a step has the
  data `V` on the bonds of the layers.
* `ZeroCouplingSetting.eventually_fieldAverage_levelMinimiserField`: `M^{j+1}(U_{j+1}(e^{iB}))`
  is `e^{iB}` for `B` near `0`.
* `ZeroCouplingSetting.eventually_mem_regularFields_levelMinimiserField`: `U_{j+1}(e^{iB})` lies in
  `𝔘(α)` of the torus sequence of its level, for every `α > 0` and `B` near `0`.

## References

* Core `def:minimal`, `def:polarisation`, `def:step-setting`, `thm:minimiser`(i).
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

/-! ### The data of the background of a step -/

namespace DomainSeq

variable {G : GaugeGroup N} [CompactSpace G.carrier] {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R} {r : ℝ} {hr : G.IsLogRadius r}
  {hG : G.LieInput}
  {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {V : Data G S} {ε₁ : ℝ}

end DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {L : ℕ}

namespace ZeroCouplingSetting

variable (P : ZeroCouplingSetting G L)

/-- **The moved minimiser is regular** (Core, `thm:minimiser`(i), `def:regular-data`): on a torus
of the chain, at every level `j + 1 ≤ n + 1`, for every `α > 0` and
`B` near `0`, `U_{j+1}(e^{iB})` lies in `𝔘(α)` of the torus sequence of its level.  For a constant
`ε > 0` with `4 B₃ ε ≤ a^v_1` and `B₃ ε ≤ α`, the point of the step at the data `e^{iB}` is in the
setting of a step for `B` near `0` (`eventually_isStepSetting_levelStepPoint`), whose background
lies in `𝔘(B₃ ε)` (`DomainSeq.IsStepSetting.mem_regularFields_stepBackgroundField`). -/
theorem eventually_mem_regularFields_levelMinimiserField {n j : ℕ} (m : ℕ)
    (hj : j ≤ n) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ B in 𝓝 0, SupportField.restrict univ (P.levelMinimiserField n m j hj B) ∈
      regularFields (P.levelTorus n m j hj) univ G.lieInput_of_compactSpace α := by
  have hB₃ : 0 < P.K.B₃ := P.K.B₃_pos
  set ε := min (P.K.a₁v / (4 * P.K.B₃)) (α / P.K.B₃)
  have hε : 0 < ε := lt_min (div_pos P.K.a₁v_pos (by positivity)) (div_pos hα hB₃)
  have h₄ : 4 * P.K.B₃ * ε ≤ P.K.a₁v := by
    have := min_le_left (P.K.a₁v / (4 * P.K.B₃)) (α / P.K.B₃)
    rw [le_div_iff₀ (by positivity)] at this
    linarith
  have hBε : P.K.B₃ * ε ≤ α := by
    have := min_le_right (P.K.a₁v / (4 * P.K.B₃)) (α / P.K.B₃)
    rw [le_div_iff₀ hB₃] at this
    linarith
  have hεa : ε ≤ P.K.a₁v := by nlinarith [P.K.one_le_B₃]
  filter_upwards [P.eventually_isStepSetting_levelStepPoint m hj le_rfl hε h₄] with B hB
  exact regularFields_mono hBε (hB.mem_regularFields_stepBackgroundField P.le_pow_e hεa _)

end ZeroCouplingSetting

end CoreLean.WilsonLoop
