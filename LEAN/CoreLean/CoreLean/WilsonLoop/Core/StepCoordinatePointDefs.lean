module

public import CoreLean.WilsonLoop.Core.StepField

/-!
# The coordinate setting of a step at `a_8`: the predicate

The coordinates `Ψ(W, B̃) = e^{iB'_W(B̃)}V^{ref}_W` of the fluctuation (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:fluctuation-coordinates`) are defined, in the case
of a step, at a field `W` of the set `𝒲` of the fields on `𝖼(Ω_{n+1})` whose data are regular
(`def:step-setting`(iii)), for the reference fields `V^{ref}_W = V^{(n)}_W` of a fixed field
`V^{out}_n`, and for `‖B̃‖_∞ ≤ a_8` under the first condition `(2 + 4L³C_ul)a_8 ≤ a_7` of
`eq:coordinates-constant`.  This file names this situation for a point `(W, V^{out}_n)`, with its
basic API.  The predicate at the data of a step is
`HistoryTests.BoundaryChangeStep.IsCoordinateStep` (`Core/StepMoveField.lean`), and the
constructors from the settings of the Core are in `Core/StepCoordinatePoint.lean`.

## Main definitions

* `HistoryTests.IsStepCoordinatePoint`: the point `(W, V^{out}_n)` is in the coordinate setting of
  the step at `a_8`: the case of a step of `thm:fluctuation-coordinates` holds at `V^{out}_n`
  (`IsStepReferenceFamily`), `W ∈ 𝒲`, and `(2 + 4L³C_ul)a_8 ≤ a_7`.

## Main statements

* `HistoryTests.IsStepCoordinatePoint.isCoordinateSetting`: `V^{ref}_W` forms a setting of the
  coordinates with the fixed field `V^{out}_n`.
* `HistoryTests.IsStepCoordinatePoint.mono`, `IsStepCoordinatePoint.of_zero`: the setting at `a_8`
  is the setting at every `a ≤ a_8`, and the setting at `a_8 = 0` is the case of a step with
  `W ∈ 𝒲`.

## Implementation notes

* **Imports.**  The file imports `Core/StepField.lean` only, where `IsStepReferenceFamily` and the
  set `𝒲` are defined, so that the files on the field `eq:step-field`
  (`Core/StepBoundaryChange.lean`, ...) can state their hypotheses with it.
* **Free numbers.**  The predicate takes the number `ε̂` of the set `𝒲` and the number `a_8` as
  parameters: the statements which use it hold for every such pair, and the setting of
  `thm:step-identity` supplies its own (`T.ε`, `T.a₈`, or the radius `(π/2)C₁₂ε_n` of the
  fluctuations, `FluctuationScaleHyp.mul_stepRadius_le`).

## References

* Core, `thm:fluctuation-coordinates` (the case of a step), `eq:coordinates-constant`,
  `def:step-setting`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} (ℓ : Label C n) {hk : n < C.k} (hLR : 27 < 8 * C.L * C.R (n + 1))
  (Ω : ℓ.newRegions hk) (W : Finset (Site C.size)) (V : Data G C.toScales)

/-- **The point `(W, V^{out}_n)` is in the coordinate setting of the step at `a_8`** (Core,
`thm:fluctuation-coordinates`, the case of a step, and `eq:coordinates-constant`): for the number
`ε̂` of the set `𝒲`,
* the case of a step of `thm:fluctuation-coordinates` holds at `V^{out}_n`
  (`IsStepReferenceFamily`);
* `W ∈ 𝒲`: the data with `W` on `𝖼(Ω_{n+1})` are regular with the constant `ε'`
  (`stepRegularSet`);
* the first condition `(2 + 4L³C_ul)a_8 ≤ a_7` of `eq:coordinates-constant`; the other three
  conditions there (`16√N a_8 ≤ a^v_1`, `B_H a_8 ≤ a_4`, `a_8 ≤ min {a_5, C_pf a^v_1}`), which the
  Core uses in `prop:action-fluctuation` only, are not assumed.

Then the coordinates `Ψ(W, B̃)` are defined for `‖B̃‖_∞ ≤ a_8`, and `B'_W(B̃)` is bounded by
`(7/6)(1 + 2L³C_ul)‖B̃‖_∞` (`HistoryTests.norm_stepMoveField_le`). -/
structure IsStepCoordinatePoint (ε a₈ : ℝ) (w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier)
    (Vo : GField G (C.cellNum n)) : Prop where
  /-- The case of a step of `thm:fluctuation-coordinates` at `V^{out}_n`. -/
  isStepReferenceFamily : H.IsStepReferenceFamily ℓ hLR Ω W V ε Vo
  /-- `W ∈ 𝒲`. -/
  mem_stepRegularSet : w ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo
  /-- The first condition `(2 + 4L³C_ul)a_8 ≤ a_7` of `eq:coordinates-constant`. -/
  a₈_le : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤ unitFixedRadius H.cubeTest.r C.L

variable {H ℓ hLR Ω W V} {ε a₈ : ℝ} {w : (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier}
  {Vo : GField G (C.cellNum n)}

/-- **At a point in the coordinate setting, `V^{ref}_W` forms a setting of the coordinates** with
the fixed field `V^{out}_n` (`IsReferenceFamily.isCoordinateSetting` at `W ∈ 𝒲`). -/
theorem IsStepCoordinatePoint.isCoordinateSetting
    (h : H.IsStepCoordinatePoint ℓ hLR Ω W V ε a₈ w Vo) :
    IsCoordinateSetting G H.cubeTest.r (ℓ.stepCoordinateSets hLR Ω)
      (Vo.cast (C.L_mul_cellNum_succ (by omega)).symm).toConfig
      (H.stepReference ℓ hLR Ω W V w Vo).toConfig :=
  h.isStepReferenceFamily.isCoordinateSetting w h.mem_stepRegularSet

/-- **The coordinate setting at `a_8` is the coordinate setting at every `a ≤ a_8`.** -/
theorem IsStepCoordinatePoint.mono (h : H.IsStepCoordinatePoint ℓ hLR Ω W V ε a₈ w Vo) {a : ℝ}
    (ha : a ≤ a₈) : H.IsStepCoordinatePoint ℓ hLR Ω W V ε a w Vo where
  isStepReferenceFamily := h.isStepReferenceFamily
  mem_stepRegularSet := h.mem_stepRegularSet
  a₈_le := by
    have := unitConst_pos H.cubeTest.hr.pos C.odd_L.pos
    exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans h.a₈_le

/-- **The coordinate setting at `a_8 = 0`** is the case of a step with `W ∈ 𝒲`: the condition
`(2 + 4L³C_ul) · 0 ≤ a_7` holds. -/
theorem IsStepCoordinatePoint.of_zero (hfam : H.IsStepReferenceFamily ℓ hLR Ω W V ε Vo)
    (hw : w ∈ H.stepRegularSet ℓ hLR Ω W V ε Vo) :
    H.IsStepCoordinatePoint ℓ hLR Ω W V ε 0 w Vo where
  isStepReferenceFamily := hfam
  mem_stepRegularSet := hw
  a₈_le := by
    rw [mul_zero]
    exact (unitFixedRadius_pos H.cubeTest.hr.pos C.odd_L.pos).le

end HistoryTests

end WilsonLoop

end CoreLean
