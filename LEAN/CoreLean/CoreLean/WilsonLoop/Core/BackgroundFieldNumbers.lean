module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# The numbers of the background field — `thm:background-field`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:background-field`) states the background
field with numbers `C_d ≥ 1`, `C'_d ≥ 1 + 4C_d`, `C_cf`, `B₆` and `B'_6` which depend on `L` and `G`
only, and with the rate `δ₂` of `thm:minimiser` and `prop:linearising`, made smaller if necessary:
the polydisc of the moved data is `‖B‖_∞ ≤ C_dε₁`, the constant of the data satisfies
`C'_dε₁ ≤ a^v_1`, the constraint field is bounded by `C_cf‖B‖_∞` (`thm:background-field`(i)), and
the fluctuation by `B₆‖B‖` (`eq:background-bounds`), and its derivative in `B` by `B₆` and, in
the Hölder norm, by `B'_6`, with the decay `e^{-δ₂ d(y, c'_-)}` (`eq:background-derivative`).
This file bundles them, so that statements which read them at fixed values (the named `Prop`s of
the support form, the hypotheses of the chain, the rate `δ₂` of the comparisons) carry one parameter
`Kd : BackgroundFieldNumbers` instead of six numbers and their relations.

## Main definitions

* `CoreLean.WilsonLoop.BackgroundFieldNumbers`: the numbers `C_d, C'_d, C_cf, B₆, B'_6, δ₂` with
  `1 ≤ C_d`, `1 + 4C_d ≤ C'_d`, `0 < C_cf`, `0 ≤ B₆`, `0 ≤ B'_6`, `0 < δ₂`.  That the theorem holds
  with them on the torus is `BackgroundFieldNumbers.IsTorusBackgroundField`
  (`Core/TorusMovedBackground.lean`).

## Implementation notes

The existence statements of the background field in this folder and upstream produce these numbers
as separate existentials with the same relations: `exists_backgroundField` and
`exists_backgroundField_spec` (`Core/BackgroundField.lean`), `exists_isBackgroundFieldOn`
(`Core/TorusMovedBackground.lean`), `exists_trivialLandauField` (`Core/LandauTrivialField.lean`),
`exists_closedChart_dataActionSlices` and `exists_supported_dataActionSlices`
(`Core/DataActionSupport.lean`, which produce `Cd, Cd', Ccf`),
`RetainedVariationalProblemOnSupportAt.exists_dataAction_of_closedChart`
(`Core/DataActionGradient.lean`, which takes them), and upstream's `DerivedConstants`
(`C_d, C_d', B₆, B₆'` with `one_le_C_d`, `B₆_nonneg`, `B₆'_nonneg`).  The positivity `0 < C_cf` is
not written in the Core, whose `C_cf` is a bound and may be increased; it is the form of these
existentials.

## References

* Core, `thm:background-field`, `eq:background-bounds`, `eq:background-derivative`.
-/

@[expose] public section

namespace CoreLean.WilsonLoop

/-- **The numbers of `thm:background-field`** (Core): the factor `C_d ≥ 1` of the radius of the
polydisc `‖B‖_∞ ≤ C_dε₁`, the factor `C'_d ≥ 1 + 4C_d` of the condition `C'_dε₁ ≤ a^v_1` on the
constant of the data, the constant `C_cf > 0` of the bound `a_j‖𝔟_B(c)‖ ≤ C_cf‖B‖_∞` of the
constraint field (`thm:background-field`(i)), the constant `B₆ ≥ 0` of the bounds
`eq:background-bounds` of the fluctuation and `eq:background-derivative` of its derivative, the
constant `B'_6 ≥ 0` of the Hölder bound of the derivative in `eq:background-derivative`, and the
rate `δ₂ > 0` of the decay `e^{-δ₂ d(y, c'_-)}` of the derivative (`thm:background-field`(iv)), the
Core's single rate `δ₂`, which `prop:comparison`, `lem:localised-background` and
`lem:deviation-test-action` read too. -/
structure BackgroundFieldNumbers where
  /-- The factor `C_d` of the radius of the polydisc. -/
  Cd : ℝ
  /-- The factor `C'_d` of the condition `C'_dε₁ ≤ a^v_1`. -/
  Cd' : ℝ
  /-- The constant `C_cf` of the bound of the constraint field. -/
  Ccf : ℝ
  /-- The constant `B₆` of `eq:background-bounds` and `eq:background-derivative`. -/
  B₆ : ℝ
  /-- The constant `B'_6` of the Hölder bound in `eq:background-derivative`. -/
  B₆' : ℝ
  /-- The rate `δ₂` of the decay of the derivative in `eq:background-derivative`. -/
  δ₂ : ℝ
  /-- `C_d ≥ 1`. -/
  one_le_Cd : 1 ≤ Cd
  /-- `C'_d ≥ 1 + 4C_d`. -/
  one_add_four_mul_Cd_le : 1 + 4 * Cd ≤ Cd'
  /-- `C_cf > 0`. -/
  Ccf_pos : 0 < Ccf
  /-- `B₆ ≥ 0`. -/
  B₆_nonneg : 0 ≤ B₆
  /-- `B'_6 ≥ 0`. -/
  B₆'_nonneg : 0 ≤ B₆'
  /-- `δ₂ > 0`. -/
  δ₂_pos : 0 < δ₂

namespace BackgroundFieldNumbers

variable (Kd : BackgroundFieldNumbers)

/-- `C_d > 0`, as `C_d ≥ 1`. -/
theorem Cd_pos : 0 < Kd.Cd :=
  zero_lt_one.trans_le Kd.one_le_Cd

/-- `C_d ≥ 0`, as `C_d ≥ 1`. -/
theorem Cd_nonneg : 0 ≤ Kd.Cd :=
  Kd.Cd_pos.le

/-- `C_d ≤ C'_d`, as `C'_d ≥ 1 + 4C_d`. -/
theorem Cd_le_Cd' : Kd.Cd ≤ Kd.Cd' := by
  linarith [Kd.one_le_Cd, Kd.one_add_four_mul_Cd_le]

/-- `C'_d ≥ 1`, as `C'_d ≥ C_d ≥ 1`. -/
theorem one_le_Cd' : 1 ≤ Kd.Cd' :=
  Kd.one_le_Cd.trans Kd.Cd_le_Cd'

/-- `C'_d > 0`, as `C'_d ≥ 1`. -/
theorem Cd'_pos : 0 < Kd.Cd' :=
  zero_lt_one.trans_le Kd.one_le_Cd'

/-- `C_dε ≤ C'_dε ≤ a` for `ε ≥ 0` with `C'_dε ≤ a`. -/
theorem Cd_mul_le_of_Cd'_mul_le {ε a : ℝ} (hε : 0 ≤ ε) (h : Kd.Cd' * ε ≤ a) : Kd.Cd * ε ≤ a :=
  (mul_le_mul_of_nonneg_right Kd.Cd_le_Cd' hε).trans h

/-- `ε ≤ C'_dε ≤ a` for `ε ≥ 0` with `C'_dε ≤ a`. -/
theorem le_of_Cd'_mul_le {ε a : ℝ} (hε : 0 ≤ ε) (h : Kd.Cd' * ε ≤ a) : ε ≤ a :=
  (le_mul_of_one_le_left hε Kd.one_le_Cd').trans h

end BackgroundFieldNumbers

end CoreLean.WilsonLoop
