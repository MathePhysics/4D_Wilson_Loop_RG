module

public import CoreLean.WilsonLoop.Core.FluctuationCoordinates
public import CoreLean.WilsonLoop.Core.LinearisedMoveReference
public import CoreLean.WilsonLoop.GaugeGroup.AdExp

/-!
# The coordinates of the fluctuation are real-analytic

In a setting of the coordinates (`IsCoordinateSetting`), the coordinates
`Ψ(W, B̃) = e^{i B'_W(B̃)} V^ref_W` of `eq:fluctuation-coordinates` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:fluctuation-coordinates`) are real-analytic in
`B̃` on the closed ball `‖B̃‖_∞ ≤ a_8` of the theorem, at a fixed reference field.  The form
`C_W B̃` is linear in `B̃`; the linearising transformation `B ↦ B - h_W D̃_W(B)` is holomorphic near
every form with `‖B‖_∞ < a_7` (`analyticAt_unitLinearising_comp`, through the analytic implicit
function theorem for the fixed point `D̃_W`), and `‖C_W B̃‖_∞ ≤ a_7/2` on the ball
(`IsCoordinateSetting.norm_unitProj_le_unitFixedRadius_div_two`); the exponential chart is
real-analytic (`analyticAt_coe_expChart`).  The analyticity holds at the points of the closed
ball itself, not only of its interior, thanks to the margin between `a_7/2` and `a_7`.

## Main statements

* `IsCoordinateSetting.analyticAt_linearisedForm_right`, `analyticAt_linearisedField_apply`:
  `B'_W(B̃)`.
* `IsCoordinateSetting.analyticAt_fluctCoord_apply`: the values of `Ψ(W, B̃)`.
* `IsCoordinateSetting.analyticAt_glue_fluctCoord_apply`: the values of `Ψ(W, B̃)` completed by a
  fixed field off `𝖻'`.

## References

* Core, `thm:fluctuation-coordinates`, `eq:fluctuation-coordinates`, `lem:unit-average-bond`(iii),
  `prop:unit-linearising`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} {hG : G.LieInput} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]
  {S : CoordinateSets L m} {a₈ : ℝ} {B₀ : S.starBonds → LieSpace hG}

namespace IsCoordinateSetting

section Config

variable {F V : Config N (L * m)} (hS : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r)
  (hL : Odd L) (hm : 2 ≤ m) (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
include hS hr hL hm ha₈'

/-- **`B'_W(B̃)` is real-analytic in `B̃`** (Core, `thm:fluctuation-coordinates`): at every `B̃₀`
with `‖B̃₀‖_∞ ≤ a_8`.  `B̃ ↦ C_W B̃` is linear, and the linearising transformation is holomorphic
near `C_W B̃₀`, whose norm is at most `a_7/2 < a_7` (`analyticAt_unitLinearising_comp`).

This is the analyticity at a fixed reference field `V` and a fixed field `F` of the setting, which
may differ from `V`, as at a step (`HistoryTests.IsStepCoordinatePoint.isCoordinateSetting`); the
joint analyticity in the reference field and in `B̃`, for settings with `F = V`, is
`IsCoordinateSetting.analyticAt_linearisedForm`. -/
theorem analyticAt_linearisedForm_right (hB₀ : ‖lieForm hG S.starBonds B₀‖ ≤ a₈) :
    AnalyticAt ℝ (linearisedForm hG r L S V) B₀ := by
  have : NeZero m := ⟨by omega⟩
  set P := unitProj r L V S.coarse
  have hlt : ‖P (lieForm hG S.starBonds B₀)‖ < unitFixedRadius r L :=
    (hS.norm_unitProj_le_unitFixedRadius_div_two hr hL hm ha₈' hB₀).trans_lt
      (half_lt_self (unitFixedRadius_pos hr.pos hL.pos))
  have h : AnalyticAt ℂ (fun X ↦ unitLinearising r L V S.coarse (P X))
      (lieForm hG S.starBonds B₀) :=
    analyticAt_unitLinearising_comp (V := fun _ ↦ V) hr hL hm (fun _ _ ↦ analyticAt_const)
      (P.analyticAt _) (fun c hc ↦ .of_forall fun _ ↦ hS.near c hc)
      ((P.continuous.norm.continuousAt.eventually (gt_mem_nhds hlt)).mono fun _ h ↦ h.le)
  exact h.restrictScalars.comp
    ((LinearMap.toContinuousLinearMap (lieForm hG S.starBonds)).analyticAt B₀)

/-- **`B'_W(B̃)(b)` is real-analytic in `B̃`**, as an element of `𝔤`, at every `B̃₀` with
`‖B̃₀‖_∞ ≤ a_8` (`analyticAt_linearisedForm_right`). -/
theorem analyticAt_linearisedField_apply (hB₀ : ‖lieForm hG S.starBonds B₀‖ ≤ a₈) (b : S.fine) :
    AnalyticAt ℝ (fun B ↦ linearisedField hG r L S V B b) B₀ := by
  have h : AnalyticAt ℝ (fun B ↦ linearisedForm hG r L S V B b.1.1 b.1.2) B₀ :=
    ((Form1.eval b.1).restrictScalars ℝ).analyticAt _ |>.comp <|
      hS.analyticAt_linearisedForm_right hr hL hm ha₈' hB₀
  exact ((LieSpace.projL hG).analyticAt _).comp h

end Config

section GField

variable {F : Config N (L * m)} {V : GField G (L * m)} (hS : IsCoordinateSetting G r S F V.toConfig)
  (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
  (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
include hS hr hL hm ha₈'

/-- **The coordinates `Ψ(W, B̃)` are real-analytic in `B̃`** (Core, `thm:fluctuation-coordinates`):
the value `e^{i B'_W(B̃)(b)} V^ref_W(b)` at a bond `b` of `𝖻'`, as a matrix, at every `B̃₀` with
`‖B̃₀‖_∞ ≤ a_8`. -/
theorem analyticAt_fluctCoord_apply (hB₀ : ‖lieForm hG S.starBonds B₀‖ ≤ a₈) (b : S.fine) :
    AnalyticAt ℝ (fun B ↦ ((fluctCoord hG r L S V B b : GLN) : Mat)) B₀ := by
  simp only [fluctCoord_apply, Subgroup.coe_mul, Units.val_mul]
  exact ((LieSpace.analyticAt_coe_expChart _).comp
    (hS.analyticAt_linearisedField_apply hr hL hm ha₈' hB₀ b)).mul analyticAt_const

/-- **The coordinates completed by a fixed field are real-analytic in `B̃`**: the values of
`Ψ(W, B̃)` on `𝖻'` and of a field `F'` off `𝖻'`, at every `B̃₀` with `‖B̃₀‖_∞ ≤ a_8`. -/
theorem analyticAt_glue_fluctCoord_apply (hB₀ : ‖lieForm hG S.starBonds B₀‖ ≤ a₈)
    (F' : GField G (L * m)) (σ : Fin 4) (x : Site (L * m)) :
    AnalyticAt ℝ (fun B ↦ ((GField.glue S.fine (fluctCoord hG r L S V B) F' σ x : GLN) : Mat))
      B₀ := by
  by_cases hb : (σ, x) ∈ S.fine
  · simp only [GField.glue_of_mem hb]
    exact hS.analyticAt_fluctCoord_apply hr hL hm ha₈' hB₀ ⟨_, hb⟩
  · simp only [GField.glue_of_notMem hb]
    exact analyticAt_const

end GField

end IsCoordinateSetting

end CoreLean.WilsonLoop
