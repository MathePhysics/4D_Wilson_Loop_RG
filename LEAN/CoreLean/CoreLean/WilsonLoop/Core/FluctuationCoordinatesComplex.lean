module

public import CoreLean.WilsonLoop.Core.LieCForm
public import CoreLean.WilsonLoop.Core.LinearisedMoveReference
public import CoreLean.WilsonLoop.Core.UnitAverageLocality

/-!
# The coordinates of the fluctuation at complex fields

The coordinates of the fluctuation of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:fluctuation-coordinates`) are the form `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)` of a function `B̃`
on `𝖻'^*` with values in `𝔤` (`linearisedForm`).  The proof of `lem:remainder-local` ("The
fluctuation") takes `B̃` with values in `𝔤^c`: `C` is linear and `D̃` holomorphic on the ball of
radius `a_7` (`lem:unit-maps`), so that `B'` is "defined, holomorphic in `A` …, with
`‖B'‖_∞ ≤ 2‖B‖_∞`", and "the value of `𝔟` at a bond depends on `A` within the distance `2La_n` of
the bond only, by the locality of `C` and `D̃`".  This file defines that continuation and proves
these three properties.

## Main definitions

* `CoreLean.WilsonLoop.linearisedFormC`: `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)` for a function `B̃`
  on `𝖻'^*` with values in `𝔤^c`, extended by zero (`lieCForm`).
* `CoreLean.WilsonLoop.coordMoveRadius`, `CoreLean.WilsonLoop.coordMoveConst`: the radius
  `a_7 / (1 + 2L³C_ul)` of the polydisc on which `‖C B̃‖_∞ < a_7`, and the constant
  `2(1 + 2L³C_ul)` of the bound of `B'`.

## Main statements

* `CoreLean.WilsonLoop.lieCForm_apply_congr`: the extension by zero reads the function at the bond.
* `CoreLean.WilsonLoop.linearisedFormC_toLieC`: at a function with values in `𝔤`, the continuation
  is `linearisedForm`.
* `CoreLean.WilsonLoop.unitLinearising_unitProj_apply_congr`,
  `CoreLean.WilsonLoop.linearisedFormC_apply_congr`: the value of `B - hD̃(CB)` at a bond `b` reads
  the form at `b`, and, if `b` is the central bond of a bond `c` of the set, the configuration and
  the form on the bonds of the two blocks of `c`.
* `CoreLean.WilsonLoop.IsCoordinateSetting.norm_linearisedFormC_le`: `‖B'‖_∞ ≤ 2(1 + 2L³C_ul)‖B̃‖_∞`
  on the polydisc `‖B̃‖_∞ ≤ a_7 / (1 + 2L³C_ul)`.
* `CoreLean.WilsonLoop.IsCoordinateSetting.analyticOnNhd_linearisedFormC`: the continuation is
  holomorphic on the open polydisc.

## Implementation notes

* The real form `linearisedForm` takes a function with values in `𝔤` (`LieSpace`); the
  continuation takes one with values in the complex subspace `𝔤^c` of the matrices
  (`G.lieCSubmodule hG`), extended by zero by `lieCForm` instead of `lieForm`, and is otherwise the
  same expression.  The locality is stated for any form (`unitLinearising_unitProj_apply_congr`),
  so that it serves both; the real case is `linearisedForm_apply_congr`
  (`Core/UnitAverageLocality.lean`).
* The constant of the bound is the Core's `2` times the bound `1 + 2L³C_ul` of `C`
  (`IsCoordinateSetting.norm_unitProj_le`); the Core bounds `B'` by `2‖CB̃‖_∞`
  (`lem:unit-maps`(iii)), here `7/6` of it (`norm_unitLinearising_sub_le_div_six`).

## References

* Core, `eq:fluctuation-coordinates`, `def:unit-average`, `prop:unit-linearising`(i), (ii),
  `lem:unit-maps`(iii), the proof of `lem:remainder-local` ("The fluctuation").
-/

@[expose] public section

open Metric

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {G : GaugeGroup N} (hG : G.LieInput) {m : ℕ} (r : ℝ) (L : ℕ)
  [NeZero (L * m)] (S : CoordinateSets L m)

/-! ### The extension by zero -/

omit [NeZero (L * m)] in
variable {hG} in
/-- **The extension by zero of a `𝔤^c`-valued function on a set `T` of bonds reads it at the bond
only** (the complex counterpart of `lieForm_apply_congr`). -/
theorem lieCForm_apply_congr {n : ℕ} {T : Finset (Fin 4 × Site n)}
    {B B' : T → G.lieCSubmodule hG} {σ : Fin 4} {w : Site n}
    (h : ∀ hb : (σ, w) ∈ T, B ⟨(σ, w), hb⟩ = B' ⟨(σ, w), hb⟩) :
    lieCForm hG T B σ w = lieCForm hG T B' σ w := by
  by_cases hb : (σ, w) ∈ T
  · rw [lieCForm_apply_of_mem _ hb, lieCForm_apply_of_mem _ hb, h hb]
  · rw [lieCForm_apply_of_notMem _ hb, lieCForm_apply_of_notMem _ hb]

/-! ### The continuation -/

/-- **The form `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)` at a function `B̃` with values in `𝔤^c`**
(Core, `eq:fluctuation-coordinates`, continued to complex `B̃` in the proof of
`lem:remainder-local`, "The fluctuation"): the linearising transformation (`unitLinearising`) of
`C_W B̃`, at the reference configuration `V`, for `B̃` on `𝖻'^*` extended by zero (`lieCForm`).  At
a function with values in `𝔤` it is `linearisedForm` (`linearisedFormC_toLieC`). -/
def linearisedFormC (V : Config N (L * m)) (B : S.starBonds → G.lieCSubmodule hG) :
    Form1 N (L * m) :=
  unitLinearising r L V S.coarse (unitProj r L V S.coarse (lieCForm hG S.starBonds B))

variable {hG r L S}

/-- **At a function with values in `𝔤` the continuation is `B'_W(B̃)`** (`lieCForm_toLieC`). -/
@[simp]
theorem linearisedFormC_toLieC (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) :
    linearisedFormC hG r L S V (fun b ↦ LieSpace.toLieC hG (B b)) =
      linearisedForm hG r L S V B := by
  rw [linearisedFormC, lieCForm_toLieC]
  rfl

/-! ### The locality -/

section Locality

variable {V V' : Config N (L * m)} {cs : Finset (Fin 4 × Site m)} {σ : Fin 4} {w : Site (L * m)}

variable (r) in
/-- **Locality of `B - h D̃(CB)` at a form** (Core, `def:unit-average`(iii),
`prop:unit-linearising`(ii), `lem:unit-maps`(iii); the proof of `lem:remainder-local`, "The
fluctuation": "the value of `𝔟` at a bond depends on `A` within the distance `2La_n` of the bond
only, by the locality of `C` and `D̃`"): the value at a bond `b` of the unit lattice of the
linearising transformation of `C X` reads the form `X` at `b`, and, if `b` is the central bond
`b_0(c)` of a bond `c ∈ cs`, the configuration and `X` on the bonds of the two blocks of `c`
(`unitLinearising_apply_congr`, `unitProj_apply_congr`, `unitProj_apply_congr_of_blockPair`). -/
theorem unitLinearising_unitProj_apply_congr [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    {X X' : Form1 N (L * m)}
    (hV : ∀ c ∈ cs, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') → V σ' w' = V' σ' w')
    (hb : X σ w = X' σ w)
    (hX : ∀ c ∈ cs, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') →
        X σ' w' = X' σ' w') :
    unitLinearising r L V cs (unitProj r L V cs X) σ w =
      unitLinearising r L V' cs (unitProj r L V' cs X') σ w :=
  unitLinearising_apply_congr hL (by omega) hV (unitProj_apply_congr hL (by omega) hV hb hX)
    fun c hc hcb _ _ h₁ h₂ ↦
      unitProj_apply_congr_of_blockPair hL hm (hV c hc hcb) (hX c hc hcb) h₁ h₂

/-- **Locality of the continuation** (Core, the proof of `lem:remainder-local`, "The
fluctuation"; `unitLinearising_unitProj_apply_congr`): at a bond `b` of the unit lattice,
`B'_W(B̃)` reads `B̃` (extended by zero, `lieCForm`) at `b`, and, if `b` is the central bond
`b_0(c)` of a bond `c ∈ 𝖼'`, the configuration and `B̃` on the bonds of the two blocks of `c`. -/
theorem linearisedFormC_apply_congr [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    {B B' : S.starBonds → G.lieCSubmodule hG}
    (hV : ∀ c ∈ S.coarse, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') → V σ' w' = V' σ' w')
    (hb : lieCForm hG S.starBonds B σ w = lieCForm hG S.starBonds B' σ w)
    (hB : ∀ c ∈ S.coarse, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') →
        lieCForm hG S.starBonds B σ' w' = lieCForm hG S.starBonds B' σ' w') :
    linearisedFormC hG r L S V B σ w = linearisedFormC hG r L S V' B' σ w :=
  unitLinearising_unitProj_apply_congr r hL hm hV hb hB

end Locality

/-! ### The bound and the holomorphy -/

variable (r L) in
/-- **The radius of the polydisc of the continuation**: `a_7 / (1 + 2L³C_ul)`, on which
`‖C B̃‖_∞ < a_7` (`IsCoordinateSetting.norm_unitProj_le`), so that `D̃(CB̃)` is defined. -/
def coordMoveRadius : ℝ :=
  unitFixedRadius r L / (1 + 2 * L ^ 3 * unitConst r L)

variable (r L) in
/-- **The constant of the bound of the continuation**: `2(1 + 2L³C_ul)`, twice the bound of `C`
(`IsCoordinateSetting.norm_linearisedFormC_le`). -/
def coordMoveConst : ℝ :=
  2 * (1 + 2 * L ^ 3 * unitConst r L)

theorem coordMoveRadius_pos (hr : 0 < r) (hL : 0 < L) : 0 < coordMoveRadius r L := by
  have := unitConst_pos hr hL
  have := unitFixedRadius_pos hr hL
  unfold coordMoveRadius
  positivity

theorem coordMoveConst_pos (hr : 0 < r) (hL : 0 < L) : 0 < coordMoveConst r L := by
  have := unitConst_pos hr hL
  unfold coordMoveConst
  positivity

section Setting

variable [NeZero m] {F V : Config N (L * m)}

namespace IsCoordinateSetting

variable (hV : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L)
include hV hr hL

/-- **`C B̃` is bounded by `(1 + 2L³C_ul)‖B̃‖_∞`** (`IsCoordinateSetting.norm_unitProj_le`, with
`‖lieCForm B̃‖_∞ = ‖B̃‖_∞`). -/
theorem norm_unitProj_lieCForm_le (hm : 2 ≤ m) (B : S.starBonds → G.lieCSubmodule hG) :
    ‖unitProj r L V S.coarse (lieCForm hG S.starBonds B)‖ ≤
      (1 + 2 * L ^ 3 * unitConst r L) * ‖B‖ := by
  simpa only [norm_lieCForm] using hV.norm_unitProj_le hr hL hm (lieCForm hG S.starBonds B)

/-- **On the polydisc, `‖C B̃‖_∞ ≤ a_7`**: `‖C B̃‖_∞ ≤ (1 + 2L³C_ul)‖B̃‖_∞`. -/
theorem norm_unitProj_lieCForm_le_unitFixedRadius (hm : 2 ≤ m)
    {B : S.starBonds → G.lieCSubmodule hG} (hB : ‖B‖ ≤ coordMoveRadius r L) :
    ‖unitProj r L V S.coarse (lieCForm hG S.starBonds B)‖ ≤ unitFixedRadius r L := by
  have hc : 0 < 1 + 2 * (L : ℝ) ^ 3 * unitConst r L := by
    have := unitConst_pos hr.pos hL.pos
    positivity
  refine (hV.norm_unitProj_lieCForm_le hr hL hm B).trans ?_
  rw [← le_div_iff₀' hc]
  exact hB

/-- **On the open polydisc, `‖C B̃‖_∞ < a_7`.** -/
theorem norm_unitProj_lieCForm_lt_unitFixedRadius (hm : 2 ≤ m)
    {B : S.starBonds → G.lieCSubmodule hG} (hB : ‖B‖ < coordMoveRadius r L) :
    ‖unitProj r L V S.coarse (lieCForm hG S.starBonds B)‖ < unitFixedRadius r L := by
  have hc : 0 < 1 + 2 * (L : ℝ) ^ 3 * unitConst r L := by
    have := unitConst_pos hr.pos hL.pos
    positivity
  refine (hV.norm_unitProj_lieCForm_le hr hL hm B).trans_lt ?_
  rw [← lt_div_iff₀' hc]
  exact hB

/-- **The bound of the continuation** (Core, the proof of `lem:remainder-local`, "The
fluctuation": `‖B'‖_∞ ≤ 2‖B‖_∞`, `lem:unit-maps`(iii)): on the polydisc
`‖B̃‖_∞ ≤ a_7 / (1 + 2L³C_ul)`, `‖B'_W(B̃)‖_∞ ≤ 2(1 + 2L³C_ul)‖B̃‖_∞`.  The linearising
transformation moves `C B̃` by at most a sixth of its norm
(`norm_unitLinearising_sub_le_div_six`). -/
theorem norm_linearisedFormC_le (hm : 2 ≤ m) {B : S.starBonds → G.lieCSubmodule hG}
    (hB : ‖B‖ ≤ coordMoveRadius r L) :
    ‖linearisedFormC hG r L S V B‖ ≤ coordMoveConst r L * ‖B‖ := by
  set X := unitProj r L V S.coarse (lieCForm hG S.starBonds B)
  have hX := hV.norm_unitProj_lieCForm_le hr hL hm B
  have h₆ := hV.norm_unitLinearising_sub_le_div_six hr hL hm
    (hV.norm_unitProj_lieCForm_le_unitFixedRadius hr hL hm hB)
  have h : ‖linearisedFormC hG r L S V B‖ ≤ ‖X‖ + ‖X‖ / 6 := by
    have := norm_add_le X (unitLinearising r L V S.coarse X - X)
    rw [add_sub_cancel] at this
    exact this.trans (by gcongr)
  rw [coordMoveConst]
  nlinarith [norm_nonneg X, norm_nonneg B]

/-- **The continuation is holomorphic on the polydisc** (Core, the proof of `lem:remainder-local`,
"The fluctuation": `B'` is "holomorphic in `A`"; `prop:unit-linearising`(ii),
`lem:unit-average-bond`(iii)): on the open polydisc `‖B̃‖_∞ < a_7 / (1 + 2L³C_ul)`, where
`‖C B̃‖_∞ < a_7`, `B̃ ↦ B'_W(B̃)` is holomorphic (`analyticAt_unitLinearising_comp`, `C` being a
continuous linear map). -/
theorem analyticOnNhd_linearisedFormC (hm : 2 ≤ m) :
    AnalyticOnNhd ℂ (linearisedFormC hG r L S V) (ball 0 (coordMoveRadius r L)) := by
  intro B₀ hB₀
  have hC : AnalyticAt ℂ
      (fun B : S.starBonds → G.lieCSubmodule hG ↦
        unitProj r L V S.coarse (lieCForm hG S.starBonds B)) B₀ :=
    ((unitProj r L V S.coarse).comp (lieCForm hG S.starBonds)).analyticAt B₀
  refine analyticAt_unitLinearising_comp (V := fun _ ↦ V) hr hL hm (fun _ _ ↦ analyticAt_const)
    hC (fun c hc ↦ Filter.Eventually.of_forall fun _ ↦ hV.near c hc) ?_
  filter_upwards [isOpen_ball.mem_nhds hB₀] with B hB
  exact (hV.norm_unitProj_lieCForm_lt_unitFixedRadius hr hL hm (mem_ball_zero_iff.1 hB)).le

end IsCoordinateSetting

end Setting

end CoreLean.WilsonLoop
