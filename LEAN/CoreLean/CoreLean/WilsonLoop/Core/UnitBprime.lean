module

public import CoreLean.WilsonLoop.Core.LinearisedMoveReference

/-!
# The form `B'(X) = CX - hD̃(CX)` of the unit lattice

The coordinates of the fluctuation of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:fluctuation-coordinates`) are built from one map of the forms of the unit lattice,
`X ↦ B'(X) = CX - hD̃(CX)`: the map `C` of `def:unit-average`(iii) followed by the linearising
transformation `B ↦ B - hD̃(B)` of `prop:unit-linearising`(iii).  It enters at a function `B̃`
on `𝖻'^*` with values in `𝔤` (the coordinates `B'_W(B̃)`, `linearisedForm`), at one with values
in `𝔤^c` (their continuation in the proof of `lem:remainder-local`, `linearisedFormC`), at a form
with values in the matrices (the data of a stage, `eq:label-data`, `linearisedMove`), and in
upstream's `RetainedUnit.Bprime`.  This file names the map and proves its properties once: the
locality in the form and in the configuration, the bound, and the holomorphy.

## Main definitions

* `CoreLean.WilsonLoop.unitBprime`: `B'(X) = CX - hD̃(CX)` at a configuration `V` and a set `cs`
  of bonds of the block lattice.
* `CoreLean.WilsonLoop.coordMoveRadius`, `CoreLean.WilsonLoop.coordMoveConst`: the radius
  `a_7 / (1 + 2L³C_ul)` of the polydisc on which `‖CX‖_∞ ≤ a_7`, and the constant `2(1 + 2L³C_ul)`
  of the bound of `B'` there.

## Main statements

* `CoreLean.WilsonLoop.linearisedForm_eq_unitBprime`,
  `CoreLean.WilsonLoop.linearisedMove_eq_moveC_unitBprime`: the coordinates and the move of a stage
  are `B'` at the extension by zero and at the form.
* `CoreLean.WilsonLoop.unitBprime_apply_congr`: `B'(X)(b)` reads `X` at `b`, and, if `b` is the
  central bond `b_0(c)` of a bond `c ∈ cs`, the configuration and `X` on the bonds of the two
  blocks of `c`.
* `CoreLean.WilsonLoop.unitBprime_congr_config`: `B'` reads the configuration on the blocks
  `B¹(c)`, `c ∈ cs`, only.
* `CoreLean.WilsonLoop.IsCoordinateSetting.norm_unitBprime_le_of_norm_unitProj_le`:
  `‖B'(X)‖_∞ ≤ (7/6)(1 + 2L³C_ul)‖X‖_∞` for `‖CX‖_∞ ≤ a_7`;
  `IsCoordinateSetting.norm_unitBprime_le`: `‖B'(X)‖_∞ ≤ 2(1 + 2L³C_ul)‖X‖_∞` on the polydisc.
* `CoreLean.WilsonLoop.IsCoordinateSetting.analyticOnNhd_unitBprime`: `B'` is holomorphic on the
  open polydisc.

## Implementation notes

* **Why the users are not rewritten.**  `linearisedForm` (`Core/FluctuationCoordinates.lean`) and
  `linearisedMove` (`Core/ComplexStageData.lean`) are the same expression and are equal to `B'`
  by definition (`linearisedForm_eq_unitBprime`, `linearisedMove_eq_moveC_unitBprime`, both `rfl`);
  their files have several hundred dependent modules, and the bound and the holomorphy of `B'` rest
  on `Core/LinearisedMoveReference.lean`, which comes after them.  The continuation
  `linearisedFormC` is defined through `unitBprime`.
* **The constant.**  The constant `2(1 + 2L³C_ul)` is the Core's `2` (`lem:unit-maps`(iii),
  `‖B'‖_∞ ≤ 2‖CX‖_∞`) times the bound `1 + 2L³C_ul` of `C` (`IsCoordinateSetting.norm_unitProj_le`);
  the linearising transformation moves `CX` by at most a sixth of its norm
  (`IsCoordinateSetting.norm_unitLinearising_sub_le_div_six`).

## References

* Core, `def:unit-average`(iii), `prop:unit-linearising`(i)–(iii), `eq:fluctuation-coordinates`,
  `lem:unit-maps`(iii), the proof of `lem:remainder-local` ("The fluctuation").
-/

@[expose] public section

open Metric

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup

variable {N : ℕ} {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]

/-! ### The map -/

variable (r L) in
/-- **The form `B'(X) = CX - hD̃(CX)`** (Core, `eq:fluctuation-coordinates`,
`def:unit-average`(iii), `prop:unit-linearising`(iii)): the linearising transformation
(`unitLinearising`) of `CX` (`unitProj`), with the maps `C`, `h`, `D̃` at the configuration `V`
and the bonds `cs` of the block lattice. -/
def unitBprime (V : Config N (L * m)) (cs : Finset (Fin 4 × Site m)) (X : Form1 N (L * m)) :
    Form1 N (L * m) :=
  unitLinearising r L V cs (unitProj r L V cs X)

theorem unitBprime_apply (V : Config N (L * m)) (cs : Finset (Fin 4 × Site m))
    (X : Form1 N (L * m)) :
    unitBprime r L V cs X =
      unitProj r L V cs X - unitH r L V cs (unitD r L V (unitProj r L V cs X)) :=
  rfl

/-- **The coordinates `B'_W(B̃)` are `B'` at the extension by zero** (`linearisedForm`). -/
theorem linearisedForm_eq_unitBprime {G : GaugeGroup N} (hG : G.LieInput) (S : CoordinateSets L m)
    (V : Config N (L * m)) (B : S.starBonds → LieSpace hG) :
    linearisedForm hG r L S V B = unitBprime r L V S.coarse (lieForm hG S.starBonds B) :=
  rfl

/-- **The move of a stage is the move by `B'`** (`linearisedMove`, Core `eq:label-data`). -/
theorem linearisedMove_eq_moveC_unitBprime (cs : Finset (Fin 4 × Site m)) (V : Config N (L * m))
    (X : Form1 N (L * m)) :
    linearisedMove r L cs V X = AverageHolo.moveC V (unitBprime r L V cs X) :=
  rfl

/-! ### The locality -/

section Locality

variable {cs : Finset (Fin 4 × Site m)} {V V' : Config N (L * m)}

variable (r) in
/-- **Locality of `B'` at a bond** (Core, `def:unit-average`(iii), `prop:unit-linearising`(ii),
`lem:unit-maps`(iii); the proof of `lem:remainder-local`, "The fluctuation": the value at a bond
"depends on `A` within the distance `2La_n` of the bond only, by the locality of `C` and `D̃`"):
at a bond `b` of the unit lattice, `B'(X)` reads `X` at `b`, and, if `b` is the central bond
`b_0(c)` of a bond `c ∈ cs`, the configuration and `X` on the bonds of the two blocks of `c`
(`unitLinearising_unitProj_apply_congr`). -/
theorem unitBprime_apply_congr [NeZero m] (hL : Odd L) (hm : 3 ≤ m) {X X' : Form1 N (L * m)}
    {σ : Fin 4} {w : Site (L * m)}
    (hV : ∀ c ∈ cs, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') → V σ' w' = V' σ' w')
    (hb : X σ w = X' σ w)
    (hX : ∀ c ∈ cs, unitCentralBond L c = (σ, w) →
      ∀ σ' w', blockPair L c.1 c.2 w' → blockPair L c.1 c.2 (w' + unit _ σ') →
        X σ' w' = X' σ' w') :
    unitBprime r L V cs X σ w = unitBprime r L V' cs X' σ w :=
  unitLinearising_unitProj_apply_congr r hL hm hV hb hX

variable (hL : Odd L) (hm : 2 ≤ m)
  (hV : ∀ c ∈ cs, ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
    V σ w = V' σ w)
include hL hm hV

/-- **The linearising transformation reads the configuration on the blocks `B¹(c)`, `c ∈ cs`,
only** (Core, `prop:unit-linearising`(ii)): `h` and `D̃(B)(c)` do (`unitH_congr_config`,
`unitD_apply_congr_config`). -/
theorem unitLinearising_congr_config (B : Form1 N (L * m)) :
    unitLinearising r L V cs B = unitLinearising r L V' cs B := by
  rw [unitLinearising_apply, unitLinearising_apply, unitH_congr_config hL hm hV]
  exact congrArg (B - ·) (unitH_congr fun c hc ↦ unitD_apply_congr_config hL hm (hV c hc) B)

/-- **`B'` reads the configuration on the blocks `B¹(c)`, `c ∈ cs`, only** (Core,
`def:unit-average`(iii), `prop:unit-linearising`(ii)): so do `C` (`unitProj_congr_config`) and the
linearising transformation (`unitLinearising_congr_config`). -/
theorem unitBprime_congr_config : unitBprime r L V cs = unitBprime r L V' cs := by
  funext X
  rw [unitBprime, unitBprime, unitProj_congr_config hL hm hV, unitLinearising_congr_config hL hm hV]

end Locality

/-! ### The bound and the holomorphy -/

variable (r L) in
/-- **The radius of the polydisc of `B'`**: `a_7 / (1 + 2L³C_ul)`, on which `‖CX‖_∞ ≤ a_7`
(`IsCoordinateSetting.norm_unitProj_le`), so that `D̃(CX)` is defined. -/
def coordMoveRadius : ℝ :=
  unitFixedRadius r L / (1 + 2 * L ^ 3 * unitConst r L)

variable (r L) in
/-- **The constant of the bound of `B'`**: `2(1 + 2L³C_ul)`, twice the bound of `C`
(`IsCoordinateSetting.norm_unitBprime_le`). -/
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

variable [NeZero m] {G : GaugeGroup N} {S : CoordinateSets L m} {F V : Config N (L * m)}

namespace IsCoordinateSetting

variable (hV : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
include hV hr hL hm

/-- **The bound of `B'` by `CX`** (Core, the proof of `thm:fluctuation-coordinates`,
`lem:unit-maps`(iii)): `‖B'(X)‖_∞ ≤ (7/6)‖CX‖_∞` for `‖CX‖_∞ ≤ a_7`; the linearising transformation
moves `CX` by at most a sixth of its norm (`norm_unitLinearising_sub_le_div_six`). -/
theorem norm_unitBprime_le_mul_norm_unitProj {X : Form1 N (L * m)}
    (hX : ‖unitProj r L V S.coarse X‖ ≤ unitFixedRadius r L) :
    ‖unitBprime r L V S.coarse X‖ ≤ 7 / 6 * ‖unitProj r L V S.coarse X‖ := by
  set Y := unitProj r L V S.coarse X
  have h₆ := hV.norm_unitLinearising_sub_le_div_six hr hL hm hX
  have h := norm_add_le Y (unitLinearising r L V S.coarse Y - Y)
  rw [add_sub_cancel] at h
  exact h.trans (by linarith)

/-- **The bound of `B'` by `X`** (Core, the proof of `thm:fluctuation-coordinates`):
`‖B'(X)‖_∞ ≤ (7/6)(1 + 2L³C_ul)‖X‖_∞` for `‖CX‖_∞ ≤ a_7` (`norm_unitBprime_le_mul_norm_unitProj`,
`norm_unitProj_le`). -/
theorem norm_unitBprime_le_of_norm_unitProj_le {X : Form1 N (L * m)}
    (hX : ‖unitProj r L V S.coarse X‖ ≤ unitFixedRadius r L) :
    ‖unitBprime r L V S.coarse X‖ ≤ 7 / 6 * (1 + 2 * L ^ 3 * unitConst r L) * ‖X‖ := by
  rw [mul_assoc]
  exact (hV.norm_unitBprime_le_mul_norm_unitProj hr hL hm hX).trans
    (by gcongr; exact hV.norm_unitProj_le hr hL hm X)

/-- **On the polydisc, `‖CX‖_∞ ≤ a_7`**: `‖CX‖_∞ ≤ (1 + 2L³C_ul)‖X‖_∞`
(`norm_unitProj_le`). -/
theorem norm_unitProj_le_unitFixedRadius {X : Form1 N (L * m)} (hX : ‖X‖ ≤ coordMoveRadius r L) :
    ‖unitProj r L V S.coarse X‖ ≤ unitFixedRadius r L := by
  have hc : 0 < 1 + 2 * (L : ℝ) ^ 3 * unitConst r L := by
    have := unitConst_pos hr.pos hL.pos
    positivity
  refine (hV.norm_unitProj_le hr hL hm X).trans ?_
  rwa [← le_div_iff₀' hc]

/-- **On the open polydisc, `‖CX‖_∞ < a_7`.** -/
theorem norm_unitProj_lt_unitFixedRadius {X : Form1 N (L * m)} (hX : ‖X‖ < coordMoveRadius r L) :
    ‖unitProj r L V S.coarse X‖ < unitFixedRadius r L := by
  have hc : 0 < 1 + 2 * (L : ℝ) ^ 3 * unitConst r L := by
    have := unitConst_pos hr.pos hL.pos
    positivity
  refine (hV.norm_unitProj_le hr hL hm X).trans_lt ?_
  rwa [← lt_div_iff₀' hc]

/-- **The bound of `B'` on the polydisc** (Core, the proof of `lem:remainder-local`, "The
fluctuation": `‖B'‖_∞ ≤ 2‖CX‖_∞`, `lem:unit-maps`(iii)): on `‖X‖_∞ ≤ a_7 / (1 + 2L³C_ul)`,
`‖B'(X)‖_∞ ≤ 2(1 + 2L³C_ul)‖X‖_∞` (`norm_unitBprime_le_of_norm_unitProj_le`). -/
theorem norm_unitBprime_le {X : Form1 N (L * m)} (hX : ‖X‖ ≤ coordMoveRadius r L) :
    ‖unitBprime r L V S.coarse X‖ ≤ coordMoveConst r L * ‖X‖ := by
  have hc : 0 ≤ 1 + 2 * (L : ℝ) ^ 3 * unitConst r L := by
    have := unitConst_pos hr.pos hL.pos
    positivity
  refine (hV.norm_unitBprime_le_of_norm_unitProj_le hr hL hm
    (hV.norm_unitProj_le_unitFixedRadius hr hL hm hX)).trans ?_
  rw [coordMoveConst]
  gcongr
  linarith

/-- **`B'` is holomorphic on the open polydisc** (Core, `prop:unit-linearising`(ii),
`lem:unit-average-bond`(iii); the proof of `lem:remainder-local`, "The fluctuation": `B'` is
"holomorphic in `A`"): on `‖X‖_∞ < a_7 / (1 + 2L³C_ul)`, where `‖CX‖_∞ < a_7`
(`analyticAt_unitLinearising_comp`, `C` being a continuous linear map). -/
theorem analyticOnNhd_unitBprime :
    AnalyticOnNhd ℂ (unitBprime r L V S.coarse) (ball 0 (coordMoveRadius r L)) := by
  intro X₀ hX₀
  refine analyticAt_unitLinearising_comp (V := fun _ ↦ V) hr hL hm (fun _ _ ↦ analyticAt_const)
    ((unitProj r L V S.coarse).analyticAt X₀)
    (fun c hc ↦ Filter.Eventually.of_forall fun _ ↦ hV.near c hc) ?_
  filter_upwards [isOpen_ball.mem_nhds hX₀] with X hX
  exact (hV.norm_unitProj_lt_unitFixedRadius hr hL hm (mem_ball_zero_iff.1 hX)).le

end IsCoordinateSetting

end Setting

end CoreLean.WilsonLoop
