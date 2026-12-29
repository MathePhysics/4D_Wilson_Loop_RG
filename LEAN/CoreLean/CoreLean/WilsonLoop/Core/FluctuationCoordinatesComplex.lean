module

public import CoreLean.WilsonLoop.Core.LieCForm
public import CoreLean.WilsonLoop.Core.UnitBprime

/-!
# The coordinates of the fluctuation at complex fields

The coordinates of the fluctuation of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`eq:fluctuation-coordinates`) are the form `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)` of a function `B̃`
on `𝖻'^*` with values in `𝔤` (`linearisedForm`).  The proof of `lem:remainder-local` ("The
fluctuation") takes `B̃` with values in `𝔤^c`: `C` is linear and `D̃` holomorphic on the ball of
radius `a_7` (`lem:unit-maps`), so that `B'` is "defined, holomorphic in `A` …, with
`‖B'‖_∞ ≤ 2‖B‖_∞`", and "the value of `𝔟` at a bond depends on `A` within the distance `2La_n` of
the bond only, by the locality of `C` and `D̃`".  This file defines that continuation, the form
`B'(X) = CX - hD̃(CX)` of `Core/UnitBprime.lean` at the extension by zero, and derives these three
properties from those of `B'`.

## Main definitions

* `CoreLean.WilsonLoop.linearisedFormC`: `B'_W(B̃) = C_W B̃ - h_W D̃_W(C_W B̃)` for a function `B̃`
  on `𝖻'^*` with values in `𝔤^c`, extended by zero (`lieCForm`).

## Main statements

* `CoreLean.WilsonLoop.lieCForm_apply_congr`: the extension by zero reads the function at the bond.
* `CoreLean.WilsonLoop.linearisedFormC_toLieC`: at a function with values in `𝔤`, the continuation
  is `linearisedForm`.
* `CoreLean.WilsonLoop.linearisedFormC_apply_congr`: the value of the continuation at a bond `b`
  reads the function at `b`, and, if `b` is the central bond of a bond `c` of the set, the
  configuration and the function on the bonds of the two blocks of `c`;
  `CoreLean.WilsonLoop.linearisedFormC_congr_config`: it reads the configuration on the blocks
  `B¹(c)`, `c ∈ 𝖼'`, only.
* `CoreLean.WilsonLoop.IsCoordinateSetting.norm_linearisedFormC_le`: `‖B'‖_∞ ≤ 2(1 + 2L³C_ul)‖B̃‖_∞`
  on the polydisc `‖B̃‖_∞ ≤ a_7 / (1 + 2L³C_ul)`.
* `CoreLean.WilsonLoop.IsCoordinateSetting.analyticOnNhd_linearisedFormC`: the continuation is
  holomorphic on the open polydisc.

## Implementation notes

* The real form `linearisedForm` takes a function with values in `𝔤` (`LieSpace`); the
  continuation takes one with values in the complex subspace `𝔤^c` of the matrices
  (`G.lieCSubmodule hG`), extended by zero by `lieCForm` instead of `lieForm`; both are `B'`
  (`unitBprime`) at the extension by zero (`linearisedForm_eq_unitBprime`), whose locality, bound
  (with the constant `coordMoveConst`) and holomorphy serve both.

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
`lem:remainder-local`, "The fluctuation"): the form `B'` (`unitBprime`) of `B̃` extended by zero
(`lieCForm`), at the reference configuration `V`.  At
a function with values in `𝔤` it is `linearisedForm` (`linearisedFormC_toLieC`). -/
def linearisedFormC (V : Config N (L * m)) (B : S.starBonds → G.lieCSubmodule hG) :
    Form1 N (L * m) :=
  unitBprime r L V S.coarse (lieCForm hG S.starBonds B)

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

variable {V V' : Config N (L * m)} {σ : Fin 4} {w : Site (L * m)}

/-- **Locality of the continuation** (Core, the proof of `lem:remainder-local`, "The
fluctuation"; `unitBprime_apply_congr`): at a bond `b` of the unit lattice,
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
  unitBprime_apply_congr r hL hm hV hb hB

/-- **The continuation reads the configuration on the blocks `B¹(c)`, `c ∈ 𝖼'`, only** (Core,
`prop:unit-linearising`(ii); `unitBprime_congr_config`). -/
theorem linearisedFormC_congr_config (hL : Odd L) (hm : 2 ≤ m)
    (hV : ∀ c ∈ S.coarse, ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) →
      V σ w = V' σ w) :
    linearisedFormC hG r L S V = linearisedFormC hG r L S V' := by
  funext B
  rw [linearisedFormC, linearisedFormC, unitBprime_congr_config hL hm hV]

end Locality

/-! ### The bound and the holomorphy -/

section Setting

variable [NeZero m] {F V : Config N (L * m)}

namespace IsCoordinateSetting

variable (hV : IsCoordinateSetting G r S F V) (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
include hV hr hL hm

/-- **`C B̃` is bounded by `(1 + 2L³C_ul)‖B̃‖_∞`** (`IsCoordinateSetting.norm_unitProj_le`, with
`‖lieCForm B̃‖_∞ = ‖B̃‖_∞`). -/
theorem norm_unitProj_lieCForm_le (B : S.starBonds → G.lieCSubmodule hG) :
    ‖unitProj r L V S.coarse (lieCForm hG S.starBonds B)‖ ≤
      (1 + 2 * L ^ 3 * unitConst r L) * ‖B‖ := by
  simpa only [norm_lieCForm] using hV.norm_unitProj_le hr hL hm (lieCForm hG S.starBonds B)

/-- **On the polydisc, `‖C B̃‖_∞ ≤ a_7`** (`norm_unitProj_le_unitFixedRadius`). -/
theorem norm_unitProj_lieCForm_le_unitFixedRadius {B : S.starBonds → G.lieCSubmodule hG}
    (hB : ‖B‖ ≤ coordMoveRadius r L) :
    ‖unitProj r L V S.coarse (lieCForm hG S.starBonds B)‖ ≤ unitFixedRadius r L :=
  hV.norm_unitProj_le_unitFixedRadius hr hL hm (by rwa [norm_lieCForm])

/-- **On the open polydisc, `‖C B̃‖_∞ < a_7`** (`norm_unitProj_lt_unitFixedRadius`). -/
theorem norm_unitProj_lieCForm_lt_unitFixedRadius {B : S.starBonds → G.lieCSubmodule hG}
    (hB : ‖B‖ < coordMoveRadius r L) :
    ‖unitProj r L V S.coarse (lieCForm hG S.starBonds B)‖ < unitFixedRadius r L :=
  hV.norm_unitProj_lt_unitFixedRadius hr hL hm (by rwa [norm_lieCForm])

/-- **The bound of the continuation** (Core, the proof of `lem:remainder-local`, "The
fluctuation": `‖B'‖_∞ ≤ 2‖B‖_∞`, `lem:unit-maps`(iii)): on the polydisc
`‖B̃‖_∞ ≤ a_7 / (1 + 2L³C_ul)`, `‖B'_W(B̃)‖_∞ ≤ 2(1 + 2L³C_ul)‖B̃‖_∞` (`norm_unitBprime_le`). -/
theorem norm_linearisedFormC_le {B : S.starBonds → G.lieCSubmodule hG}
    (hB : ‖B‖ ≤ coordMoveRadius r L) :
    ‖linearisedFormC hG r L S V B‖ ≤ coordMoveConst r L * ‖B‖ := by
  rw [← norm_lieCForm B]
  exact hV.norm_unitBprime_le hr hL hm (by rwa [norm_lieCForm])

/-- **The continuation is holomorphic on the polydisc** (Core, the proof of `lem:remainder-local`,
"The fluctuation": `B'` is "holomorphic in `A`"): on the open polydisc
`‖B̃‖_∞ < a_7 / (1 + 2L³C_ul)`, `B̃ ↦ B'_W(B̃)` is holomorphic (`analyticOnNhd_unitBprime`, the
extension by zero being a continuous linear isometry). -/
theorem analyticOnNhd_linearisedFormC :
    AnalyticOnNhd ℂ (linearisedFormC hG r L S V) (ball 0 (coordMoveRadius r L)) :=
  (hV.analyticOnNhd_unitBprime hr hL hm).comp ((lieCForm hG S.starBonds).analyticOnNhd _)
    fun B hB ↦ by rwa [mem_ball_zero_iff, norm_lieCForm, ← mem_ball_zero_iff]

end IsCoordinateSetting

end Setting

end CoreLean.WilsonLoop
