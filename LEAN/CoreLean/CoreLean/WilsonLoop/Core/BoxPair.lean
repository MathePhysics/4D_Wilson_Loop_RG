module

public import CoreLean.WilsonLoop.Core.ChainLink
public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser
public import CoreLean.WilsonLoop.Core.FreeDataFamily
public import CoreLean.WilsonLoop.Core.OperationFactors

/-!
# The box at a pair

The operation of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) reads the field of a small
and old component `X` through its box `Λ_X`: the background `V^r_Λ` of the box, the configuration
`U^r_0`, its representative `𝔸_0` in the Landau gauge about the trivial configuration, and the
reference field `V_0` (`def:box-background`, `def:box-fluctuation`(i)).  `def:box-pair` continues
these objects to a configuration `𝐔 = e^{ia₀A'}U` with values in `G^c` near a gauge field `U`.
This file has the definition.

## The definitions of the Core (`def:box-pair`)

`X` is the region `Z`, `Λ_X` the region `Λ`, `V = M^n(U)`, and `B' = (1/i) log(M^n(𝐔) V⁻¹)` on the
bonds of `T^{(n)}` in `X` with no end in `Λ_X`.

* (i) `V^r_Λ[𝐔]` is `M^n(𝐔)` on the bonds with no end in `Λ_X`; on the others it is the transform
  of `e^{iB(B')}V` by the complex gauge transformation of the points of `Λ_X` after which it is `1`
  on `G_r`, with the function `B(B')` of `prop:free-data`(iii) for the extension `V^e = V`.
* (ii) `U^r_0[𝐔] = 𝒢(𝓗_X(𝔟); U^r_0)`, the gauged move of the minimal sequence of `X`, `𝔟` the
  constraint field of the data `M^i(Q^{s*}_n V^r_Λ[𝐔])` relative to the data of `U^r_0`.
* (iii) `𝔸_0[𝐔]` is the function `𝓗` of the minimal sequence of `Λ_X` at the trivial pair and at
  the averages of `U^r_0[𝐔]`; `u_0[𝐔](y) = v_j(y)` at the points `y` of `T^{(n)}` in `Λ_X`, the
  site factor `eq:site-factors` of this sequence for the trivial configuration and `𝔸_0[𝐔]`, `j`
  the scale of `y`; and `u_0[𝐔] = 1` outside `Λ_X`.
* (iv) `V_0[𝐔]` is `u_0[𝐔](c₋) V^r_Λ[𝐔](c) u_0[𝐔](c₊)⁻¹` on a bond `c` of the layer `n`, and
  `M^i(e^{ia₀𝔸_0[𝐔]})(c)` on a bond of a layer `i < n`.

## Main definitions

* `CoreLean.WilsonLoop.BoxPairCentre`: what the definition needs of the gauge field `U`.
* `CoreLean.WilsonLoop.CubeTestParams.boxPairBackground`, `boxPairConfig`, `boxPairForm`,
  `boxPairGauge`, `boxPairReference`: `V^r_Λ[𝐔]`, `U^r_0[𝐔]`, `𝔸_0[𝐔]`, `u_0[𝐔]`, `V_0[𝐔]`.

## Implementation notes

* **The argument.**  The four objects read `𝐔` through `M^n(𝐔)` only, and `U` through `M^n(U)`; so
  they are functions of a configuration `W` of `T^{(n)}`, for `M^n(𝐔)`, about a gauge field `V` of
  `T^{(n)}`.
* **Where they are defined.**  The definitions are total functions.  The Core has each object "when
  the functions which enter it are defined at their arguments"; off that domain the values have no
  meaning.  The conditions are named at each definition.
* **The supports.**  The Core's sequences have the supports `X` and `Λ_X`, and their data are given
  on the bonds of the layers with both ends in the support.  Our data are functions on all the
  bonds of the layers of a sequence on the torus; off the support they are the regular data, so that
  the constraint field vanishes there (as for `DomainSeq.linkMinimiser`).
* **The function `B(B')`** is `freeDataFamily`, chosen, and definite on its polydisc
  (`IsFreeDataFamily.eq`).
* **The bases of the gauged moves.**  A gauged move agrees with the Core's at the points of the
  determining set only, unless the base is in the axial gauge.  In (ii) the base is `U^r_0`, the
  minimiser in the axial gauge of the minimal sequence of `X`.  In (iii) it is the trivial
  configuration.  Both are in the axial gauge.

## References

* Core, `def:box-pair`, `prop:free-data`(iii), `prop:box-general`, `def:box-fluctuation`(i),
  `eq:site-factors`, `def:gauged-move`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open GaugeGroup AverageHolo RetainedVariational PairConcrete RetainedGauge

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The gauge transformation at the points of a layer -/

/-- **What `def:box-pair` needs of the gauge field `U`** (Core): the field `V = M^n(U)` of
`T^{(n)}`; the radius `ε` of the polydisc and the bound of the function `B(B')` of
`prop:free-data`(iii) at `V`; a field of the torus which continues `U^r_0`, at which the operators
of the minimal sequence of `X` are formed (`thm:support`); and the radii of the polydiscs and the
bound `B₆` of `thm:background-field`(ii), for the minimal sequences of `X` and of `Λ_X`. -/
structure BoxPairCentre (C : CubeSystem) (n : ℕ) (G : GaugeGroup N) where
  /-- The field `V = M^n(U)`; only its values on the bonds in `X` have a meaning. -/
  outer : GField G (C.cellNum n)
  /-- The radius `ε` of the polydisc of `prop:free-data`(iii). -/
  outerRadius : ℝ
  /-- The bound of the function `B(B')`. -/
  outerBound : ℝ
  /-- The continuation of `U^r_0` to the torus. -/
  field : GField G C.size
  /-- The radius of the polydisc of the background field of `X`, at the base `U^r_0`. -/
  radius : ℝ
  /-- The radius of the polydisc of the background field of `Λ_X`, at the trivial base. -/
  boxRadius : ℝ
  /-- The bound `B₆` of the background fields. -/
  bound : ℝ

namespace CubeTestParams

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (P : CubeTestParams C G)
  (𝔱 : TransportRule G C.toScales) (n : ℕ) (hn : n ≤ C.k) (Z Λ : Finset (Site C.size)) (s : ℝ)
  (h : LatticeSymm (C.cellNum n)) (z : BoxPairCentre C n G) (W : Config N (C.cellNum n))

/-- **The field `B' = (1/i) log(M^n(𝐔) V⁻¹)`** on the bonds of `T^{(n)}` in `X` with no end in
`Λ_X` (Core, before `def:box-pair`), with values in `𝔤^c`.  It is defined for
`‖M^n(𝐔) V⁻¹ - 1‖ < 1` with the logarithm in `𝔤^c`; the projection to `𝔤^c` does nothing then. -/
def boxPairRows (b : C.outerBonds n hn Z Λ) : lieCSubmodule P.hG :=
  RetainedSmallField.lieCProj P.hG (bondRows W z.outer.toConfig b)

/-- **The field before the gauge transformation** (Core, `def:box-pair`(i)): `e^{iB(B')}V` on the
bonds with an end in `Λ_X`, and `M^n(𝐔)` on the others.  It is defined for `‖B'‖_∞ ≤ ε`, where
`prop:free-data`(iii) has the function `B(B')`. -/
def boxPairField : Config N (C.cellNum n) := fun μ x ↦
  if hb : (μ, x) ∈ C.bondsMeeting n hn Λ then
    expU (Complex.I • (P.freeDataFamily 𝔱 n hn Z Λ s z.outer z.outer z.outerRadius z.outerBound
      (P.boxPairRows n hn Z Λ z W) ⟨(μ, x), hb⟩ : Mat)) * z.outer μ x
  else W μ x

/-- **The background `V^r_Λ[𝐔]` of the box at a pair** (Core, `def:box-pair`(i)): the transform of
`boxPairField` by the gauge transformation of the points of `T^{(n)}` in `Λ_X` after which it is `1`
on `G_r`, the products along the paths of the tree (`forestGauge`).  It is defined where
`boxPairField` is. -/
def boxPairBackground : Config N (C.cellNum n) :=
  forestGauge (K := GLN) (n := C.cellNum n) (↑((C.cells n hn).pointsIn Λ) : Set (C.cells n hn).Idx)
    (gaugeTree h ((C.cells n hn).pointsIn Λ) : Set (Fin 4 × Site (C.cellNum n)))
      (P.boxPairField 𝔱 n hn Z Λ s z W) • P.boxPairField 𝔱 n hn Z Λ s z W

variable [NeZero N]

/-- **The configuration `U^r_0[𝐔]` of the box at a pair** (Core, `def:box-pair`(ii)): the
minimiser in the axial gauge of the minimal sequence of `X` of the order `n`, at the data
`M^i(Q^{s*}_n V^r_Λ[𝐔])`, relative to the data of `U^r_0`.  The base `U^r_0` is in the axial gauge
of this sequence.  The data are those on the bonds in `X`, and off `X` the data of `U^r_0`.  It is
defined under `DomainSeq.IsComplexAxialMinimiserDefined`; its values on the
bonds of `X` are the ones with a meaning. -/
def boxPairConfig : Config N C.size :=
  (P.freeSeq n hn Z).complexAxialMinimiser P.hG Z
    (cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z.outer)) z.field z.radius z.bound
    ((ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi Z)
      (C.complexStraightData n hn (P.boxPairBackground 𝔱 n hn Z Λ s h z W))
        (cubeData C P.hr n hn (P.boxBackground 𝔱 n hn Z Λ s h z.outer)).toComplex).toLayer _)

/-- **The form `𝔸_0[𝐔]`** (Core, `def:box-pair`(iii)): the background field of the minimal sequence
of `Λ_X` of the order `n`, at the trivial pair and at the averages of `U^r_0[𝐔]`, relative to the
trivial data.  The averages are those on the bonds in `Λ_X`, and off `Λ_X` the data are trivial.  It
is defined where the averages of `U^r_0[𝐔]` on the layers are, and their
logarithms lie in the polydisc of the background field at the trivial configuration. -/
def boxPairForm : Form1 N C.size :=
  (P.freeSeq n hn Λ).complexAxialForm P.hG Λ 1 1 z.boxRadius z.bound
    ((ComplexData.piecewise (fun i hi ↦ C.bondsWithin i hi Λ)
      (C.complexAverages (P.boxPairConfig 𝔱 n hn Z Λ s h z W)) 1).toLayer _)

open Classical in
/-- **The gauge transformation `u_0[𝐔]`** of the points of `T^{(n)}` (Core, `def:box-pair`(iii)):
the site factor `v_j(y)` of the minimal sequence of `Λ_X`, for the trivial configuration and the
form `𝔸_0[𝐔]`, at a point `y` in `Λ_X`, `j` its scale; `1` at the other points.  It is defined
where `𝔸_0[𝐔]` is and the logarithms in the site factors are those of the series about `1`. -/
def boxPairGauge : GaugeTransform GLN (C.cellNum n) := GaugeTransform.ofFun fun y ↦
  if (C.cells n hn).centre y ∈ Λ then
    (P.freeSeq n hn Λ).siteFactor (P.boxPairForm 𝔱 n hn Z Λ s h z W) 1 ((C.cells n hn).centre y)
  else 1

/-- **The reference field `V_0[𝐔]` of the box at a pair** (Core, `def:box-pair`(iv)): the
transform of `V^r_Λ[𝐔]` by `u_0[𝐔]` on the bonds of the scale `n`, and the averages of
`e^{ia₀𝔸_0[𝐔]}` on those of the other scales.  The Core has it on the bonds of `𝐁_0`
(`Label.IsSmallOld.boxBonds`); the values on the other bonds have no meaning.  It is defined where
`𝔸_0[𝐔]`, `u_0[𝐔]` and the averages are. -/
def boxPairReference : ComplexData N C.toScales :=
  Function.update (C.complexAverages (AverageHolo.moveC 1
      (((C.spacing 0 : ℝ) : ℂ) • P.boxPairForm 𝔱 n hn Z Λ s h z W))) n
    (P.boxPairGauge 𝔱 n hn Z Λ s h z W • P.boxPairBackground 𝔱 n hn Z Λ s h z W)

end CubeTestParams

end CoreLean.WilsonLoop
