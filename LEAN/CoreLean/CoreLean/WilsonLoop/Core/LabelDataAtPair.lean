module

public import CoreLean.WilsonLoop.Core.ComplexAxialMinimiser
public import CoreLean.WilsonLoop.Core.ComplexStageData

/-!
# The data of the label in a component at a pair

Let `X` be a small and old component of a label, with the sequences `𝒮^X_m`, `m ≤ N`, localised to
`X` (`Label.IsSmallOld.stageLocalSeq`).  The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:label-data`) forms, from data `𝖵^{(N)}` of the last sequence and the coordinates `B_j` of the
stages, data `𝖵^{(m)}` of `𝒮^X_m` and configurations `c^{(m)}` by a recursion downwards in `m`:

* `c^{(m)} = U^{ax}_X(𝖵^{(m)})` is the minimiser in the axial gauge of `𝒮^X_m` for `𝖵^{(m)}`;
* `𝖵^{(m)}` is `𝖵^{(m+1)}` on the bonds which are bonds of the same layer of both sequences, and on
  `𝖻(D_j)`, `j = h + m`, it is `exp(i[g_jCB_j - hD̃(g_jCB_j)]) M^j(c^{(m+1)})` (`eq:label-data`),
  with the objects of the setting of the coordinates of the stage at the reference field
  `M^j(c^{(m+1)})`.

It does so at a complex pair, where the data have values in `GL_N(ℂ)` and the minimiser is the
gauged move of a real base (`def:chain-pair`(ii)); the base is the same recursion at the real part
of the pair.  This file defines the two recursions, for any data `𝖵^{(N)}`; the data of
`def:label-data`(i), formed from the box at the pair (`def:box-pair`), are one choice.  At the
centre the complex recursion is the real one (`Core/LabelDataAtRealPair.lean`).

## Main definitions

* `CoreLean.WilsonLoop.Label.IsSmallOld.realLabelData`, `realLabelConfig`: the data `𝖵^{(m)}` and
  the configurations `c^{(m)}` at data and coordinates with values in `G` and `𝔤`.
* `CoreLean.WilsonLoop.Label.RealCentre`: a real centre of the recursion, the data and coordinates
  at the real part of the pair with a continuation of the configuration of every stage.
* `CoreLean.WilsonLoop.Label.IsSmallOld.pairLabelData`, `pairLabelConfig`: the data and the
  configurations at a complex pair.

## Main statements

* `CoreLean.WilsonLoop.Label.IsSmallOld.pairLabelData_apply_of_mem`: `eq:label-data` on `𝖻(D_j)`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.pairLabelData_apply_of_mem_layerBonds`: on the bonds of the
  layers of the `(m+1)`-th sequence the data of the stage `m` are those of the stage `m + 1`.

## Implementation notes

* **The data are on all bonds.**  The data of the Core live on the bonds of the layers.  Here they
  are data on all the lattices, as `Data G S`; off `𝖻(D_j)` a step keeps the data of the step
  before.  By `IsSmallOld.stageFineBonds_eq` the bonds of `𝖻(D_j)` are the bonds of the layer `j` of
  the `m`-th sequence which are not bonds of that layer of the `(m+1)`-th; the other bonds of its
  layers are common to both.
* **The coordinates** enter as `g_jB_j`, a function on `𝖻'^* = D*_j` with values in `𝔤` in the real
  recursion, and a form with values in the matrices in the complex one, since
  `lem:label-data-complex` takes them in `𝔤^c`.
* **The base of a stage** is a continuation of the minimal configuration on `X` to the torus, as in
  `thm:support` (`DomainSeq.IsSupportBackgroundBase`).

## References

* Core `def:label-data`, `eq:label-data`, `lem:label-data-background`, `def:chain-pair`(ii),
  `def:coordinate-setting`, `prop:unit-linearising`, `lem:stage-coordinates`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open GaugeGroup

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The coordinates of the stages -/

section Coordinates

variable (ℓ) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)

/-- **Coordinates `g_jB_j` of the stages with values in `𝔤`** (Core, `def:label-data`: `B_j` on
`D*_j`, `h ≤ j < n`): for every stage `m`, `j = h + m < n`, a function on `𝖻'^* = D*_j`, read on the
unit lattice of `T^{(j+1)}`; for the Core's `B_j` it is `g_jB_j`. -/
abbrev StageCoordinates {G : GaugeGroup N} (hG : G.LieInput) : Type :=
  (m : ℕ) → (hm : P.oldOrder n + m < n) →
    (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds → LieSpace hG

variable (N C n) in
/-- **Coordinates of the stages with values in the matrices** (Core, `lem:label-data-complex`: the
`B_j` with values in `𝔤^c`), as forms on the unit lattices of the `T^{(j+1)}`. -/
abbrev StageForms : Type :=
  (m : ℕ) → P.oldOrder n + m < n → Form1 N (C.L * C.cellNum (P.oldOrder n + m + 1))

variable {ℓ P X}

/-- Coordinates with values in `𝔤` as forms, zero off `D*_j`. -/
def StageCoordinates.toForms {G : GaugeGroup N} {hG : G.LieInput}
    (B : ℓ.StageCoordinates P X hG) : StageForms N C n P := fun m hm ↦ lieForm hG _ (B m hm)

end Coordinates

namespace IsSmallOld

variable {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : ℓ.IsSmallOld P X)
  (hL : 28 ≤ C.L) {G : GaugeGroup N} [CompactSpace G.carrier] (𝔫 : StageNumbers C G)

/-! ### The recursion at data with values in `G` -/

/-- **The minimiser `U^{ax}_X(V)` of the sequence `𝒮^X_m`** for data `V` with values in `G` (Core,
`def:chain-pair`(ii), `def:label-data`(ii)): the minimal configuration on `X` in the axial gauge,
in its measurable form.  At the data `stageLocalData` of a stage it is `U^{(m)}_{n,X}`
(`stageMinimiser_eq_localMinimiser`). -/
def localMinimiser (m : ℕ) (V : Data G C.toScales) :
    SupportField G (ℓ.componentSupport X) :=
  measurableAxialMinimiser 𝔫.cubeTest.hr (hX.stageLocalSeq hL 𝔫 m) _ 𝔫.cubeTest.hG 𝔫.𝔱
    𝔫.cubeTest.a₀v 𝔫.cubeTest.a₁v V

theorem stageMinimiser_eq_localMinimiser (m : ℕ) (W : Data G C.toScales) :
    hX.stageMinimiser hL 𝔫 m W = hX.localMinimiser hL 𝔫 m (hX.stageLocalData hL 𝔫 m W) :=
  rfl

/-- **The reference field `M^j(U^{ax}_X(V))` of a stage**, `j = h + m`, for data `V` of the
`(m+1)`-th sequence with values in `G` (Core, `eq:label-data`): the average of the order `j` of the
minimiser, continued off `X` by the datum `V₀`. -/
def localReferenceField (m : ℕ) (hm : P.oldOrder n + m < n) (V : Data G C.toScales) :
    GField G (C.cellNum (P.oldOrder n + m)) :=
  fieldAverage C.toScales 𝔫.cubeTest.hr (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
    ((hX.localMinimiser hL 𝔫 (m + 1) V).extend V.background)

/-- **The step from `m + 1` to `m` at data with values in `G`** (Core, `def:label-data`(iii),
`eq:label-data`): on `𝖻(D_j)` the field `Ψ` of the coordinates of the stage at the reference field
`M^j(U^{ax}_X(V))`, and the data `V` on the other bonds. -/
def realStageStep (m : ℕ) (hm : P.oldOrder n + m < n)
    (B : (ℓ.stageCoordinateSets P X (P.oldOrder n + m) hm).starBonds → LieSpace 𝔫.cubeTest.hG)
    (V : Data G C.toScales) : Data G C.toScales :=
  ℓ.stageFieldData P X (P.oldOrder n + m) hm V
    (fluctCoord 𝔫.cubeTest.hG 𝔫.cubeTest.r C.L _
      ((hX.localReferenceField hL 𝔫 m hm V).cast (ℓ.cellNum_eq_of_lt hm)) B)

/-- **The data `𝖵^{(m)}_X` of the label at a real pair** (Core, `def:label-data`), from data
`V = 𝖵^{(N)}_X` and coordinates `B = (g_jB_j)_j` with values in `𝔤`, by a recursion downwards in the
stage `m`: `V` for `h + m = n`, and the step `realStageStep` from `𝖵^{(m+1)}_X` for `h + m < n`. -/
def realLabelData (V : Data G C.toScales) (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG) (m : ℕ) :
    Data G C.toScales :=
  if hm : P.oldOrder n + m < n then
    hX.realStageStep hL 𝔫 m hm (B m hm) (realLabelData V B (m + 1)) else V
termination_by n - m
decreasing_by omega

/-- **The configurations `c^{(m)}_X` of the label at a real pair** (Core, `def:label-data`(ii)). -/
def realLabelConfig (V : Data G C.toScales) (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG) (m : ℕ) :
    SupportField G (ℓ.componentSupport X) :=
  hX.localMinimiser hL 𝔫 m (hX.realLabelData hL 𝔫 V B m)

/-- **The field on `X` which the actions of the label read** (Core, `def:label`, the convention on
the supports, `def:label-data`(ii)): the configuration `c^{(m)}_X` on its support `X ∩ W⁺`, and off
`W⁺` the prescribed data of layer zero. -/
def realLabelField (V : Data G C.toScales) (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG) (m : ℕ) :
    GField G C.size :=
  (hX.realLabelConfig hL 𝔫 V B m).extend (hX.realLabelData hL 𝔫 V B m).background

theorem restrict_realLabelField (V : Data G C.toScales)
    (B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG) (m : ℕ) :
    SupportField.restrict (ℓ.componentSupport X) (hX.realLabelField hL 𝔫 V B m) =
      hX.realLabelConfig hL 𝔫 V B m :=
  SupportField.restrict_extend _ _

section Real

variable {V : Data G C.toScales} {B : ℓ.StageCoordinates P X 𝔫.cubeTest.hG} {m : ℕ}

theorem realLabelData_of_lt (hm : P.oldOrder n + m < n) : hX.realLabelData hL 𝔫 V B m =
    hX.realStageStep hL 𝔫 m hm (B m hm) (hX.realLabelData hL 𝔫 V B (m + 1)) := by
  rw [realLabelData]
  exact dite_eq_left hm

/-- At the last stage the data are the initial data. -/
theorem realLabelData_of_not_lt (hm : ¬P.oldOrder n + m < n) : hX.realLabelData hL 𝔫 V B m = V := by
  rw [realLabelData]
  exact dite_eq_right hm

end Real

/-! ### The recursion at a complex pair -/

/-- **The minimiser of the sequence `𝒮^X_m` at complex data `W`** (Core, `def:chain-pair`(ii),
`def:label-data`(ii)): the gauged move of the field of the centre `Z` by the background field at the
rows of `W` relative to the regular data of `Z`, with the numbers of `Z`. -/
def complexLocalMinimiser [NeZero N] (m : ℕ) (Z : MinimiserCentre G C.toScales)
    (W : ComplexData N C.toScales) : Config N C.size :=
  (hX.stageLocalSeq hL 𝔫 m).complexAxialMinimiser 𝔫.cubeTest.hG (ℓ.componentSupport X)
    Z.data Z.field Z.radius Z.bound (W.toLayer (hX.stageLocalSeq hL 𝔫 m))

end IsSmallOld

/-- **A real centre of the recursion of the data of the label** (Core, `def:label-data`(ii),
`lem:label-data-complex`): the data `𝖵^{(N)}_X` and the coordinates `g_jB_j` at the centre, with
values in `G` and `𝔤`, which give the regular data `𝖵^{(m)}_X[U]`; for every stage a field of the
torus, the continuation of the configuration `c^{(m)}_X[U]` at which the operators of the stage are
formed (`thm:support`); and the radius of the polydisc and the bound of `thm:background-field`.  It
gives the centre of the minimiser of every stage (`IsSmallOld.stageCentre`).  The fields are
unconstrained, as in `MinimiserCentre`; `IsSmallOld.IsBackgroundCentre` relates them. -/
structure RealCentre (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)
    {G : GaugeGroup N} (hG : G.LieInput) where
  /-- The data `𝖵^{(N)}_X[U]`. -/
  data : Data G C.toScales
  /-- The coordinates `g_jB_j`. -/
  coord : ℓ.StageCoordinates P X hG
  /-- The continuation of `c^{(m)}_X[U]` to the torus. -/
  field : ℕ → GField G C.size
  /-- The radius of the polydisc of `thm:background-field`(ii). -/
  radius : ℝ
  /-- The bound `B₆` of `thm:background-field`(ii). -/
  bound : ℝ

namespace IsSmallOld

variable [NeZero N] {P : OperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) {G : GaugeGroup N} [CompactSpace G.carrier]
  (𝔫 : StageNumbers C G) (Z : ℓ.RealCentre P X 𝔫.cubeTest.hG)

omit [NeZero N] in
/-- **The centre of the stage `m`** (Core, `def:label-data`(ii)): the regular data `𝖵^{(m)}_X[U]`,
which the recursion gives, and the continuation of `c^{(m)}_X[U]`. -/
def stageCentre (m : ℕ) : MinimiserCentre G C.toScales where
  data := hX.realLabelData hL 𝔫 Z.data Z.coord m
  field := Z.field m
  radius := Z.radius
  bound := Z.bound

/-- **`U^{ax}_X(W)` for the sequence `𝒮^X_m` and the centre `Z`** (Core, `def:label-data`(ii)), with
the regular data `𝖵^{(m)}_X[U]`. -/
def pairMinimiser (m : ℕ) (W : ComplexData N C.toScales) : Config N C.size :=
  hX.complexLocalMinimiser hL 𝔫 m (hX.stageCentre hL 𝔫 Z m) W

/-- **The data `𝖵^{(m)}_X[𝐔]` of the label in a component at a pair** (Core, `def:label-data`), from
data `W = 𝖵^{(N)}_X[𝐔]` with values in `GL_N(ℂ)` and coordinates `A = (g_jB_j)_j` with values in the
matrices, about the real centre `Z`, by a recursion downwards in the stage `m`: `W` for `h + m = n`;
for `h + m < n` the data `𝖵^{(m+1)}_X[𝐔]`, and on `𝖻(D_j)`, `j = h + m`, `eq:label-data` at the
reference field `M^j(c^{(m+1)}_X[𝐔])`. -/
def pairLabelData (W : ComplexData N C.toScales) (A : StageForms N C n P) (m : ℕ) :
    ComplexData N C.toScales :=
  if hm : P.oldOrder n + m < n then
    ℓ.complexStageData P X 𝔫.cubeTest.r (P.oldOrder n + m) hm
      (C.complexAverage (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
        (hX.pairMinimiser hL 𝔫 Z (m + 1) (pairLabelData W A (m + 1)))) (A m hm)
      (pairLabelData W A (m + 1)) else W
termination_by n - m
decreasing_by omega

/-- **The configurations `c^{(m)}_X[𝐔] = U^{ax}_X(𝖵^{(m)}_X[𝐔])`** (Core, `def:label-data`(ii)). -/
def pairLabelConfig (W : ComplexData N C.toScales) (A : StageForms N C n P) (m : ℕ) :
    Config N C.size :=
  hX.pairMinimiser hL 𝔫 Z m (hX.pairLabelData hL 𝔫 Z W A m)

variable {W : ComplexData N C.toScales} {A : StageForms N C n P} {m : ℕ}

/-- **The recursion of the data of the label** (Core, `def:label-data`(iii)): the step from `m + 1`
to `m`, with the reference field `M^j(c^{(m+1)}_X[𝐔])`. -/
theorem pairLabelData_of_lt (hm : P.oldOrder n + m < n) : hX.pairLabelData hL 𝔫 Z W A m =
    ℓ.complexStageData P X 𝔫.cubeTest.r (P.oldOrder n + m) hm
      (C.complexAverage (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
        (hX.pairLabelConfig hL 𝔫 Z W A (m + 1))) (A m hm)
      (hX.pairLabelData hL 𝔫 Z W A (m + 1)) := by
  rw [pairLabelData]
  exact dite_eq_left hm

/-- At the last stage the data are the initial data. -/
theorem pairLabelData_of_not_lt (hm : ¬P.oldOrder n + m < n) :
    hX.pairLabelData hL 𝔫 Z W A m = W := by
  rw [pairLabelData]
  exact dite_eq_right hm

/-- **`eq:label-data`** (Core, `def:label-data`(iii)): on a bond of `𝖻(D_j)`, `j = h + m`,
`𝖵^{(m)}_X[𝐔] = exp(i[g_jCB_j - hD̃(g_jCB_j)]) M^j(c^{(m+1)}_X[𝐔])`. -/
theorem pairLabelData_apply_of_mem (hm : P.oldOrder n + m < n)
    {b : Fin 4 × Site (C.cellNum (P.oldOrder n + m))}
    (hb : b ∈ ℓ.stageFineBonds P X (P.oldOrder n + m) hm) :
    hX.pairLabelData hL 𝔫 Z W A m (P.oldOrder n + m) b.1 b.2 =
      linearisedMove 𝔫.cubeTest.r C.L (ℓ.stageCoarseBonds P X (P.oldOrder n + m) hm)
        ((C.complexAverage (P.oldOrder n + m) (hm.trans_le ℓ.ord_le).le
          (hX.pairLabelConfig hL 𝔫 Z W A (m + 1))).cast (ℓ.cellNum_eq_of_lt hm)) (A m hm) b.1
        (b.2.cast (ℓ.cellNum_eq_of_lt hm)) := by
  rw [hX.pairLabelData_of_lt hL 𝔫 Z hm, complexStageData_of_mem hb]

/-- **On the bonds of the layers of `𝒮^X_m` which are bonds of the same layer of `𝒮^X_{m+1}` the
data are those of the stage `m + 1`** (Core, `def:label-data`(iii)): the bonds of `𝖻(D_j)` are not
bonds of the layer `j` of the `(m+1)`-th sequence (`stageFineBonds_eq`). -/
theorem pairLabelData_apply_of_mem_layerBonds {i : ℕ} {hi : i ≤ C.k}
    {b : Fin 4 × Site (C.cellNum i)} (hb : b ∈ (hX.stageSeq hL (m + 1)).layerBonds i hi) :
    hX.pairLabelData hL 𝔫 Z W A m i b.1 b.2 = hX.pairLabelData hL 𝔫 Z W A (m + 1) i b.1 b.2 := by
  by_cases hm : P.oldOrder n + m < n
  · rw [hX.pairLabelData_of_lt hL 𝔫 Z hm]
    rcases eq_or_ne i (P.oldOrder n + m) with rfl | hne
    · refine complexStageData_of_notMem fun h ↦ ?_
      rw [hX.stageFineBonds_eq hL hm] at h
      exact (Finset.mem_sdiff.1 h).2 hb
    · rw [complexStageData_of_ne hne]
  · rw [hX.pairLabelData_of_not_lt hL 𝔫 Z hm, hX.pairLabelData_of_not_lt hL 𝔫 Z (by omega)]

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
