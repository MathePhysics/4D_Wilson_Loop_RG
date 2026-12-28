module

public import CoreLean.WilsonLoop.Core.ComplexData
public import CoreLean.WilsonLoop.Core.ComplexValuedData
public import CoreLean.WilsonLoop.Core.StageChangeOfVariables
public import CoreLean.WilsonLoop.Core.TorusMovedField
public import CoreLean.WilsonLoop.Core.UnitAverageLocality

/-!
# The data of a stage at a complex reference field

In the recursion of the data of the label (`def:label-data` of the Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`) the data on the bonds `𝖻(D_j)` of a stage are
`exp(i[CB - hD̃(CB)]) F` (`eq:label-data`), with the objects of the setting of the coordinates of
the stage at a reference field `F` with values in `GL_N(ℂ)` and `B = g_jB_j`.  This file gives this
move of a configuration of the unit lattice, the data of a stage formed with it, and proves that at
a gauge field and coordinates with values in `𝔤` they are the data with the field `Ψ` of
`thm:fluctuation-coordinates` (`eq:preparatory-field`).

## Main definitions

* `CoreLean.WilsonLoop.linearisedMove`: the configuration `e^{i[CB - hD̃(CB)]} V` for a form `B`
  with values in the matrices and a configuration `V` with values in `GL_N(ℂ)`.
* `CoreLean.WilsonLoop.Label.complexStageData`: data with `eq:label-data` on `𝖻(D_j)`.

## Main statements

* `CoreLean.WilsonLoop.linearisedMove_apply_congr`, `Label.complexStageData_congr`: the bonds at
  which the reference field is read, those of `𝖻'` and of the blocks of the bonds of `𝖼'`.
* `CoreLean.WilsonLoop.GField.toConfig_glue_fluctCoord`: for a gauge field `V` and a form `B` with
  values in `𝔤`, `linearisedMove` is the field `Ψ`.
* `CoreLean.WilsonLoop.Label.IsSmallOld.toComplex_stageFieldData`: the same for the data of a stage.

## Implementation notes

* The coordinates `B` are a form on the whole unit lattice with values in the matrices, since
  `lem:label-data-complex` takes them in `𝔤^c`; for coordinates on `𝖻'^* = D*_j` with values in `𝔤`
  it is their extension by zero (`lieForm`).

## References

* Core `def:label-data`, `eq:label-data`, `def:coordinate-setting`, `prop:unit-linearising`,
  `eq:fluctuation-coordinates`, `lem:stage-coordinates`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

namespace WilsonLoop

open AverageHolo GaugeGroup

/-! ### The move of a configuration by the linearising transformation -/

section LinearisedMove

variable {m : ℕ} {r : ℝ} {L : ℕ} [NeZero (L * m)]

variable (r L) in
/-- **The configuration `e^{i[CB - hD̃(CB)]} V`** (Core, `eq:label-data`) for a configuration `V` of
the unit lattice with values in `GL_N(ℂ)` and a form `B` with values in the matrices: the move of
`V` by the linearising transformation of `CB`, with the maps `C`, `h`, `D̃` of `def:unit-average`
and `prop:unit-linearising` at `V` and the bonds `cs` of the block lattice. -/
def linearisedMove (cs : Finset (Fin 4 × Site m)) (V : Config N (L * m)) (B : Form1 N (L * m)) :
    Config N (L * m) :=
  moveC V (unitLinearising r L V cs (unitProj r L V cs B))

/-- **The move at a bond reads the configuration at the bond and on the blocks of `𝖼'`** (Core,
`def:coordinate-setting`: the objects of a setting read `V^ref` on `𝖻' ∪ 𝖿'`). -/
theorem linearisedMove_apply_congr [NeZero m] (hL : Odd L) (hm : 3 ≤ m)
    {cs : Finset (Fin 4 × Site m)} {V V' : Config N (L * m)} {B : Form1 N (L * m)} {σ : Fin 4}
    {w : Site (L * m)} (hb : V σ w = V' σ w)
    (h : ∀ c ∈ cs, ∀ b ∈ Form1.bondsIn (blockPair L c.1 c.2), V b.1 b.2 = V' b.1 b.2) :
    linearisedMove r L cs V B σ w = linearisedMove r L cs V' B σ w := by
  have hV c (hc : c ∈ cs) σ' w' (h₁ : blockPair L c.1 c.2 w')
      (h₂ : blockPair L c.1 c.2 (w' + unit _ σ')) : V σ' w' = V' σ' w' := h c hc (σ', w') ⟨h₁, h₂⟩
  simp only [linearisedMove, moveC, hb]
  rw [unitLinearising_unitProj_apply_congr r hL hm (fun c hc _ ↦ hV c hc) rfl
    fun _ _ _ _ _ _ _ ↦ rfl]

/-- **At a gauge field and a form with values in `𝔤` the move is the field `Ψ`** of the coordinates
(Core, `eq:fluctuation-coordinates`, `eq:label-data`): `e^{iB'(B̃)} V` on `𝖻'`, completed by `V`,
for `V` a setting of the coordinates and `‖CB̃‖ ≤ a_7`. -/
theorem GField.toConfig_glue_fluctCoord {G : GaugeGroup N} {hG : G.LieInput} (hr : G.IsLogRadius r)
    (hL : Odd L) (hm : 2 ≤ m) {S : CoordinateSets L m} {F : Config N (L * m)}
    {V : GField G (L * m)} (hV : IsCoordinateSetting G r S F V.toConfig)
    {B : S.starBonds → LieSpace hG}
    (hB : ‖unitProj r L V.toConfig S.coarse (lieForm hG S.starBonds B)‖ ≤ unitFixedRadius r L) :
    (GField.glue S.fine (fluctCoord hG r L S V B) V).toConfig =
      linearisedMove r L S.coarse V.toConfig (lieForm hG S.starBonds B) := by
  rw [GField.glue_fluctCoord, GField.toConfig_move,
    (IsRealCoordinateSetting.of_gField hV).lieForm_linearisedField hr hL hm hB]
  rfl

end LinearisedMove

namespace Label

variable {C : CubeSystem} {n : ℕ} {ℓ : Label C n}

/-! ### The data of one stage -/

section Stage

variable (ℓ) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx)

open Classical in
/-- **The data of a stage at a complex reference field** (Core, `def:label-data`(iii),
`eq:label-data`): `exp(i[CB - hD̃(CB)]) F` on the bonds of `𝖻(D_j)`, with the setting of the
coordinates of the stage at the reference field `F` of `T^{(j)}`, and the data `W` on the other
bonds; `B` is the form `g_jB_j` on the unit lattice of `T^{(j+1)}`. -/
def complexStageData (r : ℝ) (j : ℕ) (hj : j < n) (F : Config N (C.cellNum j))
    (B : Form1 N (C.L * C.cellNum (j + 1))) (W : ComplexData N C.toScales) :
    ComplexData N C.toScales :=
  Function.update W j fun μ y ↦ if (μ, y) ∈ ℓ.stageFineBonds P X j hj then
    linearisedMove r C.L (ℓ.stageCoarseBonds P X j hj) (F.cast (ℓ.cellNum_eq_of_lt hj)) B μ
      (y.cast (ℓ.cellNum_eq_of_lt hj)) else W j μ y

variable {ℓ P X} {r : ℝ} {j : ℕ} {hj : j < n} {F F' : Config N (C.cellNum j)}
  {B : Form1 N (C.L * C.cellNum (j + 1))} {W : ComplexData N C.toScales}

theorem complexStageData_of_ne {i : ℕ} (hi : i ≠ j) :
    ℓ.complexStageData P X r j hj F B W i = W i :=
  Function.update_of_ne hi _ _

theorem complexStageData_of_mem {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∈ ℓ.stageFineBonds P X j hj) : ℓ.complexStageData P X r j hj F B W j b.1 b.2 =
      linearisedMove r C.L (ℓ.stageCoarseBonds P X j hj) (F.cast (ℓ.cellNum_eq_of_lt hj)) B b.1
        (b.2.cast (ℓ.cellNum_eq_of_lt hj)) := by
  simp [complexStageData, hb]

theorem complexStageData_of_notMem {b : Fin 4 × Site (C.cellNum j)}
    (hb : b ∉ ℓ.stageFineBonds P X j hj) :
    ℓ.complexStageData P X r j hj F B W j b.1 b.2 = W j b.1 b.2 := by
  simp [complexStageData, hb]

/-- **The data of a stage read the reference field on `𝖻(D_j)` and on the blocks of the bonds of
`𝖼(D_j)`**, the bonds `𝖻' ∪ 𝖿'` of the setting. -/
theorem complexStageData_congr
    (h : ∀ b ∈ ℓ.stageFineBonds P X j hj, F b.1 b.2 = F' b.1 b.2)
    (h' : ∀ c ∈ ℓ.stageCoarseBonds P X j hj, ∀ b ∈ Form1.bondsIn (blockPair C.L c.1 c.2),
      F.cast (ℓ.cellNum_eq_of_lt hj) b.1 b.2 = F'.cast (ℓ.cellNum_eq_of_lt hj) b.1 b.2) :
    ℓ.complexStageData P X r j hj F B W = ℓ.complexStageData P X r j hj F' B W := by
  have h3 : 3 ≤ C.cellNum (j + 1) := C.three_le_cellNum_succ (hj.trans_le ℓ.ord_le)
  have : NeZero (C.cellNum (j + 1)) := ⟨by omega⟩
  funext i
  rcases eq_or_ne i j with rfl | hi
  · funext μ y
    by_cases hb : (μ, y) ∈ ℓ.stageFineBonds P X i hj
    · rw [complexStageData_of_mem (b := (μ, y)) hb, complexStageData_of_mem (b := (μ, y)) hb]
      refine linearisedMove_apply_congr C.odd_L h3 ?_ h'
      rw [Config.cast_apply_cast, Config.cast_apply_cast]
      exact h _ hb
    · rw [complexStageData_of_notMem (b := (μ, y)) hb, complexStageData_of_notMem (b := (μ, y)) hb]
  · rw [complexStageData_of_ne hi, complexStageData_of_ne hi]

section Real

variable {G : GaugeGroup N} {V : Data G C.toScales}
  {v : (ℓ.stageCoordinateSets P X j hj).fine → G.carrier}

/-- The data `stageFieldData` at a bond of `𝖻' = 𝖻(D_j)`. -/
theorem stageFieldData_apply_of_mem {μ : Fin 4} {y : Site (C.cellNum j)}
    (h : (μ, y.cast (ℓ.cellNum_eq_of_lt hj)) ∈ (ℓ.stageCoordinateSets P X j hj).fine) :
    ℓ.stageFieldData P X j hj V v j μ y = v ⟨_, h⟩ :=
  (GField.cast_apply_cast (ℓ.cellNum_eq_of_lt hj) _ μ y).symm.trans <|
    (congrFun₂ cast_stageFieldData_self _ _).trans (GField.glue_of_mem h)

/-- The data `stageFieldData` off `𝖻' = 𝖻(D_j)`. -/
theorem stageFieldData_apply_of_notMem {μ : Fin 4} {y : Site (C.cellNum j)}
    (h : (μ, y.cast (ℓ.cellNum_eq_of_lt hj)) ∉ (ℓ.stageCoordinateSets P X j hj).fine) :
    ℓ.stageFieldData P X j hj V v j μ y = V j μ y :=
  (GField.cast_apply_cast (ℓ.cellNum_eq_of_lt hj) _ μ y).symm.trans <|
    (congrFun₂ cast_stageFieldData_self _ _).trans <|
      (GField.glue_of_notMem h).trans (GField.cast_apply_cast (ℓ.cellNum_eq_of_lt hj) _ μ y)

/-- **At a gauge field and coordinates with values in `𝔤` the data of a stage are the data with the
field `Ψ` on `𝖻(D_j)`** (Core, `eq:preparatory-field` and `eq:label-data`). -/
theorem IsSmallOld.toComplex_stageFieldData {hG : G.LieInput} (hX : ℓ.IsSmallOld P X)
    (hr : G.IsLogRadius r) {F : GField G (C.cellNum j)} {F₀ : Config N (C.L * C.cellNum (j + 1))}
    (hF : IsCoordinateSetting G r (ℓ.stageCoordinateSets P X j hj) F₀
      (F.cast (ℓ.cellNum_eq_of_lt hj)).toConfig)
    {B : (ℓ.stageCoordinateSets P X j hj).starBonds → LieSpace hG}
    (hB : ‖unitProj r C.L (F.cast (ℓ.cellNum_eq_of_lt hj)).toConfig (ℓ.stageCoarseBonds P X j hj)
      (lieForm hG _ B)‖ ≤ unitFixedRadius r C.L) :
    (ℓ.stageFieldData P X j hj V (fluctCoord hG r C.L _ (F.cast (ℓ.cellNum_eq_of_lt hj))
      B)).toComplex = ℓ.complexStageData P X r j hj F.toConfig (lieForm hG _ B) V.toComplex := by
  have h3 : 3 ≤ C.cellNum (j + 1) := C.three_le_cellNum_succ (hj.trans_le ℓ.ord_le)
  have key := (GField.toConfig_glue_fluctCoord hr C.odd_L (by omega) hF hB).trans
    (congrArg (linearisedMove r C.L _ · _) (GField.toConfig_cast ..))
  have hmem (μ y) : (μ, y) ∈ ℓ.stageFineBonds P X j hj ↔ (μ, y.cast (ℓ.cellNum_eq_of_lt hj)) ∈
      (ℓ.stageCoordinateSets P X j hj).fine := by
    rw [hX.fine_stageCoordinateSets]
    exact (Finset.mem_map' _).symm
  funext i
  rcases eq_or_ne i j with rfl | hi
  · funext μ y
    by_cases hb : (μ, y) ∈ ℓ.stageFineBonds P X i hj
    · have hb' := (hmem μ y).1 hb
      rw [complexStageData_of_mem (b := (μ, y)) hb]
      exact (congrArg Subtype.val ((stageFieldData_apply_of_mem hb').trans
        (GField.glue_of_mem hb').symm)).trans (congrFun₂ key μ _)
    · rw [complexStageData_of_notMem (b := (μ, y)) hb]
      exact congrArg Subtype.val (stageFieldData_apply_of_notMem (mt (hmem μ y).2 hb))
  · rw [complexStageData_of_ne hi]
    exact congrArg GField.toConfig (stageFieldData_of_ne hi)

end Real

end Stage

end Label

end WilsonLoop

end CoreLean
