module

public import CoreLean.WilsonLoop.Core.ConstructionROperation
public import CoreLean.WilsonLoop.Core.StepHaarBlock

/-!
# The Haar distributed data of the components which the operation leaves untreated

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`,
`thm:r-operation`(v)) gives a component `Y` of the new region of large fields the fields of `Y` in
the old term and the field `V_n` on the bonds of `Y` on which it is a new field, with the measure
`τ_Y` of the old fields times the measure of `V_n` on these bonds and a density.  For a component
which the operation does not treat there are no such bonds and no density: the measure of `Y` is the
old `τ_Y` (`ROperationData.fieldMeasure_of_notMem_treated`).  So the Haar distributed data of `Y`
(`DensityTerm.ComponentForm.HaarBlock`) stay Haar distributed in the new term, on the bonds of the
scales below `n`, where the operation does not change the data (`ROperationData.rHaarBlock`).

The stages of a later operation (`def:step-operation`, `lem:stage-coordinates`(iii)) integrate such
data against the Haar measure; the plan is to carry the blocks which the steps build
(`Core/StepHaarBlock.lean`) through the operations of the run to the components which the stages
treat.

## Main definitions

* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.ROperationData.rHaarBlock`: the block of an
  untreated component in the term of the operation, from its block in the old term.
* `CoreLean.WilsonLoop.Density.rCoreMeanHaarBlockOn`: the same for the terms of `𝐑ϱ`.

## Main statements

* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.ROperationData.fieldMeasure_of_notMem_treated`:
  the measure of the fields of an untreated component is its reference measure, `τ_Y` times the
  measure of the field `V_n` on no bond.

## References

* Core, `def:r-operation`, `thm:r-operation`(v), `def:density`(iv), `def:step-operation`,
  `lem:stage-coordinates`(iii).
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

section Measure

variable {t : DensityTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  (D : f.ROperationData P) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) {ρ : t.label.RChoice}

/-- **The measure of the fields of an untreated component is its reference measure** (Core,
`thm:r-operation`(v)): the operation puts no density on the fields of a component outside `𝒳`. -/
theorem fieldMeasure_of_notMem_treated {Y : Finset (C.pi n t.label.ord_le).Idx}
    (hY : Y ∉ ρ.treated) : D.fieldMeasure 𝔫 r s ρ Y = f.refMeasure P ρ r Y := by
  have hY' : Y ∉ ρ.treated \ ρ.first := fun h ↦ hY (mem_sdiff.1 h).1
  simp [fieldMeasure, fieldDensity, hY']

end Measure

variable [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) {ρ : t.label.RChoice}
  {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond}

/-- The measure of the fields of an untreated component of the new term is `τ_Y` times the
measure of the field `V_n` on no bond. -/
theorem measurePreserving_rCoreForm_τ {Y : Finset (C.pi n t.label.ord_le).Idx}
    (hY : Y ∉ ρ.treated) :
    MeasurePreserving (MeasurableEquiv.refl (f.RField P ρ Y)) ((D.rCoreForm hL 𝔫 r s c 𝔱 ρ).τ Y)
      ((f.τ Y).prod (Measure.piDiracOn {b | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1
        (haar G))) := by
  rw [show (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).τ Y = D.fieldMeasure 𝔫 r s ρ Y from rfl,
    D.fieldMeasure_of_notMem_treated 𝔫 r s hY]
  exact .id _

/-- The components of the new term are the components of `τ_t` outside `𝒳₁`
(`Label.mem_largeComponents_rLabel`). -/
theorem mem_largeComponents_rCoreTerm {X : Finset (C.pi n t.label.ord_le).Idx} :
    X ∈ (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label.largeComponents ↔
      X ∈ t.label.largeComponents ∧ X ∉ ρ.first :=
  Label.mem_largeComponents_rLabel

/-- **On the bonds of the scales below `n` the data of the new term are those of `τ_t`** at
`basePoint`: the operation changes the data on the layer `n` only (`Label.RChoice.newData`). -/
theorem toBond_data_rCoreTerm_of_lt (y : f.RSpace P hL ρ) {b : C.toScales.Bond} (hb : b.1 < n) :
    ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).data y).toBond b = (t.data (D.basePoint y)).toBond b := by
  rw [Data.toBond_apply, data_rCoreTerm, Label.RChoice.newData_of_ne hb.ne]
  rfl

omit [NeZero N] in
/-- **The fields of a component outside `𝒳₁` at `basePoint`** are those which the new term keeps. -/
theorem split_basePoint_snd_of_notMem (y : f.RSpace P hL ρ) {X : Finset (C.pi n t.label.ord_le).Idx}
    (hX : X ∈ t.label.largeComponents) (h : X ∉ ρ.first) :
    (f.split (D.basePoint y)).2 ⟨X, hX⟩ =
      (y.2 ⟨X, Label.mem_largeComponents_rLabel.2 ⟨hX, h⟩⟩).1 := by
  simp only [basePoint, split_fibrePoint, RFields.join, RFields.joinAt_of_notMem _ _ _ h,
    RFields.keptField]

/-- **The Haar distributed data of an untreated component in the term of the operation** (Core,
`def:r-operation`, `thm:r-operation`(v)): a component `Y` of the new label outside `𝒳` keeps its
fields and their measure `τ_Y`, and on the bonds of the scales below `n` the new data are the old
ones, so a block of `Y` in the old term on such bonds is a block of `Y` in the new term. -/
def rHaarBlock {Y : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label.largeComponents} (hY : Y.1 ∉ ρ.treated)
    (B : f.HaarBlock ⟨Y.1, ((D.mem_largeComponents_rCoreTerm hL 𝔫 r s c 𝔱).1 Y.2).1⟩ κ bond)
    (hb : ∀ k, (bond k).1 < n) : (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).HaarBlock Y κ bond where
  factor := (B.factor.prod _).comp (.refl _) (D.measurePreserving_rCoreForm_τ hL 𝔫 r s c 𝔱 hY)
  data_eq y k := by
    have hY' := ((D.mem_largeComponents_rCoreTerm hL 𝔫 r s c 𝔱).1 Y.2).2
    rw [D.toBond_data_rCoreTerm_of_lt hL 𝔫 r s c 𝔱 y (hb k), B.data_eq,
      D.split_basePoint_snd_of_notMem hL y _ hY']
    rfl

@[simp]
theorem rHaarBlock_factor_equiv_apply_fst {Y : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label.largeComponents}
    (hY : Y.1 ∉ ρ.treated)
    (B : f.HaarBlock ⟨Y.1, ((D.mem_largeComponents_rCoreTerm hL 𝔫 r s c 𝔱).1 Y.2).1⟩ κ bond)
    (hb : ∀ k, (bond k).1 < n) (φ : f.RField P ρ Y) :
    ((D.rHaarBlock hL 𝔫 r s c 𝔱 hY B hb).factor.equiv φ).1 = (B.factor.equiv φ.1).1 :=
  rfl

end DensityTerm.ComponentForm.ROperationData

/-! ### The terms of `𝐑ϱ` -/

namespace Density

variable [NeZero N] {ϱ : Density C G n} {F : ∀ i, (ϱ.term i).ComponentForm} {P : ROperationParams}
  {J : Set ϱ.Index} {D : ∀ i : J, (F i).ROperationData P} {S : ϱ.ComponentSets} {hL : 28 ≤ C.L}
  {𝔫 : StageNumbers C G} {s : ℝ} {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales}
  {κ : Type} [Fintype κ] {bond : κ → C.toScales.Bond}

/-- **The Haar distributed data of an untreated component of a term of `𝐑ϱ`** (Core,
`def:r-operation`, `thm:r-operation`(v)): those of the component in the term of `ϱ`
(`ROperationData.rHaarBlock`), on the bonds of the scales below `n`; the weight of the orientations
changes neither the fields nor the data. -/
def rCoreMeanHaarBlockOn (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index)
    {Y : ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).label.largeComponents}
    (hY : Y.1 ∉ p.2.2.choice.treated)
    (B : (F p.1).HaarBlock ⟨Y.1, (Label.mem_largeComponents_rLabel
      (hLR := C.lt_L_mul_R_of_le_L hL n)).1 Y.2 |>.1⟩ κ bond)
    (hb : ∀ k, (bond k).1 < n) : (rCoreMeanFormOn D S hL 𝔫 s c 𝔱 p).HaarBlock Y κ bond :=
  ((D p.1).rHaarBlock hL 𝔫 p.2.1.extend s c 𝔱 hY B hb).mulIntegrand _ _

end Density

end WilsonLoop

end CoreLean
