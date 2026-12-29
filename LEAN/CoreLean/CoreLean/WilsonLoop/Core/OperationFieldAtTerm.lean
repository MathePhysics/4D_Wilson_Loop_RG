module

public import CoreLean.WilsonLoop.Core.AveragedData
public import CoreLean.WilsonLoop.Core.ChainNewLabelBackground
public import CoreLean.WilsonLoop.Core.ChainOperationField
public import CoreLean.WilsonLoop.ForMathlib.Logic.Function.PiecewiseFamily
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableOrConstNe

/-!
# The fields after an operation at the integrals over the old fields

After the operation `𝐑` the integrand of a term is an integral over the old fields of the components
of the first class (Core, `lem:r-term`, `eq:r-term`; `Continuum Limit Drafts/BALABAN_CORE.tex`).  At
a new field `y` and coordinates `β` at which the factors do not vanish, the results on the chain
need a field `V_n` after the operation (`Label.RChoice.IsOperationField`): it is `V''` off the
boxes, and the weights `w^r_X(V_n)` do not vanish.

The density of a box of the first class is `w^r_X/𝒩^r_X` at the field in the gauge of the tree
`G_r`, since `ν̄_X` averages over the gauge transformations of the points of the box
(`def:box-weight`(iii)).  So the weight does not vanish at the new field after a gauge
transformation `u` which is `1` off the boxes of the first class.  The tests of the relic regions
and the test function of the new label do not change under `u`.  This file constructs `u` and proves
these properties, with the bound of the plaquettes of the new background there.

## Main definitions

* `Label.RChoice.firstBoxGauge`: the transformation `u` into the gauges of the boxes of the first
  class.

## Main statements

* `Label.RChoice.operationTestsPass_smul_firstBoxGauge`: `u` keeps the tests of the relic regions.
* `CoreTerm.HasAveragedData.chainOldData_eq`: near `𝒵` the data `V''` of a term are its block field.
* `DensityTerm.ComponentForm.ROperationData.isOperationField_smul`: `u • V_n` is a field after the
  operation for the data of the old field.
* `DensityTerm.ComponentForm.ROperationData.labelTest_newData_smul`: `χ_n(Ω'_n)` at the new data.
* `DensityTerm.ComponentForm.ROperationData.layerPlaquettesLE_of_chainNewMember`: the bound
  `eq:layer-plaquettes-all` for the new background at `u • V_n`.

## References

* Core, `def:box-weight`, `eq:box-density`, `lem:r-term`, `eq:r-term`, `def:history`(iii),
  `prop:history-regular`(ii), `lem:component-hypotheses`(ii).
-/

@[expose] public section

open Finset MeasureTheory

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem} {n : ℕ}

/-! ### The gauges of the boxes of the first class -/

namespace Label.RChoice

variable {ℓ : Label C n} {P : ROperationParams} {ρ : ℓ.RChoice}
  {R : Finset (C.pi n ℓ.ord_le).Idx → SignedPerm (Fin 4)} {V W : GField G (C.cellNum n)}
  {X Y : Finset (C.pi n ℓ.ord_le).Idx} {b : Fin 4 × Site (C.cellNum n)}

variable (P ρ R) in
/-- **The transformation of `V` into the gauges of the trees `G_r` of the boxes of the first class**
(Core, `def:box-weight`(iii)): `Label.boxGauge` at the points of the box of a component of the first
class, and `1` at the other points. -/
def firstBoxGauge (V : GField G (C.cellNum n)) : GaugeTransform G.carrier (C.cellNum n) :=
  .ofFun <| Function.piecewiseFamily (fun X y ↦ X ∈ ρ.first ∧ y ∈ ℓ.treatedBoxPoints P X)
    (fun X y ↦ ℓ.boxGauge P X (R X) V y) 1

/-- The values of `firstBoxGauge`, as a function defined piecewise by the family of the boxes. -/
theorem firstBoxGauge_eq (y : Site (C.cellNum n)) : ρ.firstBoxGauge P R V y =
    Function.piecewiseFamily (fun X y ↦ X ∈ ρ.first ∧ y ∈ ℓ.treatedBoxPoints P X)
      (fun X y ↦ ℓ.boxGauge P X (R X) V y) 1 y :=
  rfl

/-- At the points of a component of the first class it is the gauge of its box. -/
theorem firstBoxGauge_apply (hρ : ρ.TreatsSmallOld P.toOperationParams) (hX : X ∈ ρ.first)
    {y : Site (C.cellNum n)}
    (hy : (C.cells n ℓ.ord_le).centre y ∈ (C.pi n ℓ.ord_le).unionSites X) :
    ρ.firstBoxGauge P R V y = ℓ.boxGauge P X (R X) V y := by
  rw [firstBoxGauge_eq]
  by_cases h : y ∈ ℓ.treatedBoxPoints P X
  · refine Function.piecewiseFamily_of_unique ⟨hX, h⟩ fun Y hY ↦ by_contra fun hne ↦ ?_
    have hY' := hρ Y (ρ.first_subset hY.1)
    exact disjoint_left.1 (hY'.disjoint_unionSites (hρ X (ρ.first_subset hX)) hne)
      (hY'.treatedBox_subset_unionSites (CubeGrid.mem_pointsIn.1 hY.2)) hy
  · refine (Function.piecewiseFamily_of_forall_not fun Y hY ↦ ?_).trans
      (boxGauge_mem_trivialOff V y h).symm
    have hY' := hρ Y (ρ.first_subset hY.1)
    refine disjoint_left.1 (hY'.disjoint_unionSites (hρ X (ρ.first_subset hX)) ?_)
      (hY'.treatedBox_subset_unionSites (CubeGrid.mem_pointsIn.1 hY.2)) hy
    rintro rfl
    exact h hY.2

theorem firstBoxGauge_apply_of_notMem {y : Site (C.cellNum n)}
    (hy : ∀ X ∈ ρ.first, y ∉ ℓ.treatedBoxPoints P X) : ρ.firstBoxGauge P R V y = 1 := by
  rw [firstBoxGauge_eq]
  exact Function.piecewiseFamily_of_forall_not fun X h ↦ hy X h.1 h.2

/-- On the bonds in a component of the first class it acts as the gauge of its box. -/
theorem firstBoxGauge_smul_of_mem (hρ : ρ.TreatsSmallOld P.toOperationParams) (hX : X ∈ ρ.first)
    (hb : b ∈ C.bondsWithin n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites X)) :
    (ρ.firstBoxGauge P R V • V) b.1 b.2 = (ℓ.boxGauge P X (R X) V • V) b.1 b.2 := by
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb
  rw [GaugeTransform.smul_apply, GaugeTransform.smul_apply]
  exact congrArg₂ (fun a c ↦ a * V b.1 b.2 * c⁻¹) (firstBoxGauge_apply hρ hX h₁)
    (firstBoxGauge_apply hρ hX h₂)

/-- On the bonds with no end in a box of the first class it does not change a field. -/
theorem firstBoxGauge_smul_of_notMem (hb : ∀ X ∈ ρ.first, b ∉ ℓ.treatedBoxBonds P X) :
    (ρ.firstBoxGauge P R V • W) b.1 b.2 = W b.1 b.2 := by
  have h₁ : ρ.firstBoxGauge P R V b.2 = 1 := firstBoxGauge_apply_of_notMem fun X hX h ↦
    hb X hX (Scales.mem_bondsMeeting.2 (.inl (CubeGrid.mem_pointsIn.1 h)))
  have h₂ : ρ.firstBoxGauge P R V (b.2 + unit _ b.1) = 1 := firstBoxGauge_apply_of_notMem
    fun X hX h ↦ hb X hX (Scales.mem_bondsMeeting.2 (.inr (CubeGrid.mem_pointsIn.1 h)))
  rw [GaugeTransform.smul_apply]
  refine (congrArg₂ (fun a c ↦ a * W b.1 b.2 * c⁻¹) h₁ h₂).trans ?_
  simp

/-- On the bonds with an end in a component of the second class it does not change a field. -/
theorem firstBoxGauge_smul_of_mem_bondsMeeting (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hY : Y ∈ ρ.treated \ ρ.first)
    (hb : b ∈ C.bondsMeeting n ℓ.ord_le ((C.pi n ℓ.ord_le).unionSites Y)) :
    (ρ.firstBoxGauge P R V • W) b.1 b.2 = W b.1 b.2 := by
  obtain ⟨hY, hYf⟩ := mem_sdiff.1 hY
  refine firstBoxGauge_smul_of_notMem fun X hX h ↦ ?_
  have hX' := hρ X (ρ.first_subset hX)
  exact hYf (eq_of_mem_regionBonds hX'.mem_largeComponents (hρ Y hY).mem_largeComponents
    (hX'.treatedBoxBonds_subset_regionBonds h) hb ▸ hX)

/-- **The gauges of the boxes of the first class keep the tests of the relic regions** (Core,
`def:history`(iii)(c)), which read the field near the components of the second class. -/
theorem operationTestsPass_smul_firstBoxGauge [CompactSpace G.carrier] {H : HistoryNumbers C G}
    (hρ : ρ.TreatsSmallOld P.toOperationParams) :
    H.OperationTestsPass ρ (ρ.firstBoxGauge P R V • W) ↔ H.OperationTestsPass ρ W :=
  forall₂_congr fun _ hY ↦ HistoryNumbers.relicTestsPass_congr fun _ hb ↦
    firstBoxGauge_smul_of_mem_bondsMeeting hρ hY hb

end Label.RChoice

variable [CompactSpace G.carrier] {t : CoreTerm C G n}

/-- **Near `𝒵` the data `V''` of a term with averaged data are its block field** (Core,
`def:successive-sequences`(ii), `def:step-regions`): the stages change nothing. -/
theorem CoreTerm.HasAveragedData.chainOldData_eq {κ : ℝ} {hr : G.IsLogRadius κ}
    (ht : t.HasAveragedData hr) {Q : OperationParams}
    {𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)} (h𝒳 : t.label.AreSmallOld Q 𝒳) (x : t.Field)
    {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ C.bondsMeeting n t.label.ord_le (t.label.treatedRegion 𝒳)) :
    t.label.chainOldData Q 𝒳 hr (t.data x) n b.1 b.2 = t.toBlock x b.1 b.2 := by
  obtain ⟨X, hX, hbX⟩ : ∃ X ∈ 𝒳, b ∈ C.bondsMeeting n t.label.ord_le
      ((C.pi n t.label.ord_le).unionSites X) := by
    rcases Scales.mem_bondsMeeting.1 hb with h | h <;>
      obtain ⟨X, hX, h⟩ := Label.mem_treatedRegion.1 h
    exacts [⟨X, hX, Scales.mem_bondsMeeting.2 (.inl h)⟩,
      ⟨X, hX, Scales.mem_bondsMeeting.2 (.inr h)⟩]
  rw [Label.AreSmallOld.chainOldData_of_mem_bondsMeeting h𝒳 hX _ hbX,
    (ht.hasAveragedData _).stageData_eq, ht.data_self]

/-! ### The field after the operation at the coordinates of the old fields -/

namespace DensityTerm.ComponentForm.ROperationData

open Label

variable {f : t.ComponentForm} {P : ROperationParams} {D : f.ROperationData P}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ} {ρ : t.label.RChoice}
  {y : f.RSpace P hL ρ} {β : D.RCoord ρ}

/-- **The weight of the box of a treated component does not vanish at `u • V_n`** (Core,
`eq:box-density`, `def:r-operation`), where the factors of the integrand of the new term do not. -/
theorem boxWeight_smul_ne_zero (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hy : D.rFactor hL 𝔫 r s y β ≠ 0) {X : Finset (C.pi n t.label.ord_le).Idx}
    (hX : X ∈ ρ.treated) :
    t.label.boxWeight P X 𝔫 (r X) s (ρ.firstBoxGauge P r (D.rBlock y) • D.rBlock y) ≠ 0 := by
  have h₁ := left_ne_zero_of_mul hy
  by_cases hXf : X ∈ ρ.first
  · have h₂ := prod_ne_zero_iff.1 (right_ne_zero_of_mul h₁) X hXf
    rw [boxWeight_congr (hρ X hX) fun b hb ↦ RChoice.firstBoxGauge_smul_of_mem hρ hXf
      (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb)]
    exact (div_ne_zero_iff.1 (apply_ne_of_measurableOrConst_ne
      (f := t.label.boxDensity P X 𝔫 (r X) s) h₂)).1
  · have hY := mem_sdiff.2 ⟨hX, hXf⟩
    have h₃ := (relicIndicator_ne_zero_iff.1 (left_ne_zero_of_mul (left_ne_zero_of_mul h₁))
      ⟨X, Label.mem_largeComponents_rLabel.2 ⟨ρ.treated_subset hX, hXf⟩⟩).1
    change D.fieldDensity 𝔫 r s ρ X _ ≠ 0 at h₃
    rw [fieldDensity, dite_eq_left hY, D.relicBlock_eq_relicField y ⟨X, _⟩ hY,
      Label.relicDensity_relicField (hρ X hX)] at h₃
    rw [boxWeight_congr (hρ X hX) fun b hb ↦ RChoice.firstBoxGauge_smul_of_mem_bondsMeeting hρ hY
      (Scales.bondsWithin_subset_bondsMeeting _ (Scales.mem_bondsWithin_iff_mem_bondsIn.2 hb))]
    exact (Label.ne_zero_of_relicDensity_ne_zero h₃).2

/-- **The new field in the gauges of the boxes of the first class is a field after the operation**
(Core, the paragraph before `eq:chain-box-field`, `eq:r-term`) for the data of the old field at the
coordinates `β`, where the factors and the densities of the integrals do not vanish. -/
theorem isOperationField_smul (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab)
    (ht : t.HasAveragedData 𝔫.cubeTest.hr) (hy : D.rFactor hL 𝔫 r s y β ≠ 0)
    (hβ : D.density (D.rBlock y) β ≠ 0) :
    ρ.IsOperationField (P := P) 𝔫 r s (t.data (D.oldPoint y β))
      (ρ.firstBoxGauge P r (D.rBlock y) • D.rBlock y) where
  eqOffTreatedBoxes b hb hbΛ := by
    have h' (X) (hX : X ∈ ρ.treated) : b ∉ t.label.treatedBoxBonds P X := fun h ↦
      hbΛ (Scales.bondsMeeting_mono (subset_biUnion_of_mem _ hX) h)
    rw [RChoice.firstBoxGauge_smul_of_notMem fun X hX ↦ h' X (ρ.first_subset hX),
      ← D.toBlock_oldPoint_eq hD y β hβ h', ht.chainOldData_eq hρ _ hb]
  boxWeight_ne_zero _ hX := boxWeight_smul_ne_zero hρ hy hX

/-- **The test function of the new label at the new data is that at the new field** (Core,
`def:density`(i), `def:history`(iii)): off the boxes the old block field is the new one, and
`χ_n(Ω'_n)` is gauge invariant. -/
theorem labelTest_newData_smul (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab)
    (ht : t.HasAveragedData 𝔫.cubeTest.hr) (hβ : D.density (D.rBlock y) β ≠ 0)
    (H : HistoryTests C G) (hLR : 27 < C.L * C.R n) :
    H.labelTest (t.label.rLabel ρ hLR) (ρ.newData (t.data (D.oldPoint y β))
      (ρ.firstBoxGauge P r (D.rBlock y) • D.rBlock y) n) =
      H.labelTest (t.label.rLabel ρ hLR) (D.rBlock y) := by
  rw [RChoice.newData_self_eq fun b hb ↦ ?_]
  · exact H.labelTest_gauge _ (D.rBlock y) _
  have h' (X) (hX : X ∈ ρ.treated) : b ∉ t.label.treatedBoxBonds P X := fun h ↦
    hb (Scales.bondsMeeting_mono ((hρ X hX).treatedBox_subset_unionSites.trans
      (ρ.unionSites_subset_region hX)) h)
  rw [RChoice.firstBoxGauge_smul_of_notMem fun X hX ↦ h' X (ρ.first_subset hX), ht.data_self,
    D.toBlock_oldPoint_eq hD y β hβ h']

/-- **The plaquettes of the new background at the fields of the new term** (Core,
`prop:history-regular`(ii), `eq:layer-plaquettes-all`, as used in `lem:component-hypotheses`(ii)):
where the integrand of the new term does not vanish, every gauge field `U` which continues the new
background `U_n` for the data of the old field and the new field `u • V_n` satisfies
`A_j(U) ≤ β_j`. -/
theorem layerPlaquettesLE_of_chainNewMember [NeZero N] {c : DensityConstants C G} {β' : ℕ → ℝ}
    (hH : c.historyNumbers.HistoryLayerPlaquettes β')
    (h𝔫 : 𝔫.toHistoryTests = c.historyTests) (hP : c.op n = P) (hs : c.boxSmallness = s)
    (hn : n ≠ 0) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab)
    (ht : t.HasAveragedData 𝔫.cubeTest.hr) (hhist : t.HasHistories c)
    (hsupp : t.HasHistorySupport c) (hx : t.integrand (D.oldPoint y β) ≠ 0)
    (hy : D.rFactor hL 𝔫 r s y β ≠ 0) (hβ : D.density (D.rBlock y) β ≠ 0)
    (hχ : c.historyTests.labelTest (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n))
      (D.rBlock y) ≠ 0) {U : GField G C.size}
    (hU : SupportField.restrict (t.label.chainNewSupport ρ.treated) U =
      ρ.chainNewMember 𝔫.toBoundaryParams hL hρ (t.label.chainOldData P.toOperationParams
        ρ.treated 𝔫.cubeTest.hr (t.data (D.oldPoint y β)))
          (ρ.firstBoxGauge P r (D.rBlock y) • D.rBlock y)) :
    (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)).LayerPlaquettesLE U β' := by
  subst hP
  obtain ⟨hh, hχt⟩ := hsupp _ hx
  refine hH.of_chainNewMember (𝔫 := 𝔫) h𝔫 hL hn (hhist _ hh) ?_ hρ
    (isOperationField_smul hρ hD ht hy hβ).eqOffTreatedBoxes ?_ ?_ hU
  · rw [ht.data_self]
    exact hχt
  · exact (RChoice.operationTestsPass_smul_firstBoxGauge hρ).2 (operationTestsPass_rBlock h𝔫 rfl hs
      hρ (relicIndicator_ne_zero_iff.1
        (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul hy)))))
  · rwa [← labelTest_newData_smul (r := r) hρ hD ht hβ] at hχ

end DensityTerm.ComponentForm.ROperationData

end CoreLean.WilsonLoop
