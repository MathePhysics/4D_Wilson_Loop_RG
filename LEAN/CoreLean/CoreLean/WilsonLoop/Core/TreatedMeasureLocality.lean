module

public import CoreLean.WilsonLoop.Core.TreatedLabelLocality
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.MeasurableSpace.FinsetPiCongr

/-!
# The measure of a treated component depends on the label in the component only

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) says of the measure `μ_X` of a small and old
component `X` (`def:component-measure`): "It depends on the label in `X` only, not on the new field,
the pair, or the other components."  That it does not depend on the new field and the pair is its
type (`Label.IsSmallOld.treatedMeasure`).  This file proves the statement on the label, as
`lem:operation-seeds` uses it for two terms whose labels agree near `X`: for two labels with the
same sets and the same relic regions in `X`, in both of which `X` is small and old, the variables
are the same up to the names of their index types, and the reindexing carries one measure to the
other.

The measure has one argument besides the label, the fields of the old region
(`Label.OldRegionFields`).  They are data of the two terms, so their agreement is a hypothesis
(`Label.OldRegionFields.SameFields`), the clause of `def:local-density`(L) on the components for the
ancestors of the order `h`; for one ancestor it holds
(`Label.OldRegionFields.sameFields_ofComponentForm`).

## Main definitions

* `Label.OldRegionFields.SameFields`: the fields of the old region are the same for two labels.
* `Label.IsSmallOld.treatedVariablesEquiv`: the reindexing of the variables of `μ^r_X`;
  `Label.IsSmallOld.treatedVariablesEquivSigma`: that of the disjoint union over `r`.  Every
  coordinate is kept (`Label.IsSmallOld.treatedVariablesEquiv_apply`).

## Main statements

* `Label.IsSmallOld.measurePreserving_treatedVariablesEquiv`,
  `Label.IsSmallOld.measurePreserving_treatedVariablesEquivSigma`: **`μ_X` depends on the label in
  `X` only**.

## References

* Core, `def:component-measure`, `lem:operation-seeds`, `def:local-density`(L).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup MeasurableEquiv

open ContinuousLinearMap (extendByZero)

namespace Label

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]
  {ℓ ℓ' : Label C n} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}

/-! ### The fields of the old region -/

namespace OldRegionFields

/-- **The fields of the old region are the same for two labels** (Core, `def:component-measure`:
"the positive measure `τ⁰`" of the label of the order `h`; `def:local-density`(L), for the ancestors
of the order `h`): a measure-preserving equivalence of the fields of `Z_h ∩ X`, under which the data
agree on the bonds `𝖣_X` of `X` on which the label `ℓ` has its data. -/
structure SameFields (O : ℓ.OldRegionFields G P X)
    (hB : ℓ.oldHaarBonds P.toOperationParams X = ℓ'.oldHaarBonds P.toOperationParams X)
    (O' : ℓ'.OldRegionFields G P X) where
  /-- The equivalence of the fields of `Z_h ∩ X`. -/
  equiv : O.Φ ≃ᵐ O'.Φ
  measurePreserving : MeasurePreserving equiv O.τ O'.τ
  /-- The densities of `τ⁰` agree. -/
  density_eq : ∀ p, O'.density (finsetPiCongr G.carrier hB p.1, equiv p.2) = O.density p
  /-- The data agree on the bonds of `X`. -/
  data_eqOn : ∀ p, Set.EqOn (O.data p).toBond
    (O'.data (finsetPiCongr G.carrier hB p.1, equiv p.2)).toBond (ℓ.dataBonds X)

/-- **The fields of the old region from one ancestor** are the same for two labels which both arise
from it in `X`. -/
def sameFields_ofComponentForm {t : CoreTerm C G (P.oldOrder n)} (f : t.ComponentForm)
    (hf : f.StateLocal) (H : HistoryTests C G) (hX : ℓ.IsSmallOld P.toOperationParams X)
    (hX' : ℓ'.IsSmallOld P.toOperationParams X)
    (hA : ℓ.ExtendsIn t.label ((C.pi n ℓ.ord_le).unionSites X))
    (hA' : ℓ'.ExtendsIn t.label ((C.pi n ℓ.ord_le).unionSites X)) (base : f.Fields)
    (hB : ℓ.oldHaarBonds P.toOperationParams X = ℓ'.oldHaarBonds P.toOperationParams X) :
    (ofComponentForm f hf H hX hA base).SameFields hB (ofComponentForm f hf H hX' hA' base) where
  equiv := .refl _
  measurePreserving := .id _
  density_eq p := by
    have hV : (fun b : t.haarBonds ↦ if h : b.1 ∈ ℓ.oldHaarBonds P.toOperationParams X
          then p.1 ⟨b, h⟩ else 1) =
        fun b : t.haarBonds ↦ if h : b.1 ∈ ℓ'.oldHaarBonds P.toOperationParams X
          then finsetPiCongr G.carrier hB p.1 ⟨b, h⟩ else 1 := by
      funext b
      simp only [finsetPiCongr_apply, hB]
    simp only [ofComponentForm, oldRegionPoint, hV]
    rfl
  data_eqOn p b _ := by
    have hV : (fun b : t.haarBonds ↦ if h : b.1 ∈ ℓ.oldHaarBonds P.toOperationParams X
          then p.1 ⟨b, h⟩ else 1) =
        fun b : t.haarBonds ↦ if h : b.1 ∈ ℓ'.oldHaarBonds P.toOperationParams X
          then finsetPiCongr G.carrier hB p.1 ⟨b, h⟩ else 1 := by
      funext b
      simp only [finsetPiCongr_apply, hB]
    simp only [ofComponentForm, oldRegionPoint, hV]
    rfl

/-- **The measure `χ_{h,1/2} λ_h` of the old region** depends on the label in `X` only (Core,
`def:component-measure`). -/
theorem SameFields.measurePreserving_measure (h : ℓ.ExtendsIn ℓ' ((C.pi n ℓ.ord_le).unionSites X))
    (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    {hB : ℓ.oldHaarBonds P.toOperationParams X = ℓ'.oldHaarBonds P.toOperationParams X}
    {O : ℓ.OldRegionFields G P X} {O' : ℓ'.OldRegionFields G P X} (S : O.SameFields hB O') :
    MeasurePreserving (prodCongr (finsetPiCongr G.carrier hB) S.equiv) (O.measure 𝔫)
      (O'.measure 𝔫) := by
  have hmap : MeasurePreserving (prodCongr (finsetPiCongr G.carrier hB) S.equiv) O.fieldMeasure
      O'.fieldMeasure := by
    have h₀ := (measurePreserving_finsetPiCongr (fun _ ↦ Measure.pi fun _ ↦ haar G) hB).prod
      S.measurePreserving
    have hd : (fun p ↦ (O.density p : ℝ≥0∞)) = (fun p ↦ (O'.density p : ℝ≥0∞)) ∘
        prodCongr (finsetPiCongr G.carrier hB) S.equiv :=
      funext fun p ↦ congrArg _ (S.density_eq p).symm
    refine ⟨MeasurableEquiv.measurable _, ?_⟩
    rw [OldRegionFields.fieldMeasure, OldRegionFields.fieldMeasure, hd,
      Measure.map_withDensity_comp _ (MeasurableEquiv.measurable _)
        O'.measurable_density.coe_nnreal_ennreal]
    exact congrArg (Measure.withDensity · _) h₀.map_eq
  have hw : (fun F ↦ ENNReal.ofReal (ℓ.boxHalfFactorAt P X 𝔫 (O.data F))) =
      (fun F ↦ ENNReal.ofReal (ℓ'.boxHalfFactorAt P X 𝔫 (O'.data F))) ∘
        prodCongr (finsetPiCongr G.carrier hB) S.equiv := by
    funext F
    have hF : ℓ.boxHalfTest P X 𝔫 (O.data F) = ℓ.boxHalfTest P X 𝔫
        (O'.data (finsetPiCongr G.carrier hB F.1, S.equiv F.2)) :=
      hX.dependsOnBonds_boxHalfTest_dataBonds hL (S.data_eqOn F)
    simp only [Function.comp_apply, ← h.boxHalfFactorAt_eq hX]
    simp only [boxHalfFactorAt, hF]
    rfl
  refine ⟨MeasurableEquiv.measurable _, ?_⟩
  rw [OldRegionFields.measure, OldRegionFields.measure, ← hmap.map_eq, hw,
    Measure.map_withDensity_comp _ (MeasurableEquiv.measurable _)
      (O'.measurable_boxHalfFactorAt_data 𝔫).ennreal_ofReal]

end OldRegionFields

/-! ### The factors of the measure -/

namespace IsSmallOld

variable (h : ℓ.ExtendsIn ℓ' ((C.pi n ℓ.ord_le).unionSites X))
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hX' : ℓ'.IsSmallOld P.toOperationParams X)
include h hX hX' in
omit [CompactSpace G.carrier] in
/-- **The factors of `ν^{(j)}_X`** depend on the label in `X` only (Core, `def:component-measure`,
`lem:region-components`). -/
theorem outerVariableWeight_finsetPiCongr (𝔫 : StageNumbers C G) {j : ℕ} (hj : j < n)
    (hPj : P.oldOrder n ≤ j) (t : ℝ≥0∞)
    (hB : ℓ.componentOuterBonds X j hj = ℓ'.componentOuterBonds X j hj)
    (A : ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG) :
    ℓ'.outerVariableWeight X 𝔫 j hj t (finsetPiCongr _ hB A) =
      ℓ.outerVariableWeight X 𝔫 j hj t A := by
  simp only [outerVariableWeight, extendByZero_finsetPiCongr]
  rw [pieceIndicator_eq h hj hX hX' hPj, inter_shrinkSites_sdiff_Λ_eq h hj hX hX']

include h hX hX' in
/-- **The measure of the fluctuation field of the box** depends on the label in `X` only (Core,
`def:component-measure`): it is given by the set of its bonds. -/
theorem measurePreserving_boxVariableMeasure (hL : 28 ≤ C.L) (hG : G.LieInput)
    (R : SignedPerm (Fin 4)) :
    MeasurePreserving (finsetPiCongr (LieSpace hG) (boxVariableBonds_eq h hX hX' hL R))
      (hX.boxVariableMeasure hL hG R) (hX'.boxVariableMeasure hL hG R) :=
  measurePreserving_finsetPiCongr (fun s ↦
    ((volume : Measure (s → LieSpace hG)).withDensity fun B ↦
      ∏ b, ENNReal.ofReal (haarDensity hG (B b))).restrict
        {B | ∀ b, ‖LieSpace.val (B b)‖ < P.δ' n}) (boxVariableBonds_eq h hX hX' hL R)

include h hX in
omit [CompactSpace G.carrier] in
/-- **The measure of the coordinates of a stage** depends on the label in `X` only (Core,
`def:component-measure`): it is given by the set `D*_j`. -/
theorem measurePreserving_stageVariableMeasure (𝔫 : StageNumbers C G) {j : ℕ} (hj : j < n) :
    MeasurePreserving (finsetPiCongr (LieSpace 𝔫.cubeTest.hG) (stageStarBonds_eq h hX j hj))
      (ℓ.stageVariableMeasure P X 𝔫 j hj) (ℓ'.stageVariableMeasure P X 𝔫 j hj) :=
  measurePreserving_finsetPiCongr (fun s ↦
    ENNReal.ofReal (𝔫.g j ^ (Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG) * #s)) •
      (volume : Measure (s → LieSpace 𝔫.cubeTest.hG)).restrict
        {B | ∀ b, 𝔫.g j * ‖LieSpace.val (B b)‖ < P.δ' j}) (stageStarBonds_eq h hX j hj)

include h hX hX' in
/-- **`χ^{(j)}_cpl ν^{(j)}_X`** depends on the label in `X` only (Core, `def:component-measure`). -/
theorem measurePreserving_cplVariableMeasure (𝔫 : StageNumbers C G) {j : ℕ} (hj : j < n)
    (hPj : P.oldOrder n ≤ j) (t : ℝ≥0∞) :
    MeasurePreserving
      (finsetPiCongr (LieSpace 𝔫.cubeTest.hG) (componentOuterBonds_eq h hX hX' j hj))
      (ℓ.cplVariableMeasure X 𝔫 j hj t) (ℓ'.cplVariableMeasure X 𝔫 j hj t) := by
  have hB := componentOuterBonds_eq h hX hX' j hj
  have hvol := measurePreserving_finsetPiCongr
    (fun _ ↦ (volume : Measure (_ → LieSpace 𝔫.cubeTest.hG))) hB
  refine ⟨MeasurableEquiv.measurable _, ?_⟩
  have h₁ : (fun A ↦ ENNReal.ofReal (ℓ.outerVariableWeight X 𝔫 j hj t A)) =
      (fun A ↦ ENNReal.ofReal (ℓ'.outerVariableWeight X 𝔫 j hj t A)) ∘ finsetPiCongr _ hB :=
    funext fun A ↦ congrArg _ (outerVariableWeight_finsetPiCongr h hX hX' 𝔫 hj hPj t hB A).symm
  have h₂ : (fun A : ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG ↦ ENNReal.ofReal
        (ℓ.stageOuterTest X 𝔫 j hj fun μ y ↦
          LieSpace.val (extendByZero ℝ _ Subtype.val A (μ, y)))) =
      (fun A ↦ ENNReal.ofReal (ℓ'.stageOuterTest X 𝔫 j hj fun μ y ↦
          LieSpace.val (extendByZero ℝ _ Subtype.val A (μ, y)))) ∘ finsetPiCongr _ hB :=
    funext fun A ↦ by
      simp only [Function.comp_apply, extendByZero_finsetPiCongr, stageOuterTest_eq h hX hX']
  rw [cplVariableMeasure, cplVariableMeasure, outerVariableMeasure, outerVariableMeasure, h₂,
    Measure.map_withDensity_comp _ (MeasurableEquiv.measurable _)
      measurable_stageOuterTest_extendByZero.ennreal_ofReal, h₁,
    Measure.map_withDensity_comp _ (MeasurableEquiv.measurable _)
      (measurable_outerVariableWeight t).ennreal_ofReal, hvol.map_eq]

/-! ### The measure of the component -/

variable (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (R : SignedPerm (Fin 4))

/-- The reindexing of the field `B'` of the box along two labels which agree in the component. -/
def boxVariablesEquiv : (hX.boxVariableBonds hL R → LieSpace 𝔫.cubeTest.hG) ≃ᵐ
    (hX'.boxVariableBonds hL R → LieSpace 𝔫.cubeTest.hG) :=
  finsetPiCongr _ (boxVariableBonds_eq h hX hX' hL R)

omit [CompactSpace G.carrier] in
include h in
/-- The reindexing of the coordinates `B_j` of the stages along two labels which agree in the
component. -/
def stageVariablesEquiv :
    (∀ m : Fin P.depth, ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG) ≃ᵐ
      ∀ m : Fin P.depth, ℓ'.stageStarBonds P.toOperationParams X (P.oldOrder n + m)
        (hX'.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG :=
  piCongrRight fun m ↦ finsetPiCongr _ (stageStarBonds_eq h hX _
    (hX.isActive.oldOrder_add_lt m.2))

/-- The reindexing of the outer variables `A'_j` along two labels which agree in the component. -/
def outerVariablesEquiv :
    (∀ m : Fin P.depth, ℓ.componentOuterBonds X (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG) ≃ᵐ
      ∀ m : Fin P.depth, ℓ'.componentOuterBonds X (P.oldOrder n + m)
        (hX'.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG :=
  piCongrRight fun m ↦ finsetPiCongr _ (componentOuterBonds_eq h hX hX' _
    (hX.isActive.oldOrder_add_lt m.2))

/-- **The reindexing of the variables `(B', (B_j)_j, (A'_j)_j)`** of a component along two labels
which agree in it: every coordinate is kept. -/
def fluctVariablesEquiv : hX.FluctVariables hL 𝔫 R ≃ᵐ hX'.FluctVariables hL 𝔫 R :=
  prodCongr (boxVariablesEquiv h hX hX' hL 𝔫 R)
    (prodCongr (stageVariablesEquiv h hX hX' 𝔫) (outerVariablesEquiv h hX hX' 𝔫))

section Apply

omit [CompactSpace G.carrier]

include h hX hX' in
theorem mem_boxVariableBonds_of_mem {b : _} (hb : b ∈ hX'.boxVariableBonds hL R) :
    b ∈ hX.boxVariableBonds hL R := by
  rw [boxVariableBonds_eq h hX hX' hL R]
  exact hb

theorem boxVariablesEquiv_apply (B : hX.boxVariableBonds hL R → LieSpace 𝔫.cubeTest.hG)
    (b : hX'.boxVariableBonds hL R) : boxVariablesEquiv h hX hX' hL 𝔫 R B b =
      B ⟨b, mem_boxVariableBonds_of_mem h hX hX' hL R b.2⟩ :=
  have H : boxVariablesEquiv h hX hX' hL 𝔫 R =
    finsetPiCongr _ (boxVariableBonds_eq h hX hX' hL R) := rfl
  apply_of_eq_finsetPiCongr H B b

theorem stageVariablesEquiv_apply (B : ∀ m : Fin P.depth, ℓ.stageStarBonds P.toOperationParams X
      (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG)
    (m : Fin P.depth) (b : ℓ'.stageStarBonds P.toOperationParams X (P.oldOrder n + m)
      (hX'.isActive.oldOrder_add_lt m.2)) : stageVariablesEquiv h hX hX' 𝔫 B m b =
      B m ⟨b, by rw [stageStarBonds_eq h hX _ (hX.isActive.oldOrder_add_lt m.2)]; exact b.2⟩ :=
  finsetPiCongr_apply (stageStarBonds_eq h hX _ (hX.isActive.oldOrder_add_lt m.2)) (B m) b

theorem outerVariablesEquiv_apply (A : ∀ m : Fin P.depth, ℓ.componentOuterBonds X
      (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG)
    (m : Fin P.depth) (b : ℓ'.componentOuterBonds X (P.oldOrder n + m)
      (hX'.isActive.oldOrder_add_lt m.2)) : outerVariablesEquiv h hX hX' 𝔫 A m b =
      A m ⟨b, by
        rw [componentOuterBonds_eq h hX hX' _ (hX.isActive.oldOrder_add_lt m.2)]; exact b.2⟩ :=
  finsetPiCongr_apply (componentOuterBonds_eq h hX hX' _ (hX.isActive.oldOrder_add_lt m.2)) (A m) b

theorem fluctVariablesEquiv_apply (f : hX.FluctVariables hL 𝔫 R) :
    fluctVariablesEquiv h hX hX' hL 𝔫 R f = (boxVariablesEquiv h hX hX' hL 𝔫 R f.1,
      stageVariablesEquiv h hX hX' 𝔫 f.2.1, outerVariablesEquiv h hX hX' 𝔫 f.2.2) :=
  (apply_of_eq_prodCongr rfl f).trans (congrArg _ (apply_of_eq_prodCongr rfl f.2))

end Apply

/-- The measure of the variables `(B', (B_j)_j, (A'_j)_j)` depends on the label in `X` only. -/
theorem measurePreserving_fluctVariablesEquiv (t : ℕ → ℝ≥0∞) :
    MeasurePreserving (fluctVariablesEquiv h hX hX' hL 𝔫 R) (hX.fluctVariableMeasure hL 𝔫 t R)
      (hX'.fluctVariableMeasure hL 𝔫 t R) := by
  have h₂ := measurePreserving_piCongrRight fun m : Fin P.depth ↦
    measurePreserving_stageVariableMeasure h hX 𝔫 (hX.isActive.oldOrder_add_lt m.2)
  have h₃ := measurePreserving_piCongrRight fun m : Fin P.depth ↦
    measurePreserving_cplVariableMeasure h hX hX' 𝔫 (hX.isActive.oldOrder_add_lt m.2)
      (Nat.le_add_right _ _) (t (P.oldOrder n + m))
  exact measurePreserving_prodCongr (measurePreserving_boxVariableMeasure h hX hX' hL _ R)
    (measurePreserving_prodCongr h₂ h₃)

variable {hB : ℓ.oldHaarBonds P.toOperationParams X = ℓ'.oldHaarBonds P.toOperationParams X}
  {O : ℓ.OldRegionFields G P X} {O' : ℓ'.OldRegionFields G P X} (S : O.SameFields hB O')

/-- **The reindexing of the variables of `μ^r_X`** along two labels which agree in `X`. -/
def treatedVariablesEquiv : hX.TreatedVariables hL 𝔫 O R ≃ᵐ hX'.TreatedVariables hL 𝔫 O' R :=
  prodCongr (fluctVariablesEquiv h hX hX' hL 𝔫 R) (prodCongr (finsetPiCongr G.carrier hB) S.equiv)

omit [CompactSpace G.carrier] in
theorem treatedVariablesEquiv_apply (f : hX.TreatedVariables hL 𝔫 O R) :
    treatedVariablesEquiv h hX hX' hL 𝔫 R S f = (fluctVariablesEquiv h hX hX' hL 𝔫 R f.1,
      finsetPiCongr G.carrier hB f.2.1, S.equiv f.2.2) :=
  (apply_of_eq_prodCongr rfl f).trans (congrArg _ (apply_of_eq_prodCongr rfl f.2))

/-- **The measure `μ^r_X` depends on the label in `X` only** (Core, `def:component-measure`): for
two labels with the same sets and relic regions in `X`, in both of which `X` is small and old, and
the same fields of the old region, the reindexing of the variables carries one measure to the
other. -/
theorem measurePreserving_treatedVariablesEquiv (t : ℕ → ℝ≥0∞) :
    MeasurePreserving (treatedVariablesEquiv h hX hX' hL 𝔫 R S) (hX.treatedMeasure hL 𝔫 t O R)
      (hX'.treatedMeasure hL 𝔫 t O' R) :=
  measurePreserving_prodCongr (measurePreserving_fluctVariablesEquiv h hX hX' hL 𝔫 R t)
    (S.measurePreserving_measure h hX hL 𝔫)

/-- The reindexing of the disjoint union of the variables over the signed permutations. -/
def treatedVariablesEquivSigma :
    (Σ R, hX.TreatedVariables hL 𝔫 O R) ≃ᵐ Σ R, hX'.TreatedVariables hL 𝔫 O' R :=
  sigmaCongrRight fun R ↦ treatedVariablesEquiv h hX hX' hL 𝔫 R S

/-- **The measure of the integral over a component depends on the label in it only** (Core,
`def:component-measure`, the sentence after it; `lem:operation-seeds`): the measure `dμ^r_X/384` on
the disjoint union over the signed permutations `r`. -/
theorem measurePreserving_treatedVariablesEquivSigma (t : ℕ → ℝ≥0∞) :
    MeasurePreserving (treatedVariablesEquivSigma h hX hX' hL 𝔫 S) (hX.treatedMeasureMean hL 𝔫 t O)
      (hX'.treatedMeasureMean hL 𝔫 t O') :=
  Measure.measurePreserving_sigmaCongrRight fun R ↦
    (measurePreserving_treatedVariablesEquiv h hX hX' hL 𝔫 R S t).smul_measure _

end IsSmallOld

end Label

end WilsonLoop

end CoreLean
