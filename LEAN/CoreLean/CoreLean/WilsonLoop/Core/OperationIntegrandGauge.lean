module

public import CoreLean.WilsonLoop.Core.BoxDensityCovariance
public import CoreLean.WilsonLoop.Core.GaugeActionAE
public import CoreLean.WilsonLoop.Core.OperationGauge
public import CoreLean.WilsonLoop.Core.OperationGaugeAction
public import CoreLean.WilsonLoop.Core.RIntegratedFactor
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Function.AEInvariantOfIntegral
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Group.Conj

/-!
# The integrand of the new term of an operation is gauge invariant (Core, `thm:r-operation`)

An operation `𝐑` integrates the old fields of the components of the first class out and resamples
the field `V_n` in the boxes `Λ_X` of the treated components (`eq:r-term`).  This file proves that
the new integrand is invariant under the gauge transformations `𝒢(ℓ⁺)` of the new label, at almost
every field, if the old one is so under the group `𝒢(ℓ)` of the old label, and the same with a
further factor in the integrand, the carried factor of [WL].

A transformation `w ∈ 𝒢(ℓ⁺)` need not belong to `𝒢(ℓ)`: it is free at the relics in the components
of the first class.  Its cut off the boxes of this class does (`Label.RChoice.boxCut`).  In the
integral over the old fields and over the new values on the boxes one substitutes by the map which
moves the old fields by the cut and the new values by `w` (`resampleAct`).  This map preserves the
measure; the field of the new term, a function `newPoint` of both, moves by `w`; and the factors of
the operation are invariant: those of the stages, at the old field, under the cut, which is constant
on the cells of the treated components, and the densities of the boxes, at the new field, under
every gauge transformation of `T^{(n)}`.

## Main definitions

* `Label.RChoice.boxCut`: the cut off the boxes of the first class.
* `DensityTerm.ComponentForm.GaugeAction.newPoint`, `resampleAct`: the field of the new term over an
  old field and new values on the boxes, and the substitution.

## Main statements

* `CoreTerm.rDecompositionWeight_fieldAct`: the factors `P_X`, `Π^Θ_X` on the fields of a term.
* `newPoint_resampleAct`, `measurePreserving_resampleAct`: the substitution.
* `integral_rIntegrand_mul_eq`: `eq:r-term` for a function of all the fields of the new term.
* `IsAEInvariant.integrand_rCoreTerm`: the theorem; `IsAEInvariant.integrand_mul_rCarried`, with the
  carried factor.

## Implementation notes

* **Not in the Core.**  The groups `𝒢(ℓ)`, `𝒢(ℓ⁺)` of the labels are not in the Core, which proves
  the invariance of a term for the transformations `ũ` of a step (`lem:step-term`) and for the
  groups `𝒢_j` of the stages (`lem:stage-invariance`) only.  They are the groups for which the
  invariance can be carried along the construction (`Core/LabelGaugeGroup.lean`).  From
  `lem:r-term` the file takes the integral formula `eq:r-term`.
* **Almost every field.**  The new integrand is an integral over the old fields, known through its
  integrals against functions of the new fields.  So the invariance is obtained for each `w` at
  almost every field, and only that of the old integrand is used (`IsAEInvariant`).
* **Two cuts.**  The state of the new term moves by the cut off a neighbourhood of the first class
  (`Label.RChoice.cutGauge`), the integrand is treated with the cut off the boxes, which is constant
  on the cells in the slabs.  They agree near the components which the new label keeps, so the
  fields of these components move alike.
* **Hypotheses.**  They are the setting of `thm:minimiser` and that the term is one of a fresh
  density (`CoreTerm.IsIntegratedOutSetting`).  No clause is asked of the integrals of the
  construction beyond `IsConstruction`.
* **The carried factor.**  The statement with a factor `W` is that for the term with `W` in its
  integrand (`ROperationData.mulIntegrand`), whose new integrand is, at almost every field, the new
  integrand times the carried factor (`IsConstruction.ae_integrand_mul_rCarried`).

## References

* Core, `def:r-operation`, `lem:box-slice`, `lem:r-term`, `eq:r-term`, `lem:stage-invariance`,
  `lem:stage-coordinates`, `thm:r-operation`(v), `def:density`(iv).
* [WL], `eq:carried-step`.
-/

@[expose] public section

open Asymptotics Finset MeasureTheory

open scoped ENNReal NNReal Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

/-! ### The cut off the boxes -/

namespace Label

variable {ℓ : Label C n}

/-- **The weight of a part of the operation is gauge invariant** (Core, `eq:r-term`, the proof of
`lem:r-integrals`), under every gauge transformation of `T^{(n)}`. -/
theorem componentsWeight_smul [NeZero N] [CompactSpace G.carrier]
    (𝒳 𝒳₁ : Finset (Finset (C.pi n ℓ.ord_le).Idx)) (H : HistoryTests C G)
    (u : GaugeTransform G.carrier (C.cellNum n)) (V : GField G (C.cellNum n)) :
    ℓ.componentsWeight 𝒳 𝒳₁ H (u • V) = ℓ.componentsWeight 𝒳 𝒳₁ H V := by
  simp only [componentsWeight_eq, componentTest_smul]

namespace RChoice

variable {ρ : ℓ.RChoice} {P : ROperationParams} (hρ : ρ.TreatsSmallOld P.toOperationParams)
  (hℓ : ℓ.IsolatedRelics) {hLR : 27 < C.L * C.R n}

/-- **The cut of a gauge transformation of the new label off the boxes `Λ_X` of the first class**
(`mulIndicator_compl_treatedBox_mem_gaugeGroup`), an element of the group of the old label. -/
def boxCut (w : (ℓ.rLabel ρ hLR).gaugeGroup G) : ℓ.gaugeGroup G :=
  ⟨(ρ.first.biUnion (ℓ.treatedBox P.toOperationParams) : Set (Site C.size))ᶜ.mulIndicator w.1,
    ρ.mulIndicator_compl_treatedBox_mem_gaugeGroup hρ hℓ w.2⟩

variable {hρ hℓ} {w : (ℓ.rLabel ρ hLR).gaugeGroup G}

theorem boxCut_apply_of_notMem {x : Site C.size}
    (hx : ∀ X ∈ ρ.first, x ∉ ℓ.treatedBox P.toOperationParams X) :
    (boxCut hρ hℓ w).1 x = w.1 x :=
  Set.mulIndicator_of_mem (by simpa using hx) _

/-- Off `firstNbhd` the two cuts agree. -/
theorem boxCut_apply_of_notMem_firstNbhd {x : Site C.size} (hx : x ∉ ρ.firstNbhd) :
    (boxCut hρ hℓ w).1 x = w.1 x :=
  boxCut_apply_of_notMem fun X hX h ↦ hx (ρ.siteNbhd_firstRegion_subset_firstNbhd
    (subset_siteNbhd _ _ (ρ.mem_firstRegion.2 ⟨X, hX,
      (hρ X (ρ.first_subset hX)).treatedBox_subset_unionSites h⟩)))

/-- **The cut is constant on the cells of the treated components**, as the transformation is
(`Separated.gaugeGroup_rLabel_apply_centre`): the boxes are unions of cells of `T^{(n)}`. -/
theorem boxCut_apply_centre (h : ℓ.Separated) {j : ℕ} (hj : j < n) {x : Site C.size}
    (hx : x ∈ ρ.region) :
    (boxCut hρ hℓ w).1 ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).centre
      ((C.cells (j + 1) (hj.trans_le ℓ.ord_le)).cubeOf x)) = (boxCut hρ hℓ w).1 x := by
  refine CubeGrid.IsUnion.mulIndicator_compl_apply_centre (fun y hy ↦ ?_)
    (h.gaugeGroup_rLabel_apply_centre ρ w.2 hj hx)
  obtain ⟨X, hX, hyX⟩ := mem_biUnion.1 hy
  exact ((hρ X (ρ.first_subset hX)).isUnion_treatedBox.of_dvd ((Scales.cells_side_dvd_cells _
    ℓ.ord_le hj).trans (C.cells_side_dvd_pi _)) y hyX).trans
      (subset_biUnion_of_mem (ℓ.treatedBox P.toOperationParams) hX)

end RChoice

end Label

/-! ### The factors of the operation at the old field -/

namespace CoreTerm

variable [CompactSpace G.carrier] [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm}
  {a : f.GaugeAction} {P : ROperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {R : ℝ} {L : ℕ} {K : MinimiserConstants G R L} {hr : G.IsLogRadius R} {hG : G.LieInput}
  {eMc : ℕ}

open DensityTerm.ComponentForm

omit [NeZero N] in
/-- **A product of the operation on the fields of a term is invariant under the action of `w`** if
it is, as a function of the data and of the outer variables, invariant under `w`, for outer
variables of the same norms: the state is covariant on the bonds `𝖣_X` which the product reads. -/
theorem operationFactor_fieldAct (h : a.StateCovariant)
    {F : (X : Finset (C.pi n t.label.ord_le).Idx) → t.label.IsSmallOld P.toOperationParams X →
      (m : ℕ) → P.oldOrder n + m < n → Data G C.toScales →
        Form1 N (C.cellNum (P.oldOrder n + m)) → ℝ} {X : Finset (C.pi n t.label.ord_le).Idx}
    (hF : ∀ hX m hm A, Data.DependsOnBonds (fun W ↦ F X hX m hm W A) (t.label.dataBonds X))
    {w : t.label.gaugeGroup G} {S : SignedPerm (Fin 4)} {s : ℝ}
    (hw : ∀ (hX : t.label.IsSmallOld P.toOperationParams X) (V : Data G C.toScales)
      (A A' : (j : ℕ) → Form1 N (C.cellNum j)), (∀ j μ y, ‖A' j μ y‖ = ‖A j μ y‖) →
        hX.operationProduct hL 𝔫 (F X hX) S s (V.gauge w.1) A' =
          hX.operationProduct hL 𝔫 (F X hX) S s V A) (x : t.Field) :
    t.operationFactor P hL 𝔫 F X S s (a.fieldAct w x) = t.operationFactor P hL 𝔫 F X S s x := by
  by_cases hX : t.label.IsSmallOld P.toOperationParams X
  · rw [t.operationFactor_of_isSmallOld P hL 𝔫 F hX]
    refine t.labelFunction_apply_eq_of_comp (fun x ↦ ?_) x
    refine (hX.dependsOnBonds_operationProduct hL 𝔫 (hF hX) S s _
      ((h.data_fieldAct w x).mono Label.dataBonds_subset_termDataBonds)).trans
        (hw hX _ _ _ fun j μ y ↦ ?_)
    rw [h.outerVariables_fieldAct]
    exact C.norm_adLatticeForms_apply _ _ j μ y
  · rw [t.operationFactor_of_not_isSmallOld P hL 𝔫 F hX]
    rfl

variable (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) (h : a.StateCovariant)
  {X : Finset (C.pi n t.label.ord_le).Idx} {w : t.label.gaugeGroup G}
include hS h

/-- **`Π^Θ_X` on the fields of a term is invariant under a transformation of the label which is
constant on the cells of `X`** (Core, `def:r-operation`(i), `lem:stage-invariance`(iii);
`Label.IsSmallOld.operationGaugeProduct_gauge`). -/
theorem operationGaugeFactor_fieldAct
    (hw : ∀ j (hj : j < n), ∀ x ∈ (C.pi n t.label.ord_le).unionSites X,
      w.1 ((C.cells (j + 1) (hj.trans_le t.label.ord_le)).centre
        ((C.cells (j + 1) (hj.trans_le t.label.ord_le)).cubeOf x)) = w.1 x)
    (R : SignedPerm (Fin 4)) (s : ℝ) (x : t.Field) :
    t.operationGaugeFactor P hL 𝔫 X R s (a.fieldAct w x) =
      t.operationGaugeFactor P hL 𝔫 X R s x :=
  operationFactor_fieldAct h (F := fun _ hX ↦ hX.stageWeight hL 𝔫)
    (fun hX m hm A ↦ hX.dependsOnBonds_stageWeight hL 𝔫 m hm A)
    (fun hX V _ _ hA ↦ hX.operationGaugeProduct_gauge hL hS hw hA R s V) x

/-- **`P_X` on the fields of a term is invariant under the group of the label** (Core,
`def:r-operation`(i), `lem:r-decomposition`; `Label.IsSmallOld.operationAverageProduct_gauge`), for
a separated label. -/
theorem operationAverageFactor_fieldAct (hℓ : t.label.Separated) (R : SignedPerm (Fin 4)) (s : ℝ)
    (x : t.Field) : t.operationAverageFactor P hL 𝔫 X R s (a.fieldAct w x) =
      t.operationAverageFactor P hL 𝔫 X R s x :=
  operationFactor_fieldAct h (F := fun _ hX ↦ hX.stageGaugeAverage hL 𝔫)
    (fun hX m hm A ↦ hX.dependsOnBonds_stageGaugeAverage hL 𝔫 m hm A)
    (fun hX V _ _ hA ↦ hX.operationAverageProduct_gauge hL hS hℓ
      (Label.mem_gaugeGroup.1 w.2).1 hA R s V) x

/-- **The factors of the operation in the terms `τ_{t,𝒳}` are invariant under a transformation of
the label which is constant on the cells of the components `𝒳`** (Core, `def:r-operation`(ii)), for
a separated label. -/
theorem rDecompositionWeight_fieldAct (hℓ : t.label.Separated)
    {S 𝒳 : Finset (Finset (C.pi n t.label.ord_le).Idx)}
    (hw : ∀ X ∈ 𝒳, ∀ j (hj : j < n), ∀ x ∈ (C.pi n t.label.ord_le).unionSites X,
      w.1 ((C.cells (j + 1) (hj.trans_le t.label.ord_le)).centre
        ((C.cells (j + 1) (hj.trans_le t.label.ord_le)).cubeOf x)) = w.1 x)
    (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (x : t.Field) :
    t.rDecompositionWeight P hL 𝔫 r s S 𝒳 (a.fieldAct w x) =
      t.rDecompositionWeight P hL 𝔫 r s S 𝒳 x := by
  unfold rDecompositionWeight
  refine congrArg₂ (· * ·) (prod_congr rfl fun X hX ↦ ?_) (prod_congr rfl fun X _ ↦ ?_)
  · exact operationGaugeFactor_fieldAct hS h (hw X hX) (r X) s x
  · rw [operationAverageFactor_fieldAct hS h hℓ]

end CoreTerm

/-! ### The field of the new term over the old field and the new values on the boxes -/

namespace DensityTerm.ComponentForm.GaugeAction

variable [CompactSpace G.carrier]

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

section DensityTerm

variable {t : DensityTerm C G n} {f : t.ComponentForm} {a : f.GaugeAction}

/-- Two transformations which agree within `a_n` of a component act alike on its fields. -/
theorem act_congr {X : t.label.largeComponents} {w w' : t.label.gaugeGroup G}
    (h : ∀ x ∈ siteNbhd ((C.pi n t.label.ord_le).unionSites X) (C.L ^ n), w.1 x = w'.1 x)
    (φ : f.Φ X) : a.act X w φ = a.act X w' φ := by
  have h1 := a.act_of_eq_one X (w'⁻¹ * w) (fun x hx ↦ by
    change (w'.1 x)⁻¹ * w.1 x = 1
    rw [h x hx, inv_mul_cancel]) φ
  conv_rhs => rw [← h1]
  rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel_left]

/-- The maps of the fields by `w` and `w⁻¹` are inverse to each other. -/
theorem fieldAct_inv_fieldAct (w : t.label.gaugeGroup G) (x : t.Field) :
    a.fieldAct w⁻¹ (a.fieldAct w x) = x := by
  refine f.split.injective ?_
  rw [split_fieldAct, split_fieldAct]
  refine Prod.ext ?_ (funext fun X ↦ ?_)
  · exact inv_smul_smul (t.label.latticeGauge w.1) _
  · simp

/-- The invariance at almost every field depends on the function up to a null set: the action
preserves the measure. -/
theorem IsAEInvariant.congr_ae {α : Type*} {F F' : t.Field → α} (h : a.IsAEInvariant F)
    (h' : F =ᵐ[t.measure] F') : a.IsAEInvariant F' := fun w ↦ by
  filter_upwards [h w, h', (a.measurePreserving_fieldAct w).quasiMeasurePreserving.ae h']
    with x h₁ h₂ h₃
  rw [← h₃, h₁, h₂]

variable {P : ROperationParams} {hL : 28 ≤ C.L} {ρ : t.label.RChoice}

/-- The new label of the operation. -/
local notation "ℓ⁺" => Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

variable (f P hL ρ) in
/-- **The field of the new term over an old field `x` and new values `v` on the boxes** (Core,
`eq:r-term`): its field `V_n` is glued from `v` and the field `V_n` of `x`, and the components which
the new label keeps have their old fields. -/
def newPoint (q : (ρ.treatedBoxBonds P → G.carrier) × t.Field) : f.RSpace P hL ρ :=
  let W := GField.glue (ρ.treatedBoxBonds P) q.1 (t.toBlock q.2)
  (GField.restrict ℓ⁺.haarBonds W, fun Y ↦
    ((f.split q.2).2 ⟨Y.1, (Label.mem_largeComponents_rLabel.1 Y.2).1⟩,
      GField.restrict (ρ.fieldBonds P Y.1) W))

theorem measurable_newPoint : Measurable (newPoint f P hL ρ) := by
  have hW : Measurable fun q : (ρ.treatedBoxBonds P → G.carrier) × t.Field ↦
      GField.glue (ρ.treatedBoxBonds P) q.1 (t.toBlock q.2) :=
    (GField.measurable_glue _).comp (measurable_id.prodMap t.measurable_toBlock)
  refine ((GField.measurable_restrict _).comp hW).prodMk (measurable_pi_iff.2 fun Y ↦ ?_)
  exact ((measurable_pi_apply _).comp
    ((f.split.measurable.comp measurable_snd).snd)).prodMk ((GField.measurable_restrict _).comp hW)

variable (a hL) (hρ : ρ.TreatsSmallOld P.toOperationParams) (hℓ : t.label.IsolatedRelics)

/-- **The map of the old field and of the new values on the boxes by `w ∈ 𝒢(ℓ⁺)`**: the cut of `w`
off the boxes acts on the old field, and `w` on the new values. -/
def resampleAct (w : ℓ⁺.gaugeGroup G) (q : (ρ.treatedBoxBonds P → G.carrier) × t.Field) :
    (ρ.treatedBoxBonds P → G.carrier) × t.Field :=
  (ℓ⁺.latticeGauge w.1 • q.1, a.fieldAct (Label.RChoice.boxCut hρ hℓ w) q.2)

variable {a hL hρ hℓ}

/-- The field glued from the new values and the old field `V_n` transforms by `w`: a bond which
does not meet a box has both ends where the cut is `w`. -/
theorem glue_resampleAct (w : ℓ⁺.gaugeGroup G) (q : (ρ.treatedBoxBonds P → G.carrier) × t.Field) :
    GField.glue (ρ.treatedBoxBonds P) (a.resampleAct hL hρ hℓ w q).1
        (t.toBlock (a.resampleAct hL hρ hℓ w q).2) =
      ℓ⁺.latticeGauge w.1 • GField.glue (ρ.treatedBoxBonds P) q.1 (t.toBlock q.2) := by
  funext μ z
  by_cases hb : (μ, z) ∈ ρ.treatedBoxBonds P
  · rw [GField.glue_of_mem hb, GaugeTransform.smul_apply, GField.glue_of_mem hb]
    rfl
  · have hw (y) (hy : y ∈ bondEnds (μ, z)) :
        t.label.latticeGauge (Label.RChoice.boxCut hρ hℓ w).1 y = ℓ⁺.latticeGauge w.1 y := by
      refine Label.RChoice.boxCut_apply_of_notMem fun X hX h ↦ hb
        (Label.RChoice.mem_treatedBoxBonds.2 ⟨X, ρ.first_subset hX, Scales.mem_bondsMeeting.2 ?_⟩)
      rw [bondEnds, Sym2.mem_iff] at hy
      rcases hy with rfl | rfl
      exacts [.inl h, .inr h]
    rw [GField.glue_of_notMem hb, GaugeTransform.smul_apply, GField.glue_of_notMem hb,
      resampleAct, toBlock_fieldAct, GaugeTransform.smul_apply,
      hw _ (Sym2.mem_mk_left _ _), hw _ (Sym2.mem_mk_right _ _)]

/-- **The field of the new term moves by the action of `w`** when the old field and the new values
move by `resampleAct`. -/
theorem newPoint_resampleAct (w : ℓ⁺.gaugeGroup G)
    (q : (ρ.treatedBoxBonds P → G.carrier) × t.Field) :
    newPoint f P hL ρ (a.resampleAct hL hρ hℓ w q) = a.rFieldAct w (newPoint f P hL ρ q) := by
  have hW := glue_resampleAct (a := a) (hL := hL) (hρ := hρ) (hℓ := hℓ) w q
  refine Prod.ext ?_ (funext fun Y ↦ Prod.ext ?_ (funext fun b ↦ ?_))
  · exact congrArg (GField.restrict ℓ⁺.haarBonds) hW
  · change (f.split (a.fieldAct _ q.2)).2 _ = a.act _ (ρ.cutGauge w) _
    rw [split_fieldAct]
    refine act_congr (fun x hx ↦ ?_) _
    have hY := Label.mem_largeComponents_rLabel.1 Y.2
    have hx' : x ∉ ρ.firstNbhd := fun h ↦ disjoint_left.1 ρ.disjoint_firstNbhd_siteNbhd h
      (siteNbhd_mono (fun y hy ↦ mem_sdiff.2
        ⟨Label.unionSites_subset_Z_of_mem_largeComponents hY.1 hy, fun hy' ↦ by
          obtain ⟨X, hX, hyX⟩ := ρ.mem_firstRegion.1 hy'
          exact disjoint_left.1 (Cubes.disjoint_of_mem_touchComponents
            (ρ.first_subset_largeComponents hX) hY.1 fun h ↦ hY.2 (h ▸ hX))
              (CubeGrid.mem_unionSites.1 hyX) (CubeGrid.mem_unionSites.1 hy)⟩) le_rfl hx)
    rw [Label.RChoice.boxCut_apply_of_notMem_firstNbhd hx',
      Label.RChoice.cutGauge_apply_of_notMem hx']
  · have hbY := Label.RChoice.mem_fieldBonds.1 b.2
    have hY : Y.1 ∈ ρ.treated \ ρ.first :=
      mem_sdiff.2 ⟨hbY.1, (Label.mem_largeComponents_rLabel.1 Y.2).2⟩
    have h1 (y) (hy : y ∈ bondEnds b.1) : ℓ⁺.latticeGauge w.1 y = 1 :=
      Label.RChoice.gaugeGroup_rLabel_apply_eq_one hY
        (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hbY.2.1 hy)
    refine (congrFun (congrFun hW b.1.1) b.1.2).trans ?_
    rw [GaugeTransform.smul_apply, h1 _ (Sym2.mem_mk_left _ _), h1 _ (Sym2.mem_mk_right _ _),
      one_mul, inv_one, mul_one]
    rfl

/-- **The map preserves the laws of the new values and the measure of the term**: on the boxes of
the first class the new values are Haar distributed, and near the second class `w = 1`. -/
theorem measurePreserving_resampleAct {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)}
    (w : ℓ⁺.gaugeGroup G) :
    MeasurePreserving (a.resampleAct hL hρ hℓ w)
      ((Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod t.measure)
      ((Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod t.measure) := by
  refine MeasurePreserving.prod (measurePreserving_pi
    (f := fun (b : ρ.treatedBoxBonds P) (g : G.carrier) ↦ ℓ⁺.latticeGauge w.1 b.1.2 * g *
      (ℓ⁺.latticeGauge w.1 (b.1.2 + unit _ b.1.1))⁻¹) _ _ fun b ↦ ?_)
    (a.measurePreserving_fieldAct _)
  obtain ⟨X, hX, hbX⟩ := Label.RChoice.mem_treatedBoxBonds.1 b.2
  have hbr := (hρ X hX).treatedBoxBonds_subset_regionBonds hbX
  by_cases hXf : X ∈ ρ.first
  · have hlaw : bondLaw (G := G) P ρ r b = haar G :=
      Label.boxBondLaw_of_forall_notMem_treatedBoxBonds fun Y hY hbY ↦ by
        obtain ⟨hYt, hYf⟩ := mem_sdiff.1 hY
        obtain rfl := Label.eq_of_mem_regionBonds (ρ.treated_subset hX) (ρ.treated_subset hYt) hbr
          ((hρ Y hYt).treatedBoxBonds_subset_regionBonds hbY)
        exact hYf hXf
    rw [hlaw]
    exact measurePreserving_mul_mul (haar G) _ _
  · have h1 (y) (hy : y ∈ bondEnds b.1) : ℓ⁺.latticeGauge w.1 y = 1 :=
      Label.RChoice.gaugeGroup_rLabel_apply_eq_one (mem_sdiff.2 ⟨hX, hXf⟩)
        (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting hbr hy)
    convert MeasurePreserving.id (bondLaw (G := G) P ρ r b) using 1
    funext g
    rw [h1 _ (Sym2.mem_mk_left _ _), h1 _ (Sym2.mem_mk_right _ _), one_mul, inv_one, mul_one]
    rfl

end DensityTerm

section CoreTerm

variable [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm} {a : f.GaugeAction}
  {P : ROperationParams} {D : f.ROperationData P} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
  {r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)} {s : ℝ}
  {c : DensityConstants C G} {𝔱 : TransportRule G C.toScales} {ρ : t.label.RChoice}
  {R : ℝ} {L : ℕ} {K : MinimiserConstants G R L} {hr : G.IsLogRadius R} {hG : G.LieInput}
  {eMc : ℕ} {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}

/-- The new label of the operation. -/
local notation "ℓ⁺" => Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

/-- Where the density of the integrals does not vanish, a field of the new term is the one over its
own values on the boxes and its old field. -/
theorem newPoint_restrict_oldPoint (hc : D.IsConstruction S hL 𝔫 s)
    (hρS : ρ.treated ⊆ S) (hρ : ρ.TreatsSmallOld P.toOperationParams)
    {y : f.RSpace P hL ρ} {β : D.RCoord ρ} (hβ : D.density (D.rBlock y) β ≠ 0) :
    newPoint f P hL ρ (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock y), D.oldPoint y β) = y := by
  have hW := hc.glue_restrict_toBlock_oldPoint hρS hρ hβ
  refine Prod.ext ?_ (funext fun Y ↦ Prod.ext ?_ (funext fun b ↦ ?_))
  · refine (congrArg (GField.restrict ℓ⁺.haarBonds) hW).trans (funext fun b ↦ ?_)
    exact GField.glue_of_mem b.2
  · change (f.split (D.oldPoint y β)).2 _ = _
    rw [ROperationData.oldPoint, split_fibrePoint]
    exact dite_eq_right (Label.mem_largeComponents_rLabel.1 Y.2).2
  · refine (congrFun (congrFun hW b.1.1) b.1.2).trans ?_
    have hbY := Label.RChoice.mem_fieldBonds.1 b.2
    have hb : b.1 ∉ ℓ⁺.haarBonds := fun h ↦ ((Label.mem_haarBonds_rLabel ρ _).1 h).2 Y.1
      (mem_sdiff.2 ⟨hbY.1, (Label.mem_largeComponents_rLabel.1 Y.2).2⟩) hbY.2.1
    exact (GField.glue_of_notMem hb).trans (ROperationData.rRest_of_mem y.2 Y b.2)

section Construction

variable (hc : D.IsConstruction S hL 𝔫 s) (hρS : ρ.treated ⊆ S)
  (hρ : ρ.TreatsSmallOld P.toOperationParams) (hT : t.IsIntegratedOutSetting P S 𝔫 r s c)

include hc hρS hρ hT

/-- **The change of variables of `eq:r-term` for a function of all the fields of the new term**
(Core, `lem:stage-coordinates`, `lem:box-slice`): the integrand of `eq:r-term` over the old fields
and the new values on the boxes, against a bounded Borel function `g` of the field `newPoint`, in
the fields of the new term and the coordinates of the integrals. -/
theorem integral_lawDensity_smul_boxIntegrand_mul {g : f.RSpace P hL ρ → ℂ} (hg : Measurable g)
    {k : ℝ} (hgk : ∀ y, ‖g y‖ ≤ k) :
    ∫ y, (∫ β, D.lawDensity y β • t.boxIntegrand P hL 𝔫 r s ρ (fun _ ↦ (1 : ℂ))
        (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock y), D.oldPoint y β)
          ∂D.coordMeasure ρ) * g y ∂f.rRefMeasure P hL ρ r =
      ∫ q, t.boxIntegrand P hL 𝔫 r s ρ (fun _ ↦ (1 : ℂ)) q * g (newPoint f P hL ρ q)
        ∂(Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod t.measure := by
  have h1 : ∃ k : ℝ, ∀ _ : GField G (C.cellNum n), ‖(1 : ℂ)‖ ≤ k := ⟨1, fun _ ↦ norm_one.le⟩
  have hI := hc.integrable_lawDensity_smul_boxIntegrand (g := fun _ ↦ (1 : ℂ)) hρS hρ hT
    stronglyMeasurable_const h1
  have hB₀ := hT.integrable_boxIntegrand (hL := hL) (g := fun _ ↦ (1 : ℂ)) hρS hρ
    stronglyMeasurable_const h1
  have hB₁ (q : (ρ.treatedBoxBonds P → G.carrier) × t.Field)
      (hq : t.integrand q.2 *
        (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated q.2 : ℂ) = 0) :
      t.boxIntegrand P hL 𝔫 r s ρ (fun _ ↦ (1 : ℂ)) q = 0 := by
    rw [CoreTerm.boxIntegrand, hq, zero_smul]
  generalize t.boxIntegrand P hL 𝔫 r s ρ (fun _ ↦ (1 : ℂ)) = B at hI hB₀ hB₁ ⊢
  obtain ⟨A, hJ, hA₀⟩ := hc.exists_map_restrict_oldPoint (r := r) hρS hρ
  have hJm := D.measurable_restrict_oldPoint hL ρ
  have hd := D.measurable_lawDensity hL ρ
  have hB : Integrable (fun q ↦ B q * g (newPoint f P hL ρ q))
      ((Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod t.measure) :=
    hB₀.mul_bdd (hg.comp measurable_newPoint).aestronglyMeasurable (.of_forall fun _ ↦ hgk _)
  have hi := hB.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_le_self (s := A)))
  have hi' := hJ ▸ hi
  -- the change of variables, off the fields where the integrand vanishes
  have hJ' : ∫ p : f.RSpace P hL ρ × D.RCoord ρ, D.lawDensity p.1 p.2 •
      (B (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2) *
        g (newPoint f P hL ρ
          (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2)))
          ∂(f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ) =
      ∫ q, B q * g (newPoint f P hL ρ q)
        ∂(Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod t.measure := by
    rw [← integral_withDensity_eq_integral_smul hd, ← integral_map hJm.aemeasurable hi'.1, hJ,
      integral_prod_symm _ hi, integral_prod_symm _ hB]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    refine integral_eq_zero_of_ae (.of_forall fun v ↦ ?_)
    dsimp only
    rw [hB₁ (v, x) (hA₀ x hx), zero_mul]
    rfl
  -- where the density does not vanish the new field is the given one
  have hp (y : f.RSpace P hL ρ) (β : D.RCoord ρ) : D.lawDensity y β •
      (B (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock y), D.oldPoint y β) *
        g (newPoint f P hL ρ
          (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock y), D.oldPoint y β))) =
      D.lawDensity y β •
        B (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock y), D.oldPoint y β) * g y := by
    by_cases hβ : D.lawDensity y β = 0
    · simp [hβ]
    · rw [newPoint_restrict_oldPoint hc hρS hρ (D.density_ne_zero_of_lawDensity_ne_zero hβ),
        smul_mul_assoc]
  rw [← hJ']
  simp only [hp]
  have hIg : Integrable (fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.lawDensity p.1 p.2 •
      B (GField.restrict (ρ.treatedBoxBonds P) (D.rBlock p.1), D.oldPoint p.1 p.2) * g p.1)
        ((f.rRefMeasure P hL ρ r).prod (D.coordMeasure ρ)) :=
    hI.mul_bdd (hg.comp measurable_fst).aestronglyMeasurable (.of_forall fun p ↦ hgk p.1)
  rw [integral_prod _ hIg]
  exact integral_congr_ae (.of_forall fun y ↦ (integral_mul_const _ _).symm)

/-- **The integrals against the new term are those over the old fields and the new values on the
boxes** (Core, `lem:r-term`, `eq:r-term`, `thm:r-operation`(v)), for a bounded Borel function `g` of
all the fields of the new term, at the field `newPoint`. -/
theorem integral_rIntegrand_mul_eq {g : f.RSpace P hL ρ → ℂ} (hg : Measurable g) {k : ℝ}
    (hgk : ∀ y, ‖g y‖ ≤ k) :
    ∫ y, D.rIntegrand hL 𝔫 r s t.integrand y * g y ∂D.rMeasure hL 𝔫 r s ρ =
      ∫ q, t.boxIntegrand P hL 𝔫 r s ρ (fun _ ↦ (1 : ℂ)) q * g (newPoint f P hL ρ q)
        ∂(Measure.pi fun b : ρ.treatedBoxBonds P ↦ bondLaw P ρ r b).prod t.measure := by
  rw [← integral_lawDensity_smul_boxIntegrand_mul hc hρS hρ hT hg hgk]
  refine (ROperationData.integral_rIntegrand_smul hT.toHistoryTests_eq hρ hT.hasStageField
    (hc.isOverSlab_first hρS hρ)
    (fun Y hY ↦ hT.isBoxWeightMeasurable_of_mem hρS hρ Y (mem_sdiff.1 hY).1)
    hT.freshTest_ne_zero (fun _ h ↦ h) g).trans (integral_congr_ae (.of_forall fun y ↦ ?_))
  refine congrArg (· * g y) (integral_congr_ae (.of_forall fun β ↦ ?_))
  exact ((hc.lawDensity_smul_boxIntegrand hρS hρ y β).trans (mul_one _)).symm

end Construction

section Invariance

variable (hS : 𝔫.toHistoryTests.MinimiserSetting K hr hG eMc) (hst : a.StateCovariant)
  (hℓ : t.label.Separated) (hiso : t.label.IsolatedRelics)
  (hρ : ρ.TreatsSmallOld P.toOperationParams)
include hS hst hℓ

/-- **The integrand of `eq:r-term` is invariant under `resampleAct`** (not in the Core), where
that of the old fields is: the factors of the operation at the old field, the parts of the
operation and the densities of the boxes at the new field `V_n`. -/
theorem boxIntegrand_resampleAct (w : ℓ⁺.gaugeGroup G)
    {q : (ρ.treatedBoxBonds P → G.carrier) × t.Field}
    (hq : t.integrand (a.fieldAct (Label.RChoice.boxCut hρ hiso w) q.2) = t.integrand q.2) :
    t.boxIntegrand P hL 𝔫 r s ρ (fun _ ↦ (1 : ℂ)) (a.resampleAct hL hρ hiso w q) =
      t.boxIntegrand P hL 𝔫 r s ρ (fun _ ↦ (1 : ℂ)) q := by
  have hdec : t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated
      (a.fieldAct (Label.RChoice.boxCut hρ hiso w) q.2) =
        t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated q.2 :=
    CoreTerm.rDecompositionWeight_fieldAct hS hst hℓ (fun X hX j hj x hx ↦
      Label.RChoice.boxCut_apply_centre hℓ hj (ρ.mem_region.2 ⟨X, hX, hx⟩)) r s q.2
  have hbox := Label.rBoxDensity_smul (𝔫 := 𝔫) (r := r) (s := s) hρ (fun X hX ↦
    (hS.minimiserHyp_freeSeq t.label.ord_le
      ((hρ X hX).isUnion_r.of_dvd (C.pi_side_dvd_r _))).toMinimiserUniquenessHyp)
    (ℓ⁺.latticeGauge w.1) (GField.glue (ρ.treatedBoxBonds P) q.1 (t.toBlock q.2))
  unfold CoreTerm.boxIntegrand
  dsimp only
  rw [glue_resampleAct, Label.componentsWeight_smul, hbox]
  change (t.integrand (a.fieldAct (Label.RChoice.boxCut hρ hiso w) q.2) *
    (t.rDecompositionWeight P hL 𝔫 r s ρ.treatable ρ.treated
      (a.fieldAct (Label.RChoice.boxCut hρ hiso w) q.2) : ℂ)) • _ = _
  rw [hq, hdec]

variable (hc : D.IsConstruction S hL 𝔫 s) (hρS : ρ.treated ⊆ S)
  (hT : t.IsIntegratedOutSetting P S 𝔫 r s c)
include hiso hρ hc hρS hT

/-- **The integrand of the new term of an operation is invariant under the group of the new label at
almost every field**, for the operation of Core `def:r-operation`, `thm:r-operation`(v), if that of
the old term is under the group of the old label, for the integrals of the construction and a term
of a fresh density.  The Core has neither group. -/
theorem IsAEInvariant.integrand_rCoreTerm (hinv : a.IsAEInvariant t.integrand) :
    (a.rCoreForm D hL 𝔫 r s c 𝔱 ρ).IsAEInvariant (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).integrand := by
  intro (w : ℓ⁺.gaugeGroup G)
  have hΦ (w : ℓ⁺.gaugeGroup G) : MeasurePreserving (a.rFieldAct w) (D.rMeasure hL 𝔫 r s ρ)
      (D.rMeasure hL 𝔫 r s ρ) := (a.rCoreForm D hL 𝔫 r s c 𝔱 ρ).measurePreserving_fieldAct w
  have hB := hT.integrable_boxIntegrand (hL := hL) (g := fun _ ↦ (1 : ℂ)) hρS hρ
    stronglyMeasurable_const ⟨1, fun _ ↦ norm_one.le⟩
  exact (hc.integrable_rIntegrand hρS hρ hT).ae_comp_eq_of_forall_integral_mul_comp hB
    measurable_newPoint (fun _ hg hg₁ ↦ integral_rIntegrand_mul_eq hc hρS hρ hT hg.measurable hg₁)
    (hΦ w) (hΦ w⁻¹).measurable ((a.rCoreForm D hL 𝔫 r s c 𝔱 ρ).fieldAct_inv_fieldAct w)
    (a.measurePreserving_resampleAct (hρ := hρ) (hℓ := hiso) w) (newPoint_resampleAct w)
    ((Measure.quasiMeasurePreserving_snd.ae (hinv (Label.RChoice.boxCut hρ hiso w))).mono
      fun _ hq ↦ boxIntegrand_resampleAct hS hst hℓ hiso hρ w hq)

/-- **The new integrand times the carried factor is invariant at almost every field** ([WL],
`eq:carried-step` for the operation `𝐑`), for a positive term, if the old integrand times the old
factor `W` is integrable and invariant: nothing but Borel measurability is asked of `W` alone. -/
theorem IsAEInvariant.integrand_mul_rCarried (hpos : t.IsPositive) {W : t.Field → ℂ}
    (hW : Measurable W) (hinv : a.IsAEInvariant fun x ↦ t.integrand x * W x)
    (hint : Integrable (fun x ↦ t.integrand x * W x) t.measure) :
    (a.rCoreForm D hL 𝔫 r s c 𝔱 ρ).IsAEInvariant fun y ↦
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).integrand y * D.rCarried hL 𝔫 r s W y := by
  have h := IsAEInvariant.integrand_rCoreTerm (t := t.mulIntegrand W hW) (r := r) (c := c)
    (ρ := ρ) (a := a.mulIntegrand W hW) (D := D.mulIntegrand W hW) (𝔱 := 𝔱) hS
    (hst.mulIntegrand hW) hℓ hiso hρ (hc.mulIntegrand hW) hρS (hT.mulIntegrand hW hint) hinv
  have h' : (a.rCoreForm D hL 𝔫 r s c 𝔱 ρ).IsAEInvariant
      (D.rIntegrand hL 𝔫 r s fun x ↦ t.integrand x * W x) := by
    intro (w : ℓ⁺.gaugeGroup G)
    -- stated in between, as the unifier is slow on the two terms
    have h1 : ∀ᵐ y ∂D.rMeasure hL 𝔫 r s ρ, (D.rIntegrand hL 𝔫 r s fun x ↦ t.integrand x * W x)
        (a.rFieldAct w y) = (D.rIntegrand hL 𝔫 r s fun x ↦ t.integrand x * W x) y := h w
    exact h1
  exact h'.congr_ae ((hc.ae_integrand_mul_rCarried hρS hρ hT hpos W).mono fun _ ↦ Eq.symm)

end Invariance

end CoreTerm

end DensityTerm.ComponentForm.GaugeAction

end WilsonLoop

end CoreLean
