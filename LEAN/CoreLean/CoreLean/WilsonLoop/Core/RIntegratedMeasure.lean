module

public import CoreLean.WilsonLoop.Core.OperationHistory
public import CoreLean.WilsonLoop.Core.RelicDensity
public import CoreLean.WilsonLoop.Core.RIntegratedFields

/-!
# The measure of the fields of a term of `𝐑ϱ`

For a term `τ_t` with treated components `𝒳` and a first class `𝒳₁ ⊂ 𝒳`, the new term of the
operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`,
`thm:r-operation`(v)) has the fields of `Core/RIntegratedFields.lean`.  This file gives them their
measure: near a component `Y` of the second class, a relic region of the new label, the measure of
its fields has the density `κ_Y` (`Label.relicDensity`), the factor of `Y` in `eq:r-term`, with
respect to the reference measure `refMeasure`.  It differs from the measure of `thm:r-operation`(v)
by factors which belong there to the exponent or here to the integrand (`Label.relicDensity`).  So
almost every field `V_n` passes there the tests which `def:history`(iii)(c) records.

## Main definitions

Let `D` be the integrals over the old fields of the components, for a component form of `τ_t`.

* `DensityTerm.ComponentForm.ROperationData.relicBlock`: the new field `V_n` near a component `Y`,
  as a function of the fields of `Y`.
* `DensityTerm.ComponentForm.ROperationData.fieldDensity`, `fieldMeasure`: the density `κ_Y` as a
  function of the fields of `Y`, and the measure of these fields.
* `DensityTerm.ComponentForm.ROperationData.rMeasure`: the measure of the fields of the new term.
* `DensityTerm.ComponentForm.sliceSet`: the fields of `Y` on the slice `V_n = 1` on `G_r`.
* `DensityTerm.ComponentForm.ROperationData.relicSet`, `relicIndicator`: the fields of `Y` with
  `κ_Y ≠ 0` on the slice, and the product of the indicators of these sets.

## Main statements

* `rMeasure_eq_withDensity`, `prod_fieldDensity`: `rMeasure` has the density `∏_Y κ_Y(V_n)` with
  respect to the reference measure `rRefMeasure`.
* `ae_relicIndicator_eq_one`: the product of the indicators is `1` almost everywhere.
* `operationTestsPass_rBlock`: where it does not vanish, the tests of the relic regions of the
  operation pass.

## References

* Core, `def:r-operation`, `def:box-weight`(ii), `lem:r-term`, `eq:r-term`, `eq:box-density`,
  `thm:r-operation`(v), `def:density`(iv), `def:history`(iii)(c).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The slice of the box -/

namespace DensityTerm.ComponentForm

variable {t : DensityTerm C G n} {f : t.ComponentForm} (P : ROperationParams)
  (ρ : t.label.RChoice) (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4))
  (Y : Finset (C.pi n t.label.ord_le).Idx)

variable (f) in
/-- **The fields of a component `Y` of the new label on the slice `V_n = 1` on `G_r`** (Core,
`lem:box-slice`): those whose new field `V_n` equals `1` on the bonds of the set `G_r` of the box of
`Y` (`GField.slice`). -/
def sliceSet : Set (f.RField P ρ Y) :=
  Prod.snd ⁻¹' GField.slice (ρ.fieldBonds P Y) (t.label.boxGaugeTreeAt P Y (r Y))

/-- The fields of a component `Y` on the slice form a Borel set. -/
theorem measurableSet_sliceSet : MeasurableSet (f.sliceSet P ρ r Y) :=
  measurable_snd GField.measurableSet_slice

/-- **Almost every field of a component `Y` is on the slice**, for the reference measure (Core,
`def:box-weight`(ii), `thm:r-operation`(v)), whose factor on the bonds of `G_r` is the Dirac mass
at `1`. -/
theorem ae_mem_sliceSet : ∀ᵐ φ ∂f.refMeasure P ρ r Y, φ ∈ f.sliceSet P ρ r Y :=
  Measure.quasiMeasurePreserving_snd.ae (GField.ae_mem_slice (haar G))

end DensityTerm.ComponentForm

namespace DensityTerm.ComponentForm.ROperationData

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

variable {t : DensityTerm C G n} {f : t.ComponentForm} {P : ROperationParams}
  (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (ρ : t.label.RChoice)

/-- The new label of the operation. -/
local notation "ℓ⁺" => Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

/-! ### The new field near a component -/

variable {ρ} in
open Classical in
/-- **The new field `V_n` near a component `Y`, as a function of the fields of `Y`** (Core,
`def:density`(iv), `def:history`(iii)(c)): the new field of `Y` on its bonds, the old field `V_n` on
the other bonds with an end in `Y`, and `1` elsewhere.  At the fields of the new term it is `V_n`
there (`relicBlock_eq_relicField`). -/
def relicBlock {Y : Finset (C.pi n t.label.ord_le).Idx} (hY : Y ∈ t.label.largeComponents)
    (φ : f.RField P ρ Y) : GField G (C.cellNum n) :=
  t.label.relicField Y
    (GField.glue (ρ.fieldBonds P Y) φ.2 (f.rest (Function.update D.base ⟨Y, hY⟩ φ.1)))

variable {ρ} in
@[fun_prop]
theorem measurable_relicBlock {Y : Finset (C.pi n t.label.ord_le).Idx}
    (hY : Y ∈ t.label.largeComponents) : Measurable (D.relicBlock (ρ := ρ) hY) := by
  classical
  have hu : Measurable fun φ : f.RField P ρ Y ↦ Function.update D.base ⟨Y, hY⟩ φ.1 :=
    (measurable_update D.base (a := ⟨Y, hY⟩)).comp measurable_fst
  have h : Measurable fun φ : f.RField P ρ Y ↦
      GField.glue (ρ.fieldBonds P Y) φ.2 (f.rest (Function.update D.base ⟨Y, hY⟩ φ.1)) :=
    (GField.measurable_glue _).comp (measurable_snd.prodMk (f.measurable_rest.comp hu))
  exact (GField.measurable_glue _).comp
    (((GField.measurable_restrict _).comp h).prodMk measurable_const)

variable {hL ρ} in
/-- **At a field of the new term, `relicBlock` is the new field `V_n` near `Y`**, for a component
`Y` of the second class. -/
theorem relicBlock_eq_relicField (y : f.RSpace P hL ρ) (Y : ℓ⁺.largeComponents)
    (hY : Y.1 ∈ ρ.treated \ ρ.first) :
    D.relicBlock (ρ.treated_subset (mem_sdiff.1 hY).1) (y.2 Y) =
      t.label.relicField Y.1 (D.rBlock y) := by
  classical
  refine Label.relicField_congr fun b hb ↦ ?_
  have hbn : b ∉ ℓ⁺.haarBonds := Label.notMem_haarBonds_rLabel hY hb
  refine Eq.trans ?_ (GField.glue_of_notMem hbn).symm
  have hYt := ρ.treated_subset (mem_sdiff.1 hY).1
  by_cases hbf : b ∈ ρ.fieldBonds P Y.1
  · exact (GField.glue_of_mem hbf).trans (rRest_of_mem y.2 Y hbf).symm
  · have hbh : b ∉ t.label.haarBonds := fun hbh ↦
      hbf (Label.RChoice.mem_fieldBonds_of_mem_haarBonds hYt hb hbh hbn)
    refine (GField.glue_of_notMem hbf).trans
      (Eq.trans ?_ (rRest_of_notMem_fieldBonds y.2 Y hb hbf).symm)
    refine f.rest_congr ⟨Y.1, hYt⟩ _ _ ?_ b (mem_sdiff.2 ⟨hb, hbh⟩)
    rw [Function.update_self]
    exact (RFields.joinAt_of_notMem _ _ _ (mem_sdiff.1 hY).2).symm

/-! ### The measure of the fields -/

/-- **The density of the measure of the fields of a component `Y` of the new label** (Core,
`lem:r-term`, `eq:r-term`): `κ_Y` (`Label.relicDensity`) at the new field near `Y`, a function of
the fields of `Y`, if `Y` is of the second class; `1` for an untreated component. -/
def fieldDensity (Y : Finset (C.pi n t.label.ord_le).Idx) (φ : f.RField P ρ Y) : ℝ≥0 :=
  if hY : Y ∈ ρ.treated \ ρ.first then t.label.relicDensity P Y 𝔫 (r Y) s
    (D.relicBlock (ρ.treated_subset (mem_sdiff.1 hY).1) φ) else 1

@[fun_prop]
theorem measurable_fieldDensity (Y : Finset (C.pi n t.label.ord_le).Idx) :
    Measurable (D.fieldDensity 𝔫 r s ρ Y) := by
  unfold fieldDensity
  split_ifs
  · fun_prop
  · exact measurable_const

/-- **The measure of the fields of a component `Y` of the new label** (Core, `eq:r-term`,
`eq:box-density`, `def:history`(iii)(c)): for `Y` of the second class, the measure `τ_Y` of the old
fields times the measure with the density
`κ_Y = (1 - χ_n(Y^{∼-6})) 1{χ_{n,Λ} ≠ 0} w^r_Y/𝒩^r_Y` with respect to the Haar measure off `G_r` on
the slice `V_n = 1` on `G_r`; for an untreated `Y` the old measure `τ_Y`.

The measure of `Y` in `thm:r-operation`(v) has the cut-offs `k^r_Y` in place of `w^r_Y/𝒩^r_Y`, and
also the values of `χ_{n,Λ}`, the tests `Π^♭_Y` and the exponential `e^{𝖥_Y}`: see
`Label.relicDensity`. -/
def fieldMeasure (Y : Finset (C.pi n t.label.ord_le).Idx) : Measure (f.RField P ρ Y) :=
  (f.refMeasure P ρ r Y).withDensity fun φ ↦ D.fieldDensity 𝔫 r s ρ Y φ

instance (Y : Finset (C.pi n t.label.ord_le).Idx) : SigmaFinite (D.fieldMeasure 𝔫 r s ρ Y) := by
  rw [fieldMeasure]
  exact SigmaFinite.withDensity _

/-- **The measure of the fields of the new term** (Core, `def:density`(iv), `thm:r-operation`(v)):
the Haar measure of `V_n` on the Haar distributed bonds of the new label times the measures of the
fields of its components. -/
def rMeasure : Measure (f.RSpace P hL ρ) :=
  (Measure.pi fun _ ↦ haar G).prod
    (Measure.pi fun Y : ℓ⁺.largeComponents ↦ D.fieldMeasure 𝔫 r s ρ Y)

/-- **The measure of the new term has the density `∏_Y κ_Y` with respect to the reference
measure.** -/
theorem rMeasure_eq_withDensity : D.rMeasure hL 𝔫 r s ρ = (f.rRefMeasure P hL ρ r).withDensity
    fun y ↦ (∏ Y : ℓ⁺.largeComponents, D.fieldDensity 𝔫 r s ρ Y (y.2 Y) : ℝ≥0) := by
  have hm (Y : ℓ⁺.largeComponents) := (D.measurable_fieldDensity 𝔫 r s ρ Y).coe_nnreal_ennreal
  have (Y : ℓ⁺.largeComponents) : SigmaFinite ((f.refMeasure P ρ r Y).withDensity
      fun φ ↦ (D.fieldDensity 𝔫 r s ρ Y φ : ℝ≥0∞)) :=
    inferInstanceAs (SigmaFinite (D.fieldMeasure 𝔫 r s ρ Y))
  simp only [rMeasure, fieldMeasure, rRefMeasure, ENNReal.ofNNReal_finsetProd]
  rw [Measure.pi_withDensity hm]
  exact prod_withDensity_right
    (Finset.measurable_fun_prod _ fun Y _ ↦ (hm Y).comp (measurable_pi_apply Y))

instance : SigmaFinite (D.rMeasure hL 𝔫 r s ρ) := by
  unfold rMeasure
  infer_instance

/-- The measure of the new term is absolutely continuous with respect to the reference measure. -/
theorem rMeasure_absolutelyContinuous : D.rMeasure hL 𝔫 r s ρ ≪ f.rRefMeasure P hL ρ r := by
  rw [rMeasure_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

variable {hL ρ} in
/-- **The density of the measure of the new term is `∏_Y κ_Y(V_n)`**, the product over the second
class at the new field `V_n`, for a choice which treats small and old components. -/
theorem prod_fieldDensity (hρ : ρ.TreatsSmallOld P.toOperationParams) (y : f.RSpace P hL ρ) :
    ∏ Y : ℓ⁺.largeComponents, D.fieldDensity 𝔫 r s ρ Y (y.2 Y) =
      ∏ Y ∈ ρ.treated \ ρ.first, t.label.relicDensity P Y 𝔫 (r Y) s (D.rBlock y) := by
  classical
  have h (Y : ℓ⁺.largeComponents) : D.fieldDensity 𝔫 r s ρ Y (y.2 Y) =
      if Y.1 ∈ ρ.treated \ ρ.first then t.label.relicDensity P Y.1 𝔫 (r Y.1) s (D.rBlock y)
      else 1 := by
    rw [fieldDensity]
    split_ifs with hY
    · rw [D.relicBlock_eq_relicField y Y hY,
        Label.relicDensity_relicField (hρ _ (mem_sdiff.1 hY).1)]
    · rfl
  rw [prod_congr rfl fun Y _ ↦ h Y, prod_coe_sort ℓ⁺.largeComponents fun Y ↦
    if Y ∈ ρ.treated \ ρ.first then t.label.relicDensity P Y 𝔫 (r Y) s (D.rBlock y) else 1,
    prod_ite_mem, inter_eq_right.2 fun Y hY ↦ Label.mem_largeComponents_rLabel.2
      ⟨ρ.treated_subset (mem_sdiff.1 hY).1, (mem_sdiff.1 hY).2⟩]

/-! ### The fields which pass the tests of the relic regions -/

/-- **The fields of a component `Y` at which its density does not vanish, on the slice `V_n = 1` on
`G_r`** (Core, `def:history`(iii)(c)). -/
def relicSet (Y : Finset (C.pi n t.label.ord_le).Idx) : Set (f.RField P ρ Y) :=
  {φ | D.fieldDensity 𝔫 r s ρ Y φ ≠ 0} ∩ f.sliceSet P ρ r Y

theorem measurableSet_relicSet (Y : Finset (C.pi n t.label.ord_le).Idx) :
    MeasurableSet (D.relicSet 𝔫 r s ρ Y) :=
  (D.measurable_fieldDensity 𝔫 r s ρ Y (measurableSet_singleton 0).compl).inter
    (measurableSet_sliceSet P ρ r Y)

/-- Almost every field of a component of the new label is in `relicSet`. -/
theorem ae_mem_relicSet (Y : Finset (C.pi n t.label.ord_le).Idx) :
    ∀ᵐ φ ∂D.fieldMeasure 𝔫 r s ρ Y, φ ∈ D.relicSet 𝔫 r s ρ Y := by
  rw [fieldMeasure, ae_withDensity_iff (D.measurable_fieldDensity 𝔫 r s ρ Y).coe_nnreal_ennreal]
  exact (ae_mem_sliceSet P ρ r Y).mono fun φ hφ h0 ↦ ⟨ENNReal.coe_ne_zero.1 h0, hφ⟩

/-- **The product of the indicators of the sets `relicSet`** of the components of the new label,
each a function of the fields of its component.  It is `1` almost everywhere for the measure of the
new term (`ae_relicIndicator_eq_one`), so as a factor of the integrand it changes no integral.  It
is there because the histories are read at every field at which the integrand does not vanish. -/
def relicIndicator (y : f.RSpace P hL ρ) : ℝ :=
  ∏ Y : ℓ⁺.largeComponents, (D.relicSet 𝔫 r s ρ Y).indicator 1 (y.2 Y)

@[fun_prop]
theorem measurable_relicIndicator : Measurable (D.relicIndicator hL 𝔫 r s ρ) :=
  Finset.measurable_fun_prod _ fun Y _ ↦
    (measurable_one.indicator (D.measurableSet_relicSet 𝔫 r s ρ Y)).comp
      ((measurable_pi_apply Y).comp measurable_snd)

/-- **The product of the indicators is `1` almost everywhere** for the measure of the new term. -/
theorem ae_relicIndicator_eq_one :
    ∀ᵐ y ∂D.rMeasure hL 𝔫 r s ρ, D.relicIndicator hL 𝔫 r s ρ y = 1 := by
  have h (Y : ℓ⁺.largeComponents) : ∀ᵐ y ∂D.rMeasure hL 𝔫 r s ρ, y.2 Y ∈ D.relicSet 𝔫 r s ρ Y :=
    ((Measure.quasiMeasurePreserving_eval _ Y).comp Measure.quasiMeasurePreserving_snd).ae
      (D.ae_mem_relicSet 𝔫 r s ρ Y)
  filter_upwards [ae_all_iff.2 h] with y hy
  exact prod_eq_one fun Y _ ↦ Set.indicator_of_mem (hy Y) _

variable {D hL 𝔫 r s ρ} {y : f.RSpace P hL ρ}

theorem relicIndicator_mem_Icc : D.relicIndicator hL 𝔫 r s ρ y ∈ Set.Icc (0 : ℝ) 1 :=
  unitInterval.prod_mem fun _ _ ↦ ⟨Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _,
    Set.indicator_le_self' (fun _ _ ↦ zero_le_one) _⟩

/-- Where the product of the indicators does not vanish, the fields of every component are in
`relicSet`. -/
theorem relicIndicator_ne_zero_iff :
    D.relicIndicator hL 𝔫 r s ρ y ≠ 0 ↔ ∀ Y : ℓ⁺.largeComponents, y.2 Y ∈ D.relicSet 𝔫 r s ρ Y := by
  simp [relicIndicator, prod_ne_zero_iff]

/-- **On the slice the new field `V_n` equals `1` on `G_r`**, for a small and old component of the
second class. -/
theorem rBlock_eq_one {Y : ℓ⁺.largeComponents} (hY : Y.1 ∈ ρ.treated \ ρ.first)
    (hYs : t.label.IsSmallOld P.toOperationParams Y.1)
    (h : y.2 Y ∈ f.sliceSet P ρ r Y)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ t.label.boxGaugeTreeAt P Y.1 (r Y.1)) :
    D.rBlock y b.1 b.2 = 1 := by
  have hbf : b ∈ ρ.fieldBonds P Y.1 := by
    rw [Label.RChoice.fieldBonds_eq (mem_sdiff.1 hY).1 hYs]
    exact mem_union_left _ (Scales.gaugeTree_pointsIn_subset_bondsMeeting _ _ hb)
  exact (GField.glue_of_notMem (Label.notMem_haarBonds_rLabel hY
    (ρ.fieldBonds_subset_regionBonds hbf))).trans ((rRest_of_mem y.2 Y hbf).trans (h ⟨b, hbf⟩ hb))

/-- **Where the product of the indicators does not vanish, the tests of the relic regions of the
operation pass at the new field `V_n`** (Core, `def:history`(iii)(c)), for an operation with the
numbers which the histories record and a choice which treats small and old components. -/
theorem operationTestsPass_rBlock {H : HistoryNumbers C G}
    (h𝔫 : 𝔫.toHistoryTests = H.toHistoryTests) (hP : H.op n = P) (hs : H.boxSmallness = s)
    (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (hy : ∀ Y : ℓ⁺.largeComponents, y.2 Y ∈ D.relicSet 𝔫 r s ρ Y) :
    H.OperationTestsPass ρ (D.rBlock y) := by
  subst hP hs
  intro Y hY
  have hYs := hρ Y (mem_sdiff.1 hY).1
  let Y' : ℓ⁺.largeComponents := ⟨Y, Label.mem_largeComponents_rLabel.2
    ⟨ρ.treated_subset (mem_sdiff.1 hY).1, (mem_sdiff.1 hY).2⟩⟩
  refine HistoryNumbers.relicTestsPass_of_relicDensity_ne_zero h𝔫 (R := r Y) ?_ fun b hb ↦ ?_
  · have h : D.fieldDensity 𝔫 r H.boxSmallness ρ Y (y.2 Y') ≠ 0 := (hy Y').1
    rwa [fieldDensity, dite_eq_left hY, D.relicBlock_eq_relicField y Y' hY] at h
  · exact (Label.relicField_of_mem (hYs.treatedBoxBonds_subset_regionBonds
      (Scales.gaugeTree_pointsIn_subset_bondsMeeting _ _ hb))).trans
        (rBlock_eq_one (Y := Y') hY hYs (hy Y').2 hb)

end DensityTerm.ComponentForm.ROperationData

end WilsonLoop

end CoreLean
