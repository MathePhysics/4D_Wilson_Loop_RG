module

public import CoreLean.WilsonLoop.Core.CarriedStep
public import CoreLean.WilsonLoop.Core.InitialDensity
public import CoreLean.WilsonLoop.Core.LabelGaugeGroup
public import CoreLean.WilsonLoop.Core.OuterVariables
public import CoreLean.WilsonLoop.Core.StageLocality
public import CoreLean.WilsonLoop.Core.TermStepIdentity
public import CoreLean.WilsonLoop.Proof.Haar

/-!
# The gauge transformations of a label on the fields of a term — `lem:step-term`

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, the proof of `lem:step-term`, "The identity of
the step") shows that the integrand of a term, as a function of `V_n` at fixed fields of the
components of `Z_n`, does not change under the transformations `ũ` of the gauge fixing of the step.
These are `id` near `Z_n`, so they move the field `V_n` only.  To prove this by induction along the
construction one needs an action of a larger group, which moves the fields of the components too:
the variables of a step become fields of the components of the next term.

This file defines such an action of the group `𝒢(ℓ)` of the label (`Label.gaugeGroup`) on the
product structure of a term (`DensityTerm.ComponentForm`, `def:density`(iv)): `w` acts on `V_n` by
the gauge transformation of `T^{(n)}` which it induces, and on the fields of each component `X` by a
map preserving `τ_X`.

## Main definitions

* `CoreLean.WilsonLoop.Label.latticeGauge`: the gauge transformation of `T^{(n)}` which a
  transformation of `T^{(0)}` induces, by its values at the points of `T^{(n)}`.
* `CoreLean.WilsonLoop.DensityTerm.ComponentForm.GaugeAction`: the action on a component form;
  `GaugeAction.fieldAct`: the maps of the fields of the term.
* `GaugeAction.IsInvariant`: a function of the fields is invariant under these maps.
* `GaugeAction.StateCovariant`: the state of the term transforms with the fields.
* `GaugeAction.ofOrdZero`: the action at the order `0`, where there are no components;
  `GaugeAction.mulIntegrand`: that of the term with a further factor.

## Main statements

* `GaugeAction.toBlock_fieldAct`: the map to `V_n` commutes with the action.
* `GaugeAction.measurable_fieldAct`, `GaugeAction.measurePreserving_fieldAct`: the maps are Borel,
  jointly in the transformation and the field, and preserve the measure of the term.
* `Density.isInvariant_initialTerm`, `Density.stateCovariant_initialTerm`: the term of `ϱ₀`.

## Implementation notes

* **Not in the Core**, which reads the invariance off the closed formula of the integrand.
* **The data where the label has them.**  A step writes on the layer `n` a field which at the bonds
  meeting `Ω_{n+1}` is not `V_n`, integrated out there, but a field without meaning, which does not
  transform.  So `StateCovariant` compares the data on `Label.termDataBonds` only: the bonds of the
  scales `j ≤ n` with no end in `Ω_{j+1}`.
* **The state is apart.**  The invariance on the fibres needs the measure and the integrand only, so
  the covariance of the state is a property of an action and not a part of it.

## References

* Core `def:density`(iv), `lem:step-term`, `thm:step-identity`, `lem:stage-invariance`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

namespace Label

variable (ℓ : Label C n)

/-- **The gauge transformation of `T^{(n)}` induced by one of `T^{(0)}`**: its values at the points
of `T^{(n)}`, the centres of the cells.  `Data.gauge` acts by it on the datum of the scale `n`. -/
def latticeGauge (w : Site C.size → G.carrier) : GaugeTransform G.carrier (C.cellNum n) :=
  GaugeTransform.ofFun fun y ↦ w ((C.cells n ℓ.ord_le).centre y)

/-- The induced transformation of `T^{(n)}` is a Borel function of that of `T^{(0)}`. -/
theorem measurable_latticeGauge : Measurable (ℓ.latticeGauge (G := G)) :=
  GaugeTransform.measurable_ofFun.comp (.of_eval fun _ ↦ measurable_pi_apply _)

/-- **The datum of the scale `n` transforms by the induced gauge transformation of `T^{(n)}`**
(Core `lem:average`(iii); `Data.gauge_apply_of_le`). -/
theorem gauge_apply_ord (V : Data G C.toScales) (w : Site C.size → G.carrier) :
    V.gauge w n = ℓ.latticeGauge w • V n :=
  Data.gauge_apply_of_le _ _ ℓ.ord_le

/-- A function constant on the cells of `T^{(n)}` induces the transformation of its values. -/
theorem latticeGauge_blockConst (u : GaugeTransform G.carrier (C.cellNum n)) :
    ℓ.latticeGauge ((C.cells n ℓ.ord_le).blockConst u) = u :=
  GaugeTransform.ext fun y ↦ (C.cells n ℓ.ord_le).blockConst_centre u y

end Label

namespace DensityTerm.ComponentForm

variable [CompactSpace G.carrier]

/-- **An action of the gauge transformations of the label on the product structure of a term** (see
the module docstring; Core `def:density`(iv), `lem:step-term`): the group `𝒢(ℓ)` acts on the fields
of every component `X` of `Z_n` by maps preserving `τ_X`, so that the field `V_n` off the Haar bonds
transforms by the induced transformation of `T^{(n)}`, and a transformation which is `id` within
`a_n` of `X` fixes the fields of `X`. -/
structure GaugeAction {t : DensityTerm C G n} (f : t.ComponentForm) where
  /-- The action on the fields of the component `X`. -/
  act : ∀ X : t.label.largeComponents, t.label.gaugeGroup G →* Equiv.Perm (f.Φ X)
  /-- The action on the fields of a component is Borel, jointly in the transformation and the
  fields. -/
  measurable_act : ∀ X : t.label.largeComponents,
    Measurable fun p : t.label.gaugeGroup G × f.Φ X ↦ act X p.1 p.2
  /-- The action on the fields of the component `X` preserves the measure `τ_X`. -/
  measurePreserving_act : ∀ (X : t.label.largeComponents) (w : t.label.gaugeGroup G),
    MeasurePreserving (act X w) (f.τ X) (f.τ X)
  /-- A transformation which is `id` within `a_n` of `X` fixes the fields of `X`. -/
  act_of_eq_one : ∀ (X : t.label.largeComponents) (w : t.label.gaugeGroup G),
    (∀ x ∈ siteNbhd ((C.pi n t.label.ord_le).unionSites X) (C.L ^ n), w.1 x = 1) →
      ∀ φ, act X w φ = φ
  /-- The field `V_n` off the Haar bonds transforms by the induced transformation. -/
  rest_act : ∀ (w : t.label.gaugeGroup G) (φ : f.Fields), ∀ b ∉ t.haarBonds,
    f.rest (fun X ↦ act X w (φ X)) b.1 b.2 = (t.label.latticeGauge w.1 • f.rest φ) b.1 b.2
  /-- The density `w_X(V_n, φ_X)` of the measure of the component `X` is invariant when `V_n` and
  the fields of `X` move together. -/
  weight_act : ∀ (X : t.label.largeComponents) (w : t.label.gaugeGroup G)
    (V : GField G (C.cellNum n)) (φ : f.Φ X),
    f.weight X (t.label.latticeGauge w.1 • V) (act X w φ) = f.weight X V φ

namespace GaugeAction

section DensityTerm

variable {t : DensityTerm C G n} {f : t.ComponentForm} (a : f.GaugeAction)

/-- **The map of the fields of a term by `w ∈ 𝒢(ℓ)`**: the induced gauge transformation on `V_n` at
the Haar bonds, and the action on the fields of the components. -/
def fieldAct (w : t.label.gaugeGroup G) (x : t.Field) : t.Field :=
  f.fibrePoint (fun X ↦ a.act X w ((f.split x).2 X)) (t.label.latticeGauge w.1 • (f.split x).1)

@[simp]
theorem split_fieldAct (w : t.label.gaugeGroup G) (x : t.Field) :
    f.split (a.fieldAct w x) = (t.label.latticeGauge w.1 • (f.split x).1,
      fun X ↦ a.act X w ((f.split x).2 X)) :=
  split_fibrePoint _ _

/-- The field `V_n` glued from the split fields moves by the induced transformation when the
field on the Haar bonds and the fields of the components move. -/
theorem glue_smul_rest_act (w : t.label.gaugeGroup G)
    (p : (t.haarBonds → G.carrier) × f.Fields) :
    GField.glue t.haarBonds (t.label.latticeGauge w.1 • p.1) (f.rest fun X ↦ a.act X w (p.2 X)) =
      t.label.latticeGauge w.1 • GField.glue t.haarBonds p.1 (f.rest p.2) := by
  funext μ y
  by_cases hb : (μ, y) ∈ t.haarBonds
  · rw [GField.glue_of_mem hb, GaugeTransform.smul_apply, GField.glue_of_mem hb]
    rfl
  · rw [GField.glue_of_notMem hb, GaugeTransform.smul_apply, GField.glue_of_notMem hb]
    exact a.rest_act w _ _ hb

/-- **The map to `V_n` commutes with the action.** -/
@[simp]
theorem toBlock_fieldAct (w : t.label.gaugeGroup G) (x : t.Field) :
    t.toBlock (a.fieldAct w x) = t.label.latticeGauge w.1 • t.toBlock x := by
  rw [f.toBlock_eq, f.toBlock_eq, split_fieldAct]
  exact a.glue_smul_rest_act w (f.split x)

/-- The maps of the fields are Borel, jointly in the transformation and the field. -/
theorem measurable_fieldAct :
    Measurable fun p : t.label.gaugeGroup G × t.Field ↦ a.fieldAct p.1 p.2 := by
  have hs : Measurable fun p : t.label.gaugeGroup G × t.Field ↦ f.split p.2 :=
    f.split.measurable.comp measurable_snd
  refine f.measurable_fibrePoint.comp (Measurable.prodMk (.of_eval fun X ↦ ?_) ?_)
  · exact (a.measurable_act X).comp
      (measurable_fst.prodMk ((measurable_pi_apply X).comp (measurable_snd.comp hs)))
  · exact ((t.label.measurable_latticeGauge.comp measurable_subtype_coe).comp measurable_fst).smul
      (measurable_fst.comp hs)

/-- **The maps of the fields preserve the measure of the term** (Core `def:density`(iv)): the Haar
measure of `V_n` is invariant under the gauge transformations, `τ_X` under the action, and so is
the density `∏_X w_X` of the measure of the term (`weight_act`). -/
theorem measurePreserving_fieldAct (w : t.label.gaugeGroup G) :
    MeasurePreserving (a.fieldAct w) t.measure t.measure := by
  set g : (t.haarBonds → G.carrier) × f.Fields → (t.haarBonds → G.carrier) × f.Fields :=
    fun p ↦ (t.label.latticeGauge w.1 • p.1, fun X ↦ a.act X w (p.2 X))
  have hg : MeasurePreserving g ((Measure.pi fun _ ↦ haar G).prod f.componentMeasure)
      ((Measure.pi fun _ ↦ haar G).prod f.componentMeasure) :=
    (measurePreserving_smul_bonds _ _).prod
      (measurePreserving_pi _ _ fun X ↦ a.measurePreserving_act X w)
  set d : (t.haarBonds → G.carrier) × f.Fields → ℝ≥0∞ :=
    fun p ↦ (f.totalWeight p.2 (GField.glue t.haarBonds p.1 (f.rest p.2)) : ℝ≥0∞)
  have hd : d ∘ g = d := funext fun p ↦ by
    simp only [d, g, Function.comp_apply, a.glue_smul_rest_act w p, totalWeight]
    exact congrArg _ (Finset.prod_congr rfl fun X _ ↦ a.weight_act X w _ _)
  have hdg : MeasurePreserving g
      (((Measure.pi fun _ ↦ haar G).prod f.componentMeasure).withDensity d)
      (((Measure.pi fun _ ↦ haar G).prod f.componentMeasure).withDensity d) := by
    refine ⟨hg.measurable, ?_⟩
    conv_lhs => rw [← hd]
    rw [Measure.map_withDensity_comp _ hg.measurable
      f.measurable_splitWeight.coe_nnreal_ennreal, hg.map_eq]
  exact f.measurePreserving_splitWeight.symm.comp (hdg.comp f.measurePreserving_splitWeight)

/-- **A transformation which is `id` near the components moves the field `V_n` only** (Core, the
proof of `lem:step-term`). -/
theorem fieldAct_fibrePoint_of_eq_one {w : t.label.gaugeGroup G}
    (hw : ∀ x ∈ siteNbhd (t.label.Z n) (C.L ^ n), w.1 x = 1) (φ : f.Fields)
    (Vj : t.haarBonds → G.carrier) :
    a.fieldAct w (f.fibrePoint φ Vj) = f.fibrePoint φ (t.label.latticeGauge w.1 • Vj) := by
  rw [fieldAct, split_fibrePoint]
  congr 1
  funext X
  exact a.act_of_eq_one X w (fun x hx ↦ hw x (siteNbhd_mono
    (Label.unionSites_subset_Z_of_mem_largeComponents X.2) le_rfl hx)) (φ X)

include a in
/-- **The densities of the components do not see a transformation which is `id` near the
components**: by `weight_act`, as such a transformation fixes their fields (`act_of_eq_one`). -/
theorem totalWeight_smul_of_eq_one {w : t.label.gaugeGroup G}
    (hw : ∀ x ∈ siteNbhd (t.label.Z n) (C.L ^ n), w.1 x = 1) (φ : f.Fields)
    (V : GField G (C.cellNum n)) :
    f.totalWeight φ (t.label.latticeGauge w.1 • V) = f.totalWeight φ V := by
  refine Finset.prod_congr rfl fun X _ ↦ ?_
  conv_lhs => rw [← a.act_of_eq_one X w (fun x hx ↦ hw x (siteNbhd_mono
    (Label.unionSites_subset_Z_of_mem_largeComponents X.2) le_rfl hx)) (φ X)]
  exact a.weight_act X w V (φ X)

/-- **A function of the fields of the term is invariant under the action** of the gauge
transformations of its label. -/
def IsInvariant {α : Type*} (F : t.Field → α) : Prop :=
  ∀ w x, F (a.fieldAct w x) = F x

variable {a} in
/-- A function of two invariant functions is invariant. -/
theorem IsInvariant.comp₂ {α β γ : Type*} {F : t.Field → α} {F' : t.Field → β}
    (h : a.IsInvariant F) (h' : a.IsInvariant F') (g : α → β → γ) :
    a.IsInvariant fun x ↦ g (F x) (F' x) :=
  fun w x ↦ congrArg₂ g (h w x) (h' w x)

/-- A gauge-invariant function of the block field is invariant under the action. -/
theorem isInvariant_comp_toBlock {α : Type*} {F : GField G (C.cellNum n) → α}
    (hF : ∀ (u : GaugeTransform G.carrier (C.cellNum n)) V, F (u • V) = F V) :
    a.IsInvariant fun x ↦ F (t.toBlock x) :=
  fun w x ↦ by simp only [a.toBlock_fieldAct, hF]

end DensityTerm

/-! ### The invariance on the fibres under the transformations of the step -/

section CoreTerm

variable {t : CoreTerm C G n} {f : t.ComponentForm} (a : f.GaugeAction)

/-- **The state of the term transforms with its fields** under the action: the data by `w`, on the
bonds `𝖣` where the label has them (`Label.termDataBonds`, see the implementation notes); the outer
variables by the adjoint action; and the pending variables, which belong to the relic regions, not
at all. -/
structure StateCovariant : Prop where
  /-- The data transform by `w` on the bonds where the label has them. -/
  data_fieldAct : ∀ w x, Set.EqOn (t.data (a.fieldAct w x)).toBond ((t.data x).gauge w.1).toBond
    t.label.termDataBonds
  /-- The outer variables transform by the adjoint action of `w`. -/
  outerVariables_fieldAct : ∀ w x, t.outerVariables (a.fieldAct w x) =
    C.adLatticeForms (fun y ↦ (w.1 y : (Matrix (Fin N) (Fin N) ℂ)ˣ)) (t.outerVariables x)
  /-- The pending variables do not change. -/
  pending_fieldAct : ∀ w x, t.pending (a.fieldAct w x) = t.pending x

/-- **The action on the term with a further factor in its integrand**, whose fields and measure are
those of the term. -/
def mulIntegrand (W : t.Field → ℂ) (hW : Measurable W) : (f.mulIntegrand W hW).GaugeAction where
  act := a.act
  measurable_act := a.measurable_act
  measurePreserving_act := a.measurePreserving_act
  act_of_eq_one := a.act_of_eq_one
  rest_act := a.rest_act
  weight_act := a.weight_act

variable {a} in
/-- The integrand with a further factor is invariant if the integrand and the factor are. -/
theorem IsInvariant.mulIntegrand (h : a.IsInvariant t.integrand) {W : t.Field → ℂ}
    (hW : Measurable W) (hWa : a.IsInvariant W) :
    (a.mulIntegrand W hW).IsInvariant (t.mulIntegrand W hW).integrand :=
  h.comp₂ hWa (· * ·)

end CoreTerm

/-! ### The order zero -/

/-- **The action at the order `0`**, for every component form: there are no components, and every
bond is a Haar bond. -/
def ofOrdZero {t : DensityTerm C G 0} (f : t.ComponentForm) : f.GaugeAction :=
  have : IsEmpty t.label.largeComponents :=
    Finset.isEmpty_coe_sort.2 (Label.largeComponents_eq_empty_of_Z_eq_empty t.label.Z_zero)
  { act := fun X ↦ isEmptyElim X
    measurable_act := fun X ↦ isEmptyElim X
    measurePreserving_act := fun X ↦ isEmptyElim X
    act_of_eq_one := fun X ↦ isEmptyElim X
    rest_act := fun _ _ b hb ↦ absurd (by rw [haarBonds_of_ord_zero]; exact mem_univ b) hb
    weight_act := fun X ↦ isEmptyElim X }

end GaugeAction

end DensityTerm.ComponentForm

/-! ### The term of `ϱ₀` -/

namespace Density

open DensityTerm.ComponentForm

variable [CompactSpace G.carrier] {g₀ : ℝ} {f : (initialTerm (C := C) (G := G) g₀).ComponentForm}
  (a : f.GaugeAction)

/-- **The weight of `ϱ₀` is invariant under every action** (Core, the proof of `thm:inductive`, the
order `0`): it is a gauge-invariant function of `V₀` (`initialWeight_smul`). -/
theorem isInvariant_initialTerm : a.IsInvariant (initialTerm (C := C) (G := G) g₀).integrand :=
  a.isInvariant_comp_toBlock (initialWeight_smul g₀)

/-- **The state of the term of `ϱ₀` transforms with its fields**: the datum of the scale `0` is the
field, and there are no outer and no pending variables. -/
theorem stateCovariant_initialTerm : a.StateCovariant where
  data_fieldAct w x := by
    rintro ⟨j, b⟩ ⟨hj, -⟩
    obtain rfl := Nat.le_zero.1 hj
    simp only [Data.toBond_apply]
    rw [(initialTerm (C := C) (G := G) g₀).label.gauge_apply_ord]
    exact congrFun (congrFun (a.toBlock_fieldAct w x) b.1) b.2
  outerVariables_fieldAct w x := by
    funext j μ y
    rcases le_or_gt j C.k with hj | hj
    · rw [Scales.adLatticeForms_of_le _ _ hj]
      have h0 (x) : (initialTerm (C := C) (G := G) g₀).outerVariables x j μ y = 0 := by
        rw [CoreTerm.outerVariables_eq_latticeForm, Scales.latticeForm_apply hj]; rfl
      simp only [AdF1, h0]
      simp [Ad]
    · rw [Scales.adLatticeForms_of_lt _ _ hj]; rfl
  pending_fieldAct _ _ := rfl

end Density

end WilsonLoop

end CoreLean
