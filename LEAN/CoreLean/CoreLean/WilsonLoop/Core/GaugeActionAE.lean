module

public import CoreLean.WilsonLoop.Core.ComponentGaugeAction
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ProdAE

/-!
# Invariance at almost every field under the action of the label's gauge group — `lem:step-term`

`DensityTerm.ComponentForm.GaugeAction.IsInvariant` asks that a function of the fields of a term is
unchanged by the action of the gauge transformations of the label at *every* field.  The proofs of
Core `lem:step-term` and `lem:stage-invariance` (`Continuum Limit Drafts/BALABAN_CORE.tex`)
integrate the function against the measure of the term, so that they use the invariance at
*almost every* field only, and the integrands of a density are known only up to null sets
(`def:density`(iv)).  This file has the almost-everywhere form of the notion.

## Main definitions

* `DensityTerm.ComponentForm.GaugeAction.IsAEInvariant`: for every transformation `w`, at almost
  every field `x`, `F(w · x) = F(x)`.

* `GaugeAction.IsRunInvariant`: **the gauge invariance of a term which an induction along the run
  carries**, for a further factor `W` of the integrand, the carried loop of [WL] `eq:carried-step`:
  the state transforms with the fields, and the integrand and its product with `W` are invariant at
  almost every field.

## Main statements

* `GaugeAction.IsInvariant.isAEInvariant`: the pointwise special case.
* `GaugeAction.IsAEInvariant.comp₂`, `GaugeAction.IsAEInvariant.mulIntegrand`: a function of two
  invariant functions is invariant, and so is the integrand with a further invariant factor.
* `GaugeAction.StateCovariant.mulIntegrand`: the state of a term with a further factor transforms
  with its fields if that of the term does.

* `GaugeAction.IsAEInvariant.isStepGaugeInvariant`: **if the integrand is invariant under the action
  at almost every field, then `Φ` is invariant on almost every fibre under the gauge transformations
  of the step** (the proof of `lem:step-term`).
* `Density.isRunInvariant_initialTerm`: the term of `ϱ₀` has the property of the run, with a
  gauge-invariant function of `V₀`.

## Implementation notes

* **The order of the quantifiers.**  The null set may depend on the transformation.  The other
  order, "at almost every field, for every `w`", is stronger, the group being uncountable, and is
  not what a change of variables by one `w` at a time gives.
* **The product with `W`.**  `IsRunInvariant` does not ask that `W` itself is invariant, which is
  not kept: the carried factor is a quotient of integrands, arbitrary where the integrand vanishes.

## References

* Core `def:density`(iv), `lem:step-term`, `lem:stage-invariance`, `thm:inductive`.
* [WL] (`Continuum Limit Manuscripts/WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `prop:step-identity`,
  `eq:carried-step`.
-/

@[expose] public section

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

namespace DensityTerm.ComponentForm.GaugeAction

section DensityTerm

variable {t : DensityTerm C G n} {f : t.ComponentForm} (a : f.GaugeAction)

/-- **A function of the fields of the term is invariant under the action at almost every field**:
for *every* gauge transformation `w` of the label, at *almost every* field `x` for the measure of
the term, `F(w · x) = F(x)`.  The null set may depend on `w`; the other order of the quantifiers is
not asked. -/
def IsAEInvariant {α : Type*} (F : t.Field → α) : Prop :=
  ∀ w, ∀ᵐ x ∂t.measure, F (a.fieldAct w x) = F x

variable {a}

/-- A function invariant at every field is invariant at almost every field. -/
theorem IsInvariant.isAEInvariant {α : Type*} {F : t.Field → α} (h : a.IsInvariant F) :
    a.IsAEInvariant F :=
  fun w ↦ ae_of_all _ (h w)

/-- A function of two functions which are invariant at almost every field is too. -/
theorem IsAEInvariant.comp₂ {α β γ : Type*} {F : t.Field → α} {F' : t.Field → β}
    (h : a.IsAEInvariant F) (h' : a.IsAEInvariant F') (g : α → β → γ) :
    a.IsAEInvariant fun x ↦ g (F x) (F' x) := fun w ↦ by
  filter_upwards [h w, h' w] with x hx hx'
  rw [hx, hx']

end DensityTerm

/-- The integrand with a further factor is invariant at almost every field if the integrand and the
factor are. -/
theorem IsAEInvariant.mulIntegrand {t : CoreTerm C G n} {f : t.ComponentForm} {a : f.GaugeAction}
    (h : a.IsAEInvariant t.integrand) {W : t.Field → ℂ} (hW : Measurable W)
    (hWa : a.IsAEInvariant W) :
    (a.mulIntegrand W hW).IsAEInvariant (t.mulIntegrand W hW).integrand :=
  h.comp₂ hWa (· * ·)

/-- The state of a term with a further factor in its integrand transforms with its fields if that of
the term does: the state and the action are the same. -/
theorem StateCovariant.mulIntegrand {t : CoreTerm C G n} {f : t.ComponentForm} {a : f.GaugeAction}
    (h : a.StateCovariant) {W : t.Field → ℂ} (hW : Measurable W) :
    (a.mulIntegrand W hW).StateCovariant :=
  ⟨h.data_fieldAct, h.outerVariables_fieldAct, h.pending_fieldAct⟩

/-- **If the integrand of a term is invariant under the action, at almost every field for each
transformation, then `Φ` is invariant on almost every fibre under the gauge transformations of the
step** (Core, the proof of `lem:step-term`, "The identity of the step": "So `Φ(V^u_n) = Φ(V_n)`"):
the lift `ũ` of such a transformation `u` belongs to the group of the label
(`Label.blockConst_mem_gaugeGroup`) and is `id` near the components, so it moves `V_n` only, by `u`;
the test function is gauge invariant (`HistoryTests.labelTest_gauge`); and by the theorem of Fubini
the invariance at almost every field for every `u` is that for almost every `u` at almost every
field of almost every fibre.  With a further factor in the integrand ([WL], the proof of
`prop:step-identity`: "We show that `𝒲_k(V_k^u) = 𝒲_k(V_k)` for these `u`") it is applied to
`IsAEInvariant.mulIntegrand`. -/
theorem IsAEInvariant.isStepGaugeInvariant [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm}
    {a : f.GaugeAction} (h : a.IsAEInvariant t.integrand) (c : DensityConstants C G)
    (hk : n < C.k) : f.IsStepGaugeInvariant c hk := by
  unfold DensityTerm.ComponentForm.IsStepGaugeInvariant Label.IsStepGaugeInvariant
  refine ae_all_iff.2 fun P ↦ ?_
  have hu (u : C.offCentrePoints n hk (t.label.gaugePoints hk P) → G.carrier) :
      ∀ z ∉ C.offCentrePoints n hk (t.label.gaugePoints hk ∅),
        C.extendOne n hk (t.label.gaugePoints hk P) u z = 1 := fun z hz ↦
    Scales.extendOne_apply_of_notMem u fun hz' ↦
      hz (Scales.offCentrePoints_mono (t.label.gaugePoints_subset_gaugePoints_empty P) hz')
  let w (u : C.offCentrePoints n hk (t.label.gaugePoints hk P) → G.carrier) :
      t.label.gaugeGroup G :=
    ⟨(C.cells n hk.le).blockConst (C.extendOne n hk (t.label.gaugePoints hk P) u),
      Label.blockConst_mem_gaugeGroup (hu u)⟩
  have hw : Measurable w := Measurable.subtype_mk
    ((CubeGrid.measurable_blockConst _).comp (Scales.measurable_extendOne _))
  have hR := t.measurable_reducedIntegrand c
  have hred : a.IsAEInvariant (t.reducedIntegrand c) :=
    h.comp₂ (a.isInvariant_comp_toBlock fun u V ↦
      c.historyTests.labelTest_gauge t.label V u).isAEInvariant fun z s ↦ z / (s : ℂ)
  have key : ∀ᵐ x ∂t.measure,
      ∀ᵐ u ∂(Measure.pi fun _ : C.offCentrePoints n hk (t.label.gaugePoints hk P) ↦ haar G),
        t.reducedIntegrand c (a.fieldAct (w u) x) = t.reducedIntegrand c x :=
    (AEStronglyMeasurable.ae_ae_eq_comm (f := fun u x ↦ t.reducedIntegrand c (a.fieldAct (w u) x))
      (g := fun _ x ↦ t.reducedIntegrand c x)
      (hR.comp (a.measurable_fieldAct.comp ((hw.comp measurable_fst).prodMk
        measurable_snd))).aestronglyMeasurable
      (hR.comp measurable_snd).aestronglyMeasurable).1 (.of_forall fun u ↦ hred (w u))
  filter_upwards [f.ae_ae_fibrePoint key] with φ hφ
  filter_upwards [hφ] with v hv
  have hv' : ∀ᵐ u ∂(Measure.pi fun _ : C.offCentrePoints n hk (t.label.gaugePoints hk P) ↦ haar G),
      f.totalWeight φ (GField.glue t.haarBonds v (f.rest φ)) ≠ 0 →
        t.reducedIntegrand c (a.fieldAct (w u) (f.fibrePoint φ v)) =
          t.reducedIntegrand c (f.fibrePoint φ v) := by
    by_cases h0 : f.totalWeight φ (GField.glue t.haarBonds v (f.rest φ)) = 0
    · exact .of_forall fun _ h ↦ absurd h0 h
    · filter_upwards [hv h0] with u h' _ using h'
  filter_upwards [hv'] with u h'
  have hone : ∀ x ∈ siteNbhd (t.label.Z n) (C.L ^ n), (w u).1 x = 1 := fun x hx ↦
    Label.blockConst_eq_one_of_notMem_gaugeRegion (hu u)
      (Label.notMem_gaugeRegion_of_mem_siteNbhd le_rfl hk hx)
  have e : t.label.latticeGauge (w u).1 =
      GaugeTransform.ofFun (C.extendOne n hk (t.label.gaugePoints hk P) u) :=
    t.label.latticeGauge_blockConst (G := G)
      (GaugeTransform.ofFun (C.extendOne n hk (t.label.gaugePoints hk P) u))
  -- the transformation moves the field on the Haar bonds only, and not the densities
  have hgl : GField.glue t.haarBonds (t.label.latticeGauge (w u).1 • v) (f.rest φ) =
      t.label.latticeGauge (w u).1 • GField.glue t.haarBonds v (f.rest φ) := by
    have h := a.glue_smul_rest_act (w u) (v, φ)
    rwa [show (fun X ↦ a.act X (w u) (φ X)) = φ from funext fun X ↦ a.act_of_eq_one X (w u)
      (fun x hx ↦ hone x (siteNbhd_mono (Label.unionSites_subset_Z_of_mem_largeComponents X.2)
        le_rfl hx)) (φ X)] at h
  have hwt : f.totalWeight φ (GField.glue t.haarBonds (t.label.latticeGauge (w u).1 • v)
      (f.rest φ)) = f.totalWeight φ (GField.glue t.haarBonds v (f.rest φ)) := by
    rw [hgl]
    exact a.totalWeight_smul_of_eq_one hone φ _
  rw [GField.gauge_eq_smul, ← e, ← hgl, fibreReducedIntegrand_glue, fibreReducedIntegrand_glue, hwt]
  rcases eq_or_ne (f.totalWeight φ (GField.glue t.haarBonds v (f.rest φ))) 0 with h0 | h0
  · rw [h0, zero_smul, zero_smul]
  rw [← a.fieldAct_fibrePoint_of_eq_one hone, h' h0]

/-! ### The property along the run -/

/-- **The gauge invariance of a term which the run keeps** (Core, `lem:step-term`, "The identity of
the step"; [WL] `prop:step-identity`), for an action of the group of the label on the fields of the
term and a further factor `W` of the integrand.  The Core proves the invariance for two families of
transformations only, the lifts `ũ` of a step and the groups `𝒢_j` of the stages
(`lem:stage-invariance`); the group `𝒢(ℓ)` of the label, which contains them, is not in the Core
(`Core/LabelGaugeGroup.lean`).  One action serves for both integrands, and the
order of the quantifiers is that of `GaugeAction.IsAEInvariant`: for each transformation `w` the
integrand agrees with its transform off a null set, which may depend on `w`. -/
structure IsRunInvariant {t : CoreTerm C G n} {f : t.ComponentForm} (a : f.GaugeAction)
    (W : t.Field → ℂ) : Prop where
  /-- The state transforms with the fields. -/
  stateCovariant : a.StateCovariant
  /-- The integrand is invariant: for each transformation, at almost every field. -/
  integrand : a.IsAEInvariant t.integrand
  /-- The integrand times the factor `W` is invariant: for each transformation, at almost every
  field. -/
  integrand_mul : a.IsAEInvariant fun x ↦ t.integrand x * W x

/-- A further factor of the integrand which is invariant at almost every field keeps the
property. -/
theorem IsRunInvariant.mulIntegrand {t : CoreTerm C G n} {f : t.ComponentForm}
    {a : f.GaugeAction} {W : t.Field → ℂ} (h : a.IsRunInvariant W)
    {F : t.Field → ℂ} (hF : Measurable F) (hFa : a.IsAEInvariant F) :
    (a.mulIntegrand F hF).IsRunInvariant W where
  stateCovariant := h.stateCovariant.mulIntegrand hF
  integrand := h.integrand.mulIntegrand hF hFa
  integrand_mul w := by
    filter_upwards [h.integrand_mul.comp₂ hFa (· * ·) w] with x hx
    change t.integrand _ * F _ * W _ = t.integrand x * F x * W x
    rw [mul_right_comm, mul_right_comm (t.integrand x)]
    exact hx

end DensityTerm.ComponentForm.GaugeAction

namespace Density

open DensityTerm.ComponentForm

/-- The term of `ϱ₀` has no outer variables. -/
theorem outerVariables_initialTerm (g₀ : ℝ) (x) :
    (initialTerm (C := C) (G := G) g₀).outerVariables x = 0 := by
  rw [CoreTerm.outerVariables_eq_latticeForm]
  funext j
  rcases le_or_gt j C.k with hj | hj
  · funext μ y
    exact Scales.latticeForm_apply hj _ μ y
  · exact Scales.latticeForm_of_lt hj _

/-- **The term of `ϱ₀` is invariant** under every action (Core, the proof of `thm:inductive`, the
order `0`), with a gauge-invariant function `W` of `V₀`. -/
theorem isRunInvariant_initialTerm {g₀ : ℝ}
    {f : (initialTerm (C := C) (G := G) g₀).ComponentForm} (a : f.GaugeAction)
    {W : GField G (C.cellNum 0) → ℂ}
    (hW : ∀ (u : GaugeTransform G.carrier (C.cellNum 0)) V, W (u • V) = W V) :
    a.IsRunInvariant fun x ↦ W ((initialTerm (C := C) (G := G) g₀).toBlock x) where
  stateCovariant := stateCovariant_initialTerm a
  integrand := (isInvariant_initialTerm a).isAEInvariant
  integrand_mul := (isInvariant_initialTerm a).isAEInvariant.comp₂
    (a.isInvariant_comp_toBlock hW).isAEInvariant (· * ·)

end Density

end WilsonLoop

end CoreLean
