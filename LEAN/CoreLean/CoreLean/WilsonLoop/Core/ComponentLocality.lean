module

public import CoreLean.WilsonLoop.Core.CarriedFactor
public import CoreLean.WilsonLoop.Core.OuterVariables
public import CoreLean.WilsonLoop.Core.StepTermComponentForm
/-!
# The state of a term is local component by component

The measure of a term of a density of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:density`(iv)) is the product of the Haar measure of `V_n` on the Haar distributed bonds and of
measures `τ_X` on the fields of the components `X` of `Z_n`.
`DensityTerm.ComponentForm.StateLocal` says that the state of the term reads, off the Haar block,
the fields of the components jointly.  The operation `𝐑` needs more, since it integrates over the
fields of some of the components: at a bond which meets the component `X` the data and the outer
variables read the fields of `X` only (`DensityTerm.ComponentForm.ComponentLocal`).  The Core takes
this tacitly: the factors of a component are "functions of the fields of the component" (the remark
after `def:preparatory-tests`), and the new data of the operation are "the old ones" off `𝒵` (the
text after `lem:r-integrals`), whatever the fields integrated over are.

## Main definitions

* `DensityTerm.ComponentForm.AgreeAt`: two fields of a term have the same fields of the components
  which a bond meets.
* `DensityTerm.ComponentForm.ComponentLocal`: the data on the layers below `n` and the outer
  variables at a bond read the fields of the components which the bond meets only.
* `Density.initialForm`, `Density.stepOptComponentForm`: the component forms of the term of `ϱ₀` and
  of a term of `F T ϱ`.

## Main statements

* `Density.componentLocal_initialTerm`: the term of `ϱ₀` is so.
* `DensityTerm.ComponentForm.ComponentLocal.mulIntegrand`,
  `CoreTerm.componentLocal_stepTermComponentForm`, `Density.componentLocal_stepComponentForm`: a
  factor of the integrand and a step keep the property.
* `Density.stateLocal_stepOptComponentForm`, `Density.componentLocal_stepOptComponentForm`: the
  forms of the terms of `F T ϱ` are local on the fibres and component by component.

## Implementation notes

* **The bonds.**  The datum of the layer `j < n` is asked to be local at the bonds of `T^{(j)}` with
  no end in `Ω_{j+1}`, the bonds of the layer `j` among them.  On the others the label does not read
  it, and the state of a term has arbitrary values there.  Such a bond meets exactly one component,
  since `Z_n` contains the complement of `Ω_{j+1}`.  The outer variables are asked to be local at
  every bond: so at one which meets no component they do not depend on the field of the term.  This
  holds for the present terms, whose steps write no outer variable.  Once a step writes `A'_n` into
  the entry `n + 1` of the fluctuation fields, the bonds on which `A'_n` lives have to meet a
  component of the new label, for which `Ω_{n+1} \ Λ_{n+1} ⊂ Z_{n+1}` is needed.
* **The layer `n`** is the block field (`StateLocal.data_self`, `HasAveragedData.data_self`), which
  on the bonds of a component reads its fields only
  (`ComponentForm.toBlock_eq_of_mem_componentBonds`) and is Haar distributed on the others.
* **The pending variables** have no component in the present types (`CoreTerm.Pending` is one type
  for the whole term), so nothing is said on them.

## References

* Core, `def:density`(iv), `lem:step-term`, `def:step-operation`, `def:preparatory-tests` and the
  remark after it, `lem:r-integrals` and the text after it.
-/

@[expose] public section

open Finset MeasureTheory

open scoped NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] {n : ℕ}

namespace DensityTerm.ComponentForm

/-! ### The predicate -/

/-- **Two fields of a term have the same fields of the components which a bond `b` of `T^{(j)}`
meets** (Core, `def:density`(iv), whose measure has one factor `τ_X` on the fields of each
component `X`). -/
def AgreeAt {t : DensityTerm C G n} (f : t.ComponentForm) (x y : t.Field) {j : ℕ} (hj : j ≤ C.k)
    (b : Fin 4 × Site (C.cellNum j)) : Prop :=
  ∀ X : t.label.largeComponents, b ∈ C.bondsMeeting j hj ((C.pi n t.label.ord_le).unionSites X) →
    (f.split x).2 X = (f.split y).2 X

namespace AgreeAt

variable {t : DensityTerm C G n} {f : t.ComponentForm} {x y z : t.Field} {j : ℕ} {hj : j ≤ C.k}
  {b : Fin 4 × Site (C.cellNum j)}

/-- A field agrees with itself. -/
protected theorem refl (x : t.Field) : f.AgreeAt x x hj b :=
  fun _ _ ↦ rfl

/-- The agreement at a bond is symmetric. -/
protected theorem symm (h : f.AgreeAt x y hj b) : f.AgreeAt y x hj b :=
  fun X hX ↦ (h X hX).symm

/-- The agreement at a bond is transitive. -/
protected theorem trans (h : f.AgreeAt x y hj b) (h' : f.AgreeAt y z hj b) : f.AgreeAt x z hj b :=
  fun X hX ↦ (h X hX).trans (h' X hX)

end AgreeAt

variable {t : CoreTerm C G n} (f : t.ComponentForm)

/-- **The state of a term is local component by component** (Core, `def:density`(iv), the remark
after `def:preparatory-tests`): at two fields of the term with the same fields of the components
which a bond `b` of `T^{(j)}` meets,

* the data of the layer `j < n` agree at `b`, if `b` has no end in `Ω_{j+1}`
  (`Label.termDataBonds`);
* the outer variables `A'_j` agree at `b`.

It is **an assumption** on the terms of a density, as `StateLocal` is, which the Core takes tacitly.
It holds for the term of `ϱ₀` (`Density.componentLocal_initialTerm`); a step keeps it
(`Density.componentLocal_stepComponentForm`), and so does the term of `𝐑` with the first class
integrated out (`ROperationData.componentLocal_rCoreForm`, `Core/RIntegratedHistory.lean`).

Along the run of a history it is a theorem about the component forms which the run carries
(`ParameterConstants.TubeSetting.componentLocal_historyForm`, `Proof/HistoryDensity.lean`). -/
structure ComponentLocal : Prop where
  /-- The datum of the layer `j < n` at a bond off `Ω_{j+1}` reads the fields of the component which
  the bond meets only. -/
  data_eq : ∀ x y j (hj : j < n) (b : Fin 4 × Site (C.cellNum j)),
    (⟨j, b⟩ : C.toScales.Bond) ∈ t.label.termDataBonds →
      f.AgreeAt x y (hj.le.trans t.label.ord_le) b → t.data x j b.1 b.2 = t.data y j b.1 b.2
  /-- The outer variables at a bond read the fields of the components which the bond meets only. -/
  outerVariables_eq : ∀ x y j (hj : j ≤ C.k) (b : Fin 4 × Site (C.cellNum j)), f.AgreeAt x y hj b →
    t.outerVariables x j b.1 b.2 = t.outerVariables y j b.1 b.2

variable {f}

/-- **A factor of the integrand keeps the locality of the state component by component.** -/
theorem ComponentLocal.mulIntegrand (hf : f.ComponentLocal) (F : t.Field → ℂ) (hF : Measurable F) :
    (f.mulIntegrand F hF).ComponentLocal :=
  ⟨hf.data_eq, hf.outerVariables_eq⟩

end DensityTerm.ComponentForm

/-! ### The term of `ϱ₀` -/

namespace Density

/-- **The state of the term of `ϱ₀` is local component by component**: there are no layers below
`0`, and the outer variables are `0`. -/
theorem componentLocal_initialTerm (g₀ : ℝ) :
    (DensityTerm.ComponentForm.ofOrdZero (initialTerm (C := C) (G := G) g₀).toDensityTerm
      (MeasurableEquiv.refl _) (MeasurePreserving.id _) fun _ ↦ rfl).ComponentLocal where
  data_eq _ _ _ hj := absurd hj (Nat.not_lt_zero _)
  outerVariables_eq _ _ _ _ _ _ := rfl

/-- **The component form of the term of `ϱ₀`** (Core, `def:density`(iv) at the order `0`): there are
no components, and every bond is Haar distributed. -/
def initialForm (g : ℕ → ℝ) (i : (initial (C := C) (G := G) g).Index) :
    ((initial (C := C) (G := G) g).term i).ComponentForm :=
  DensityTerm.ComponentForm.ofOrdZero (initialTerm (g 0)).toDensityTerm
    (MeasurableEquiv.refl _) (MeasurePreserving.id _) fun _ ↦ rfl

/-- **The states of the terms of `ϱ₀` are local** (Core, `def:density`(iv)) for the component forms
`initialForm` (`stateLocal_initialTerm`). -/
theorem stateLocal_initialForm (g : ℕ → ℝ) (i : (initial (C := C) (G := G) g).Index) :
    (initialForm g i).StateLocal :=
  stateLocal_initialTerm (g 0)

/-- **The densities of the components of the terms of `ϱ₀` are bounded**: there are no
components, and the densities of `ofOrdZero` are `1`. -/
theorem hasBoundedWeight_initialForm (g : ℕ → ℝ) (i : (initial (C := C) (G := G) g).Index) :
    (initialForm g i).HasBoundedWeight :=
  DensityTerm.ComponentForm.hasBoundedWeight_of_weight_le_one _ fun _ _ _ ↦ le_rfl

/-- **The states of the terms of `ϱ₀` are local component by component** for the component forms
`initialForm` (`componentLocal_initialTerm`). -/
theorem componentLocal_initialForm (g : ℕ → ℝ) (i : (initial (C := C) (G := G) g).Index) :
    (initialForm g i).ComponentLocal :=
  componentLocal_initialTerm (g 0)

end Density

/-! ### The new terms of a step -/

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests

variable [NeZero N] (t : CoreTerm C G n) (c : DensityConstants C G) (f : t.ComponentForm) {r : ℝ}
  {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
  (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  {Ω : t.label.newRegions hk} {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}
  (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ)
  (hT : T.HasReferenceFamilies) (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F)
  (w : t.stepTermField c f T Ω R Λ → ℝ≥0) (hw : Measurable w)

variable {t c f T hΛ hT F hF w hw} in
/-- **Two fields of the new term of a step which agree at a bond lie over fields of the old term
which agree there**: a component of `Z_n` which the bond meets lies in a component of `Z_{n+1}`. -/
theorem agreeAt_stepTermBase {x y : t.stepTermField c f T Ω R Λ} {j : ℕ} {hj : j ≤ C.k}
    {b : Fin 4 × Site (C.cellNum j)}
    (h : (t.stepTermComponentForm c f T hΛ hT F hF w hw).AgreeAt x y hj b) :
    f.AgreeAt (t.stepTermBase c f T Ω R Λ x) (t.stepTermBase c f T Ω R Λ y) hj b := by
  intro Y hbY
  have hX := t.stepVarComponent_inl_mem_largeComponents c T Ω R Λ Y
  have h' := ((stepTermSplit_snd_apply_eq_iff hΛ (X := ⟨_, hX⟩)).1 (h ⟨_, hX⟩
    (Scales.bondsMeeting_mono ((t.stepVarComponent_inl_eq_iff c T Ω R Λ hX).1 rfl) hbY))).1 Y rfl
  simpa only [stepTermBase, split_fibrePoint] using h'

/-- **The state of the new term of a step is local component by component** (Core,
`def:density`(iv), `lem:step-term`) if that of the old term is.  On the layers below `n` the data
are the old ones, and so are the outer variables; on the layer `n` the datum is the field
`V^{out}_n ∪ rest φ`, whose value at a bond with no end in `Ω_{n+1}` is a variable of the component
which the bond meets, or is read by the old form from the fields of a component of `Z_n`. -/
theorem componentLocal_stepTermComponentForm (hf : f.ComponentLocal) :
    (t.stepTermComponentForm c f T hΛ hT F hF w hw).ComponentLocal := by
  refine ⟨fun x y j hj b hb h ↦ ?_, fun x y j hj b h ↦ ?_⟩
  · change t.stepTermData c f T Ω R Λ x j b.1 b.2 = t.stepTermData c f T Ω R Λ y j b.1 b.2
    replace hb : b ∉ C.bondsMeeting j _ ((t.label.step (.ofCascade Ω R Λ) T.hLR).Ω (j + 1)) :=
      (Label.mk_mem_termDataBonds_iff hj.le).1 hb
    rcases (Nat.lt_succ_iff.1 hj).eq_or_lt with rfl | hj'
    · rw [Label.step_Ω_succ] at hb
      simp only [stepTermData, stepNewData, Data.withStep_self]
      by_cases hbo : b ∈ t.label.stepOutBonds Ω
      · obtain ⟨X, hX, hbX⟩ : ∃ X ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents,
            t.stepVarComponent c T Ω R Λ (.inr (.inl ⟨b, hbo⟩)) = X :=
          ⟨_, t.stepVarComponent_mem_largeComponents c T hΛ _, rfl⟩
        have h' := ((stepTermSplit_snd_apply_eq_iff hΛ (X := ⟨X, hX⟩)).1 (h ⟨X, hX⟩
          ((t.stepVarComponent_inr_inl_eq_iff c T Ω R Λ hX).1 hbX))).2.1 _ hbX
        exact (GField.glue_of_mem hbo).trans (h'.trans (GField.glue_of_mem hbo).symm)
      · have hbh : b ∉ t.label.haarBonds := fun hbh ↦ hbo ((Label.mem_stepOutBonds _).2 ⟨hbh, hb⟩)
        obtain ⟨Y, hY, hbY⟩ := Label.exists_mem_largeComponents_of_notMem_haarBonds hbh
        have h' := agreeAt_stepTermBase h ⟨Y, hY⟩ hbY
        simp only [stepTermBase, split_fibrePoint] at h'
        exact (GField.glue_of_notMem hbo).trans ((f.rest_congr ⟨Y, hY⟩ _ _ h' b
          (mem_sdiff.2 ⟨hbY, hbh⟩)).trans (GField.glue_of_notMem hbo).symm)
    · rw [Label.step_Ω_of_ne _ _ (by omega)] at hb
      simp only [stepTermData, stepNewData, Data.withStep_of_lt hj']
      exact hf.data_eq _ _ j hj' b ((Label.mk_mem_termDataBonds_iff hj'.le).2 hb)
        (agreeAt_stepTermBase h)
  · exact hf.outerVariables_eq _ _ j hj b (agreeAt_stepTermBase h)

end CoreTerm

namespace Density

variable [NeZero N] {ϱ : Density C G n} {c : DensityConstants C G} {hk : n < C.k}

/-- **The state of a term of `T ϱ_n` is local component by component** (Core, `def:density`(iv),
`thm:step-density`) if that of the term of `ϱ_n` is, in the form of the step data. -/
theorem componentLocal_stepComponentForm (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index)
    (h : (σ.componentForm p.1).ComponentLocal) : (stepComponentForm σ p).ComponentLocal :=
  CoreTerm.componentLocal_stepTermComponentForm _ _ _ _ _ _ _ _ _ _ h

/-- **The component form of a term of `F T ϱ`** (Core, `def:density`(iv), `thm:step-density`,
`eq:history-factor`), for optional step data: that of the term of `T ϱ` (`stepComponentForm`) with
the factor `F` in the integrand; without step data there are no terms. -/
def stepOptComponentForm (a : ℝ) : ∀ (σ : Option (ϱ.StepData c hk))
    (i : ((ϱ.stepOpt σ).mulFactor a).Index), (((ϱ.stepOpt σ).mulFactor a).term i).ComponentForm
  | none, i => i.elim
  | some σ, i => (stepComponentForm σ i).mulIntegrand _ (CoreTerm.measurable_historyFactor _ a)

/-- **The state of a term of `F T ϱ` is local on the fibres** (Core, `def:density`(iv),
`lem:step-term`), for optional step data whose forms of the terms of `ϱ` are so. -/
theorem stateLocal_stepOptComponentForm (a : ℝ) (σ : Option (ϱ.StepData c hk))
    (h : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).StateLocal)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index) : (stepOptComponentForm a σ i).StateLocal :=
  forall_stepOpt (p := fun σ i ↦ (stepOptComponentForm a σ i).StateLocal)
    (fun τ hτ i ↦ (stateLocal_stepComponentForm τ i (h τ hτ)).mulIntegrand _
      (CoreTerm.measurable_historyFactor _ a)) i

/-- **The state of a term of `F T ϱ` is local component by component** (Core, `def:density`(iv),
`lem:step-term`), for optional step data whose forms of the terms of `ϱ` are so. -/
theorem componentLocal_stepOptComponentForm (a : ℝ) (σ : Option (ϱ.StepData c hk))
    (h : ∀ τ ∈ σ, ∀ i, (τ.componentForm i).ComponentLocal)
    (i : ((ϱ.stepOpt σ).mulFactor a).Index) : (stepOptComponentForm a σ i).ComponentLocal :=
  forall_stepOpt (p := fun σ i ↦ (stepOptComponentForm a σ i).ComponentLocal)
    (fun τ hτ i ↦ (componentLocal_stepComponentForm τ i (h τ hτ i.1)).mulIntegrand _
      (CoreTerm.measurable_historyFactor _ a)) i

/-- **The densities of the components of a term of `F T ϱ` are bounded**: they are all `1`
(`CoreTerm.stepTermComponentForm`). -/
theorem hasBoundedWeight_stepOptComponentForm (a : ℝ) (σ : Option (ϱ.StepData c hk))
    (i : ((ϱ.stepOpt σ).mulFactor a).Index) : (stepOptComponentForm a σ i).HasBoundedWeight :=
  forall_stepOpt (p := fun σ i ↦ (stepOptComponentForm a σ i).HasBoundedWeight)
    (fun _ _ _ ↦ DensityTerm.ComponentForm.hasBoundedWeight_of_weight_le_one _
      fun _ _ _ ↦ le_rfl) i

end Density

end WilsonLoop

end CoreLean
