module

public import CoreLean.WilsonLoop.Core.DensityStep
public import CoreLean.WilsonLoop.Core.StepComponents
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.ProdLeftComm
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.PiRegroup

/-!
# The component form of the new terms of a step — `def:density`(iv), `lem:step-term`

Core `def:density`(iv) (`Continuum Limit Drafts/BALABAN_CORE.tex`) asks that the measure of a term
of the order `n` be the product of the Haar measure on the Haar distributed bonds and of measures
`τ_X` on fields attached to the components `X` of the region `Z_n` of large fields, and that `V_n`
at the bonds of `X` be a function of the fields of `X` alone (`DensityTerm.ComponentForm`).  This
file gives the form of a new term of a step (`lem:step-term`) made from a form of the old term.

The fields of the new term are the fields `φ_Y` of the components `Y` of `Z_n`, the field
`V^{out}_n` on the Haar distributed bonds with no end in `Ω_{n+1}`, the field `W` on `𝖼(Ω_{n+1})`
and the outer variable `A'^{out}` on `𝖡^out`.  The bonds of `W` are the Haar distributed bonds of
the new label (`Label.haarBonds_step`).  Each of the other variables belongs to one component of
`Z_{n+1}`: `φ_Y` to the one which contains `Y`, and the variable of a bond to the one which the bond
meets.  The fields of a component `X` are the variables which belong to it, `τ_X` is the product of
their measures, and off the Haar distributed bonds the block field is the average `M(V_n)`, which at
the bonds of `X` reads `V_n` in `X` only (`lem:average`(ii)).

## Main definitions

* `CoreTerm.StepVarIndex`, `CoreTerm.StepVar`, `CoreTerm.stepVarMeasure`: the variables of the new
  term other than `W`, one for each component of `Z_n`, bond of `V^{out}_n` and bond of `𝖡^out`.
* `CoreTerm.stepVarComponent`: the component of `Z_{n+1}` to which a variable belongs.
* `CoreTerm.stepTermComponentForm`: **the component form of the new term** with any integrand
  (`CoreTerm.stepTermOfIntegrand`), for `Λ_{n+1} ⊆ Λ`; `CoreTerm.newStepTermComponentForm`: that of
  `CoreTerm.newStepTerm`.
* `Density.stepComponentForm σ p`: the form of the term `p` of `T ϱ_n`, for step data `σ`.

## Main statements

* `CoreTerm.measurePreserving_stepTermSplit`: the splitting of the fields of the new term preserves
  the measures.
* `CoreTerm.stepVarComponent_inl_eq_iff`, `CoreTerm.stepVarComponent_inr_inl_eq_iff`,
  `CoreTerm.stepVarComponent_inr_inr_eq_iff`: which variables belong to a component of `Z_{n+1}`.
* `CoreTerm.stepTermSplit_snd_eq_iff`: two fields of the new term have the same fields of the
  components iff they have the same `φ`, `V^{out}_n` and `A'^{out}`;
  `CoreTerm.stepTermSplit_snd_apply_eq_iff`: the same for the fields of one component.
* `CoreTerm.stateLocal_stepTermComponentForm`, `Density.stateLocal_stepComponentForm`: the state of
  the new term off the Haar block reads the fields of the components only
  (`DensityTerm.ComponentForm.StateLocal`).

## Implementation notes

* **No choice is made.**  The component of a variable is `Label.touchingPart` of the sites of
  `Y`, or `Label.bondComponent` of the bond, and the form is a function of that of the old term.
* **The hypothesis `Λ_{n+1} ⊆ Λ`**, for the region `Λ_{n+1}` of the label of the new term, is what
  places the bonds of `A'^{out}` in `Z_{n+1}` (`Label.mem_bondsMeeting_Z_step_of_mem_outerBonds`).
  It holds at every index of the terms of `T ϱ_n` (`Label.StepTermIndex.newΛ_choice`), so
  `Density.stepComponentForm` has no hypothesis.
* **The state of the old term need not be local**: the new term reads the old one at the point
  `fibrePoint φ 1` of the fibre (`CoreTerm.stepTermBase`), a function of `φ`.  So
  `Density.stateLocal_stepComponentForm` holds for every step data, whether or not the forms of
  `σ` satisfy `StateLocal`.

* **The projections of the forms are not `simp` lemmas** (`CoreTerm.split_stepTermComponentForm` and
  the like): the types of the two sides, the fields `Φ X` of the form and the families of variables,
  are equal by unfolding only, so that after such a rewriting `simp` does not match the lemmas on
  `CoreTerm.stepTermSplit`.  These apply to a form by `exact`.
* `GField.glue_piCongrLeft_equivOfEq` belongs next to `GField.glue_glue` in `Lattice/Glue.lean`; it
  is kept here because of the downstream count of that file.

## References

* Core, `def:density`(iv), `lem:step-term`, `def:step-operation`, `lem:average`(ii).
-/

@[expose] public section

open Finset MeasureTheory

open scoped NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup HistoryTests

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N}

/-- Gluing along `B'` the values on `B = B'` is gluing along `B`. -/
theorem GField.glue_piCongrLeft_equivOfEq {m : ℕ} {B B' : Finset (Fin 4 × Site m)} (h : B = B')
    (v : B → G.carrier) (V : GField G m) :
    glue B' (MeasurableEquiv.piCongrLeft (fun _ ↦ G.carrier) (Finset.equivOfEq h) v) V =
      glue B v V := by
  subst h
  rfl

namespace CoreTerm

open DensityTerm.ComponentForm

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} (t : CoreTerm C G n) (c : DensityConstants C G)
  (f : t.ComponentForm) {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (Λ : Finset (C.r (n + 1) hk).Idx)

/-! ### The variables of the new term -/

/-- **The indices of the variables of the new term other than `W`** (Core, `def:step-operation`):
the components of `Z_n`, the bonds of `V^{out}_n` and the bonds of `𝖡^out`. -/
abbrev StepVarIndex : Type :=
  t.label.largeComponents ⊕ (t.label.stepOutBonds Ω ⊕
    (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ)

/-- **The variables of the new term other than `W`** (Core, `def:step-operation`): the fields `φ_Y`
of a component `Y` of `Z_n`, and the values of `V^{out}_n` and of `A'^{out}` at a bond. -/
abbrev StepVar : t.StepVarIndex Ω R Λ → Type :=
  Sum.elim (fun Y ↦ f.Φ Y)
    (Sum.elim (fun _ ↦ G.carrier) fun _ ↦ LieSpace c.historyTests.cubeTest.hG)

instance : ∀ i, MeasurableSpace (t.StepVar c f Ω R Λ i)
  | .inl _ => inferInstanceAs (MeasurableSpace (f.Φ _))
  | .inr (.inl _) => inferInstanceAs (MeasurableSpace G.carrier)
  | .inr (.inr _) => inferInstanceAs (MeasurableSpace (LieSpace _))

/-- **The measures of the variables of the new term other than `W`**: `τ_Y`, the Haar measure and
the Lebesgue measure. -/
def stepVarMeasure : ∀ i, Measure (t.StepVar c f Ω R Λ i)
  | .inl _ => f.τ _
  | .inr (.inl _) => haar G
  | .inr (.inr _) => (volume : Measure (LieSpace _))

instance : ∀ i, SigmaFinite (t.stepVarMeasure c f Ω R Λ i)
  | .inl _ => inferInstanceAs (SigmaFinite (f.τ _))
  | .inr (.inl _) => inferInstanceAs (SigmaFinite (haar G))
  | .inr (.inr _) => inferInstanceAs (SigmaFinite (volume : Measure (LieSpace _)))

/-- **The fields of the new term are the field `W` and the family of the other variables.** -/
def stepVarEquiv : t.stepTermField c f T Ω R Λ ≃ᵐ
    ((t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier) × ∀ i, t.StepVar c f Ω R Λ i :=
  (((MeasurableEquiv.refl _).prodCongr .prodLeftComm).trans .prodLeftComm).trans
    ((MeasurableEquiv.refl _).prodCongr (((MeasurableEquiv.refl _).prodCongr
      (MeasurableEquiv.sumPiEquivProdPi fun i ↦ t.StepVar c f Ω R Λ (.inr i)).symm).trans
        (MeasurableEquiv.sumPiEquivProdPi (t.StepVar c f Ω R Λ)).symm))

/-- The measure of the new term is the product of the Haar measure of `W` and of the measures of
the other variables. -/
theorem measurePreserving_stepVarEquiv :
    MeasurePreserving (t.stepVarEquiv c f T Ω R Λ) (t.stepTermMeasure c f T Ω R Λ)
      ((Measure.pi fun _ ↦ haar G).prod (Measure.pi (t.stepVarMeasure c f Ω R Λ))) := by
  let W : Measure ((t.label.stepCoordinateSets T.hLR Ω).coarse → G.carrier) :=
    Measure.pi fun _ ↦ haar G
  let V : Measure (t.label.stepOutBonds Ω → G.carrier) := Measure.pi fun _ ↦ haar G
  let A : Measure ((Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ →
    LieSpace c.historyTests.cubeTest.hG) := volume
  exact ((MeasurePreserving.id W).prod ((measurePreserving_sumPiEquivProdPi_symm
    (t.stepVarMeasure c f Ω R Λ)).comp ((MeasurePreserving.id f.componentMeasure).prod
      (measurePreserving_sumPiEquivProdPi_symm fun i ↦ t.stepVarMeasure c f Ω R Λ (.inr i))))).comp
    ((measurePreserving_prodLeftComm f.componentMeasure W (V.prod A)).comp
      ((MeasurePreserving.id _).prod (measurePreserving_prodLeftComm V W A)))

/-! ### The component of a variable -/

/-- **The component of `Z_{n+1}` to which a variable of the new term belongs** (Core,
`def:density`(iv)): for the fields of a component `Y` of `Z_n` the one which contains `Y`, and for
the value of `V^{out}_n` or of `A'^{out}` at a bond the one which the bond meets. -/
def stepVarComponent : t.StepVarIndex Ω R Λ → Finset (C.pi (n + 1) hk).Idx
  | .inl Y => (t.label.step (.ofCascade Ω R Λ) T.hLR).touchingPart
      ((C.pi n t.label.ord_le).unionSites Y)
  | .inr (.inl b) => (t.label.step (.ofCascade Ω R Λ) T.hLR).bondComponent hk.le b.1
  | .inr (.inr b) => (t.label.step (.ofCascade Ω R Λ) T.hLR).bondComponent hk.le
      ((C.unitBond n hk).symm b)

/-- **The fields of a component `Y` of `Z_n` belong to the component of `Z_{n+1}` which contains
`Y`.** -/
theorem stepVarComponent_inl_eq_iff {Y : t.label.largeComponents}
    {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    t.stepVarComponent c T Ω R Λ (.inl Y) = X ↔
      (C.pi n t.label.ord_le).unionSites Y ⊆ (C.pi (n + 1) hk).unionSites X := by
  obtain ⟨x, hx⟩ := unionSites_nonempty.2 (Label.nonempty_of_mem_largeComponents Y.2)
  have key {X' : Finset (C.pi (n + 1) hk).Idx}
      (hX' : X' ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents)
      (h : (C.pi n t.label.ord_le).unionSites Y ⊆ (C.pi (n + 1) hk).unionSites X') :
      t.stepVarComponent c T Ω R Λ (.inl Y) = X' :=
    (Label.touchingPart_eq_iff hX').2 ⟨⟨x, hx, h hx⟩, fun _ hy _ ↦ h hy⟩
  refine ⟨?_, key hX⟩
  rintro rfl
  obtain ⟨X', ⟨hX', h⟩, -⟩ :=
    Label.existsUnique_mem_largeComponents_step (.ofCascade Ω R Λ) T.hLR Y.2
  rwa [key hX' h]

/-- **The value of `V^{out}_n` at a bond belongs to the component of `Z_{n+1}` which the bond
meets.** -/
theorem stepVarComponent_inr_inl_eq_iff {b : t.label.stepOutBonds Ω}
    {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    t.stepVarComponent c T Ω R Λ (.inr (.inl b)) = X ↔
      b.1 ∈ C.bondsMeeting n hk.le ((C.pi (n + 1) hk).unionSites X) :=
  Label.bondComponent_eq_iff n.le_succ hX

/-- **The value of `A'^{out}` at a bond belongs to the component of `Z_{n+1}` which the bond
meets.** -/
theorem stepVarComponent_inr_inr_eq_iff
    {b : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ} {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    t.stepVarComponent c T Ω R Λ (.inr (.inr b)) = X ↔
      (C.unitBond n hk).symm b ∈ C.bondsMeeting n hk.le ((C.pi (n + 1) hk).unionSites X) :=
  Label.bondComponent_eq_iff n.le_succ hX

/-- The component of `Z_{n+1}` of the fields of a component of `Z_n` is a component of `Z_{n+1}`
(`Label.existsUnique_mem_largeComponents_step`). -/
theorem stepVarComponent_inl_mem_largeComponents (Y : t.label.largeComponents) :
    t.stepVarComponent c T Ω R Λ (.inl Y) ∈
      (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents := by
  obtain ⟨X, ⟨hX, hYX⟩, -⟩ :=
    Label.existsUnique_mem_largeComponents_step (.ofCascade Ω R Λ) T.hLR Y.2
  rwa [(t.stepVarComponent_inl_eq_iff c T Ω R Λ hX).2 hYX]

variable {Ω R Λ}

/-- **Every variable of the new term other than `W` belongs to a component of `Z_{n+1}`**, for
`Λ_{n+1} ⊆ Λ`. -/
theorem stepVarComponent_mem_largeComponents (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ) :
    ∀ i, t.stepVarComponent c T Ω R Λ i ∈
      (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents
  | .inl Y => t.stepVarComponent_inl_mem_largeComponents c T Ω R Λ Y
  | .inr (.inl b) => Label.bondComponent_mem_largeComponents n.le_succ
      (Scales.bondsWithin_subset_bondsMeeting _ (Label.mem_bondsWithin_Z_step_of_notMem_stepBonds _
        T.hLR ((Label.mem_stepOutBonds _).1 b.2).2))
  | .inr (.inr b) => Label.bondComponent_mem_largeComponents n.le_succ
      (Label.mem_bondsMeeting_Z_step_of_mem_outerBonds _ T.hLR hΛ
        (by simpa only [Equiv.apply_symm_apply] using b.2))

/-! ### The splitting of the fields and the block field -/

variable (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ ⊆ Λ)

/-- **The variables of the new term other than `W`, grouped by the components of `Z_{n+1}`**
(`MeasurableEquiv.piFiber` along `stepVarComponent`). -/
abbrev stepVarSplit :=
  MeasurableEquiv.piFiber (t.StepVar c f Ω R Λ) (t.stepVarComponent c T Ω R Λ)
    (· ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents)
    (t.stepVarComponent_mem_largeComponents c T hΛ)

/-- **The splitting of the fields of the new term** (Core, `def:density`(iv)) into the field `W` on
the Haar distributed bonds `𝖼(Ω_{n+1})` of the new label (`Label.haarBonds_step`) and the family of
the fields of the components of `Z_{n+1}`. -/
def stepTermSplit : t.stepTermField c f T Ω R Λ ≃ᵐ
    ((t.label.step (.ofCascade Ω R Λ) T.hLR).haarBonds → G.carrier) ×
      ∀ X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents,
        ∀ i : {i // t.stepVarComponent c T Ω R Λ i = X}, t.StepVar c f Ω R Λ i :=
  (t.stepVarEquiv c f T Ω R Λ).trans
    ((MeasurableEquiv.piCongrLeft (fun _ ↦ G.carrier)
      (Finset.equivOfEq (Label.haarBonds_step (.ofCascade Ω R Λ) T.hLR).symm)).prodCongr
        (t.stepVarSplit c f T hΛ))

/-- **The splitting of the fields of the new term preserves the measures** (Core,
`def:density`(iv)). -/
theorem measurePreserving_stepTermSplit :
    MeasurePreserving (t.stepTermSplit c f T hΛ) (t.stepTermMeasure c f T Ω R Λ)
      ((Measure.pi fun _ ↦ haar G).prod
        (Measure.pi fun X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents ↦
          Measure.pi fun i : {i // t.stepVarComponent c T Ω R Λ i = X} ↦
            t.stepVarMeasure c f Ω R Λ i)) := by
  have h : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ ↦ G.carrier)
      (Finset.equivOfEq (Label.haarBonds_step (.ofCascade Ω R Λ) T.hLR).symm))
      (Measure.pi fun _ ↦ haar G) (Measure.pi fun _ ↦ haar G) :=
    measurePreserving_piCongrLeft (fun _ ↦ haar G) _
  exact (h.prod (measurePreserving_piFiber (t.stepVarMeasure c f Ω R Λ) _ _ _)).comp
    (t.measurePreserving_stepVarEquiv c f T Ω R Λ)

section Apply

variable {t c f T} (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents)
  (x y : t.stepTermField c f T Ω R Λ)

@[simp]
theorem stepTermSplit_snd_inl (Y : t.label.largeComponents)
    (h : t.stepVarComponent c T Ω R Λ (.inl Y) = X) :
    (t.stepTermSplit c f T hΛ y).2 X ⟨.inl Y, h⟩ = stepTermFibre y Y :=
  rfl

@[simp]
theorem stepTermSplit_snd_inr_inl (b : t.label.stepOutBonds Ω)
    (h : t.stepVarComponent c T Ω R Λ (.inr (.inl b)) = X) :
    (t.stepTermSplit c f T hΛ y).2 X ⟨.inr (.inl b), h⟩ = stepTermVout y b :=
  rfl

@[simp]
theorem stepTermSplit_snd_inr_inr (b : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ)
    (h : t.stepVarComponent c T Ω R Λ (.inr (.inr b)) = X) :
    (t.stepTermSplit c f T hΛ y).2 X ⟨.inr (.inr b), h⟩ = stepTermAout y b :=
  rfl

variable {X x y}

/-- **Two fields of the new term have the same fields of a component `X` of `Z_{n+1}` iff they have
the same variables which belong to `X`**: the fields of the components of `Z_n` in `X`
(`stepVarComponent_inl_eq_iff`) and the values of `V^{out}_n` and `A'^{out}` at the bonds which meet
`X` (`stepVarComponent_inr_inl_eq_iff`, `stepVarComponent_inr_inr_eq_iff`). -/
theorem stepTermSplit_snd_apply_eq_iff :
    (t.stepTermSplit c f T hΛ x).2 X = (t.stepTermSplit c f T hΛ y).2 X ↔
      (∀ Y, t.stepVarComponent c T Ω R Λ (.inl Y) = X → stepTermFibre x Y = stepTermFibre y Y) ∧
      (∀ b, t.stepVarComponent c T Ω R Λ (.inr (.inl b)) = X →
        stepTermVout x b = stepTermVout y b) ∧
      ∀ b, t.stepVarComponent c T Ω R Λ (.inr (.inr b)) = X →
        stepTermAout x b = stepTermAout y b := by
  refine ⟨fun h ↦ ⟨fun Y hY ↦ congrFun h ⟨.inl Y, hY⟩, fun b hb ↦ congrFun h ⟨.inr (.inl b), hb⟩,
    fun b hb ↦ congrFun h ⟨.inr (.inr b), hb⟩⟩, fun ⟨h₁, h₂, h₃⟩ ↦ funext ?_⟩
  rintro ⟨Y | b | b, hi⟩
  exacts [h₁ Y hi, h₂ b hi, h₃ b hi]

/-- **Two fields of the new term have the same fields of the components of `Z_{n+1}` iff they differ
in `W` only.** -/
theorem stepTermSplit_snd_eq_iff :
    (t.stepTermSplit c f T hΛ x).2 = (t.stepTermSplit c f T hΛ y).2 ↔
      stepTermFibre x = stepTermFibre y ∧ stepTermVout x = stepTermVout y ∧
        stepTermAout x = stepTermAout y := by
  refine (t.stepVarSplit c f T hΛ).injective.eq_iff.trans
    ⟨fun h ↦ ⟨funext fun Y ↦ congrFun h (.inl Y), funext fun b ↦ congrFun h (.inr (.inl b)),
      funext fun b ↦ congrFun h (.inr (.inr b))⟩, fun ⟨h₁, h₂, h₃⟩ ↦ funext ?_⟩
  rintro (Y | b | b)
  exacts [congrFun h₁ Y, congrFun h₂ b, congrFun h₃ b]

end Apply

/-- **The block field of the new term off the Haar distributed bonds** as a function of the fields
of the components of `Z_{n+1}`: the average `M(V^{out}_n ∪ rest φ)` at a field of the new term with
these fields of the components, for which `W` is taken to be `1`; the average does not read `W`
(`stepTermRest_stepTermSplit`). -/
def stepTermRest (φ : ∀ X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents,
    ∀ i : {i // t.stepVarComponent c T Ω R Λ i = X}, t.StepVar c f Ω R Λ i) :
    GField G (C.cellNum (n + 1)) :=
  stepAverage C.toScales c.historyTests.cubeTest.hr n hk
    (stepTermOutField ((t.stepTermSplit c f T hΛ).symm (1, φ)))

theorem measurable_stepTermRest : Measurable (t.stepTermRest c f T hΛ) :=
  (measurable_stepAverage _ _ _ _).comp (measurable_stepTermOutField.comp
    ((t.stepTermSplit c f T hΛ).symm.measurable.comp measurable_prodMk_left))

/-- The field `V^{out}_n ∪ rest φ` does not change with `W`. -/
theorem stepTermOutField_symm_stepTermSplit (y : t.stepTermField c f T Ω R Λ)
    (W : (t.label.step (.ofCascade Ω R Λ) T.hLR).haarBonds → G.carrier) :
    stepTermOutField ((t.stepTermSplit c f T hΛ).symm (W, (t.stepTermSplit c f T hΛ y).2)) =
      stepTermOutField y := by
  have h : (t.stepTermSplit c f T hΛ ((t.stepTermSplit c f T hΛ).symm
      (W, (t.stepTermSplit c f T hΛ y).2))).2 = (t.stepTermSplit c f T hΛ y).2 := by
    rw [MeasurableEquiv.apply_symm_apply]
  obtain ⟨h₁, h₂, -⟩ := (stepTermSplit_snd_eq_iff hΛ).1 h
  exact congrArg₂ (fun v φ ↦ GField.glue _ v (f.rest φ)) h₂ h₁

/-- **`stepTermRest` at the fields of the components of a field of the new term** is the average of
`V^{out}_n ∪ rest φ`. -/
@[simp]
theorem stepTermRest_stepTermSplit (y : t.stepTermField c f T Ω R Λ) :
    t.stepTermRest c f T hΛ (t.stepTermSplit c f T hΛ y).2 =
      stepAverage C.toScales c.historyTests.cubeTest.hr n hk (stepTermOutField y) := by
  rw [stepTermRest, stepTermOutField_symm_stepTermSplit]

/-- **The block field of the new term is `W` on the Haar distributed bonds and `stepTermRest` off
them.** -/
theorem stepTermToBlock_eq_glue (y : t.stepTermField c f T Ω R Λ) :
    t.stepTermToBlock c f T Ω R Λ y =
      GField.glue (t.label.step (.ofCascade Ω R Λ) T.hLR).haarBonds (t.stepTermSplit c f T hΛ y).1
        (t.stepTermRest c f T hΛ (t.stepTermSplit c f T hΛ y).2) := by
  rw [stepTermRest_stepTermSplit]
  exact (GField.glue_piCongrLeft_equivOfEq (Label.haarBonds_step (.ofCascade Ω R Λ) T.hLR).symm
    (stepTermW y) _).symm

/-- **On the bonds of a component `X` of `Z_{n+1}` the block field of the new term is a function of
the fields of `X` alone** (Core, `def:density`(iv)): the average reads the field of `T^{(n)}` on
bonds with both ends in `X` (`lem:average`(ii),
`HistoryTests.stepAverage_apply_congr_of_mem_largeComponents_step`), and the value there is a
variable `V^{out}_n` of `X`, or is read by `f.rest` from the fields of a component of `Z_n` in
`X`. -/
theorem stepTermRest_congr (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents)
    {φ φ' : ∀ X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents,
      ∀ i : {i // t.stepVarComponent c T Ω R Λ i = X}, t.StepVar c f Ω R Λ i} (hφ : φ X = φ' X)
    {b : Fin 4 × Site (C.cellNum (n + 1))}
    (hbX : b ∈ C.bondsMeeting (n + 1) hk ((C.pi (n + 1) hk).unionSites X.1))
    (hb : b ∉ (t.label.step (.ofCascade Ω R Λ) T.hLR).haarBonds) :
    t.stepTermRest c f T hΛ φ b.1 b.2 = t.stepTermRest c f T hΛ φ' b.1 b.2 := by
  have key (i : t.StepVarIndex Ω R Λ) (hi : t.stepVarComponent c T Ω R Λ i = X.1) :
      (t.stepVarSplit c f T hΛ).symm φ i = (t.stepVarSplit c f T hΛ).symm φ' i := by
    obtain ⟨X, hX⟩ := X
    subst hi
    rw [MeasurableEquiv.piFiber_symm_apply, MeasurableEquiv.piFiber_symm_apply]
    exact congrFun hφ ⟨i, rfl⟩
  refine c.historyTests.stepAverage_apply_congr_of_mem_largeComponents_step (.ofCascade Ω R Λ)
    T.hLR X.2 (fun d hd ↦ ?_) hbX hb
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hd
  have hdX : d ∈ C.bondsMeeting n hk.le ((C.pi (n + 1) hk).unionSites X.1) :=
    Scales.mem_bondsMeeting.2 (.inl (mem_sdiff.1 h₁).1)
  by_cases hdo : d ∈ t.label.stepOutBonds Ω
  · have e := key (.inr (.inl ⟨d, hdo⟩)) ((t.stepVarComponent_inr_inl_eq_iff c T Ω R Λ X.2).2 hdX)
    refine (GField.glue_of_mem hdo).trans (Eq.trans ?_ (GField.glue_of_mem hdo).symm)
    exact e
  · have hdh : d ∉ t.label.haarBonds := fun h ↦ hdo ((Label.mem_stepOutBonds _).2 ⟨h, fun h' ↦
      (Scales.mem_bondsMeeting.1 h').elim (mem_sdiff.1 h₁).2 (mem_sdiff.1 h₂).2⟩)
    obtain ⟨Y, hY, hdY⟩ := Label.exists_mem_largeComponents_of_notMem_haarBonds hdh
    have hX' := t.stepVarComponent_inl_mem_largeComponents c T Ω R Λ ⟨Y, hY⟩
    have e := Label.eq_of_mem_bondsMeeting_largeComponents n.le_succ hX' X.2
      (Scales.bondsMeeting_mono ((t.stepVarComponent_inl_eq_iff c T Ω R Λ hX').1 rfl) hdY) hdX
    exact (GField.glue_of_notMem hdo).trans ((f.rest_congr ⟨Y, hY⟩ _ _ (key (.inl ⟨Y, hY⟩) e) d
      (mem_sdiff.2 ⟨hdY, hdh⟩)).trans (GField.glue_of_notMem hdo).symm)

/-! ### The component form -/

section Form

variable (hT : T.HasReferenceFamilies) (F : t.stepTermField c f T Ω R Λ → ℂ) (hF : Measurable F)
  (w : t.stepTermField c f T Ω R Λ → ℝ≥0) (hw : Measurable w)

/-- **The component form of the new term of a step** (Core, `def:density`(iv) for the new term of
`lem:step-term`), made from a form `f` of the old term, for any integrand and for `Λ_{n+1} ⊆ Λ`:
the fields of a component `X` of `Z_{n+1}` are the fields of the components of `Z_n` in `X` and the
values of `V^{out}_n` and of `A'^{out}` at the bonds which meet `X` (`stepVarComponent`), with the
product `τ_X` of the measures `τ_Y`, of Haar measures and of Lebesgue measures. -/
def stepTermComponentForm : (t.stepTermOfIntegrand c f T hT Ω R Λ F hF w hw).ComponentForm where
  Φ X := ∀ i : {i // t.stepVarComponent c T Ω R Λ i = X}, t.StepVar c f Ω R Λ i
  τ X := Measure.pi fun i : {i // t.stepVarComponent c T Ω R Λ i = X} ↦
    t.stepVarMeasure c f Ω R Λ i
  split := t.stepTermSplit c f T hΛ
  measurePreserving_split := t.measurePreserving_stepTermSplit c f T hΛ
  rest := t.stepTermRest c f T hΛ
  measurable_rest := t.measurable_stepTermRest c f T hΛ
  toBlock_eq := t.stepTermToBlock_eq_glue c f T hΛ
  rest_congr X _ _ hφ _ hb :=
    t.stepTermRest_congr c f T hΛ X hφ (mem_sdiff.1 hb).1 (mem_sdiff.1 hb).2

theorem split_stepTermComponentForm :
    (t.stepTermComponentForm c f T hΛ hT F hF w hw).split = t.stepTermSplit c f T hΛ :=
  rfl

theorem rest_stepTermComponentForm :
    (t.stepTermComponentForm c f T hΛ hT F hF w hw).rest = t.stepTermRest c f T hΛ :=
  rfl

theorem τ_stepTermComponentForm (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    (t.stepTermComponentForm c f T hΛ hT F hF w hw).τ X =
      Measure.pi fun i : {i // t.stepVarComponent c T Ω R Λ i = X} ↦
        t.stepVarMeasure c f Ω R Λ i :=
  rfl

/-- **The state of the new term off the Haar block reads the fields of the components of `Z_{n+1}`
only** (Core, `def:density`(iv), `lem:step-term`): its data below the layer `n + 1` are functions of
`φ` and `V^{out}_n`, and its fluctuation fields and pending variables of `φ` (`stepTermBase`).
Nothing is asked of the state of the old term. -/
theorem stateLocal_stepTermComponentForm :
    (t.stepTermComponentForm c f T hΛ hT F hF w hw).StateLocal := by
  have hbase {x y : t.stepTermField c f T Ω R Λ} (h : stepTermFibre x = stepTermFibre y) :
      t.stepTermBase c f T Ω R Λ x = t.stepTermBase c f T Ω R Λ y :=
    congrArg (fun φ ↦ f.fibrePoint φ 1) h
  refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩ <;>
    obtain ⟨h₁, h₂, -⟩ := (stepTermSplit_snd_eq_iff hΛ).1 hxy
  · have hout : stepTermOutField x = stepTermOutField y :=
      congrArg₂ (fun v φ ↦ GField.glue _ v (f.rest φ)) h₂ h₁
    change t.stepTermData c f T Ω R Λ x = Function.update (t.stepTermData c f T Ω R Λ y) (n + 1)
      (t.stepTermToBlock c f T Ω R Λ x)
    funext j
    by_cases hj : j = n + 1
    · subst hj
      rw [Function.update_self]
      simp [stepTermData, stepTermToBlock, stepNewData, Data.withStep]
    · rw [Function.update_of_ne hj]
      simp [stepTermData, stepNewData, Data.withStep, hj, h₁, hout]
  · exact congrArg t.fluct (hbase h₁)
  · exact congrArg t.pending (hbase h₁)

end Form

variable (hT : T.HasReferenceFamilies) (t' : ENNReal)

/-- **The component form of the new term** `newStepTerm` (Core, `def:density`(iv) for the new term
of `lem:step-term`): `stepTermComponentForm` at its integrand. -/
def newStepTermComponentForm : (t.newStepTerm c f T hT Ω R t' Λ).ComponentForm :=
  t.stepTermComponentForm c f T hΛ hT _ _ _ _

theorem split_newStepTermComponentForm :
    (t.newStepTermComponentForm c f T hΛ hT t').split = t.stepTermSplit c f T hΛ :=
  rfl

theorem rest_newStepTermComponentForm :
    (t.newStepTermComponentForm c f T hΛ hT t').rest = t.stepTermRest c f T hΛ :=
  rfl

theorem τ_newStepTermComponentForm
    (X : (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    (t.newStepTermComponentForm c f T hΛ hT t').τ X =
      Measure.pi fun i : {i // t.stepVarComponent c T Ω R Λ i = X} ↦
        t.stepVarMeasure c f Ω R Λ i :=
  rfl

/-- The state of the new term off the Haar block reads the fields of the components only
(`stateLocal_stepTermComponentForm`). -/
theorem stateLocal_newStepTermComponentForm :
    (t.newStepTermComponentForm c f T hΛ hT t').StateLocal :=
  t.stateLocal_stepTermComponentForm c f T hΛ hT _ _ _ _

end CoreTerm

/-! ### The terms of the step on a density -/

namespace Density

variable [CompactSpace G.carrier] [NeZero N] {n : ℕ} {ϱ : Density C G n} {c : DensityConstants C G}
  {hk : n < C.k} (σ : ϱ.StepData c hk) (p : (ϱ.step σ).Index)

/-- **The component form of a term of `T ϱ_n`** (Core, `def:density`(iv), `thm:step-density`), made
from the form of the term of `ϱ_n` in the step data: `CoreTerm.newStepTermComponentForm`, whose
hypothesis holds at every index (`Label.StepTermIndex.newΛ_choice`). -/
def stepComponentForm : ((ϱ.step σ).term p).ComponentForm :=
  (ϱ.term p.1).newStepTermComponentForm c (σ.componentForm p.1) (σ.setting p.1)
    p.2.newΛ_choice.le (σ.hasReferenceFamilies p.1) σ.threshold

theorem split_stepComponentForm :
    (stepComponentForm σ p).split = (ϱ.term p.1).stepTermSplit c (σ.componentForm p.1)
      (σ.setting p.1) p.2.newΛ_choice.le :=
  rfl

theorem rest_stepComponentForm :
    (stepComponentForm σ p).rest = (ϱ.term p.1).stepTermRest c (σ.componentForm p.1)
      (σ.setting p.1) p.2.newΛ_choice.le :=
  rfl

theorem τ_stepComponentForm (X : ((ϱ.step σ).term p).label.largeComponents) :
    (stepComponentForm σ p).τ X = Measure.pi fun i :
      {i // (ϱ.term p.1).stepVarComponent c (σ.setting p.1) p.2.region p.2.R
        p.2.newΛ i = X} ↦
        (ϱ.term p.1).stepVarMeasure c (σ.componentForm p.1) p.2.region p.2.R p.2.newΛ i :=
  rfl

/-- **Every term of `T ϱ_n` has a component form whose state off the Haar block reads the fields of
the components only** (Core, `def:density`(iv), `lem:step-term`), for every step data: neither the
state of the terms of `ϱ_n` nor the numbers of the step enter. -/
theorem stateLocal_stepComponentForm : (stepComponentForm σ p).StateLocal :=
  CoreTerm.stateLocal_newStepTermComponentForm ..

end Density

end WilsonLoop

end CoreLean
