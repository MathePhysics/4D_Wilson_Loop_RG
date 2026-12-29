module

public import CoreLean.WilsonLoop.Core.ComponentGaugeAction
public import CoreLean.WilsonLoop.Core.DensityStep
public import CoreLean.WilsonLoop.Core.LabelGaugeCut
public import CoreLean.WilsonLoop.Core.RIntegratedCoreTerm
public import CoreLean.WilsonLoop.Core.StageCellGauge

/-!
# The operation `𝐑` keeps the action of the gauge transformations — `def:r-operation`

If the gauge transformations of the label of a term act on the product structure of the term
(`DensityTerm.ComponentForm.GaugeAction`), then those of the new label act on that of the new term
of an operation `𝐑`, whose first class is integrated out (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`, `thm:r-operation`).

A transformation `w` of the new label need not belong to the group of the old one: near the
components of the first class the new label asks less.  It is therefore cut off the set `firstNbhd`,
these components with a layer of cells about them (`Label.RChoice.cutGauge`), and acts by the cut on
the old fields of the components which the new label keeps.  The new fields `V_n` of a component of
the second class do not move, since this component is a relic region of the new label, near which
`w = 1`.

The state of the new term is that of the old one at the field `basePoint`, which has fixed values in
the first class, where the cut is `1`.  So it transforms by the cut.  The data and the pending
variables of the new term do not see the difference to `w`; the outer variables do.

## Main definitions

* `CoreLean.WilsonLoop.Label.RChoice.cutGauge`: the cut off the first class, a homomorphism from the
  group of the new label to that of the old one.
* `DensityTerm.ComponentForm.GaugeAction.rCoreForm`: the action on the component form of the
  new term.

## Main statements

* `GaugeAction.StateCovariant.outerVariables_rCoreForm`: the outer variables of the new term
  transform by the cut.
* `GaugeAction.StateCovariant.rCoreForm`: the state of the new term transforms with its fields, if
  that of the old one does, reads the fields of the components only and has no outer variables near
  the first class.
* `CoreTerm.outerVariables_newStepTerm_eq_zero`, `CoreTerm.outerVariables_rCoreTerm_eq_zero`: a step
  and an operation keep the property that all outer variables are `0`, which the term of `ϱ₀` has
  (`Density.outerVariables_initialTerm`).

## Implementation notes

* **Not in the Core**, which has no name for the group `𝒢(ℓ)` of a label (`Label.gaugeGroup`) and no
  action of it on the fields of a term: it reads the invariance of a term, under the transformations
  `ũ` of a step and under the groups `𝒢_j` of the stages, off the closed formula of its integrand.
* **The outer variables near the first class.**  `StateCovariant` asks that the outer variables
  transform by `w` at all the bonds.  In the new term they transform by the cut, so the statement
  has the hypothesis that they vanish at the bonds which start in `firstNbhd`.  It holds for the
  terms of a run, whose outer variables are `0` as long as no step writes them
  (`RunData.outerVariables_run_eq_zero`); when a step does,
  the covariance is to be asked only at the bonds which meet the region `Z_n` of the label.

## References

* Core `def:r-operation`, `thm:r-operation`(i), (v), `def:density`(iv),
  `lem:stage-invariance`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

/-- **Two transformations act alike on forms which vanish where they differ.**  The home of this
lemma is next to `Scales.adLatticeForms` (`Core/OuterVariables.lean`); it is here to spare the
dependents of that file a rebuild. -/
theorem Scales.adLatticeForms_congr {S : Scales} {u u' : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
    {A : (j : ℕ) → Form1 N (S.cellNum j)}
    (h : ∀ j (hj : j ≤ S.k) μ y, u ((S.cells j hj).centre y) = u' ((S.cells j hj).centre y) ∨
      A j μ y = 0) : S.adLatticeForms u A = S.adLatticeForms u' A := by
  funext j
  rcases le_or_gt j S.k with hj | hj
  · rw [adLatticeForms_of_le _ _ hj, adLatticeForms_of_le _ _ hj]
    funext μ y
    rcases h j hj μ y with h | h <;> simp [AdF1, Ad, h]
  · rw [adLatticeForms_of_lt _ _ hj, adLatticeForms_of_lt _ _ hj]

/-! ### The cut off the first class -/

namespace Label.RChoice

variable {ℓ : Label C n} (ρ : ℓ.RChoice) {hLR : 27 < C.L * C.R n}

/-- **The cut of the gauge transformations of the new label off the first class**
(`mulIndicator_compl_firstNbhd_mem_gaugeGroup`), a homomorphism into the group of the old label. -/
def cutGauge : (ℓ.rLabel ρ hLR).gaugeGroup G →* ℓ.gaugeGroup G where
  toFun w := ⟨(ρ.firstNbhd : Set (Site C.size))ᶜ.mulIndicator w.1,
    ρ.mulIndicator_compl_firstNbhd_mem_gaugeGroup w.2⟩
  map_one' := Subtype.ext (Set.mulIndicator_one _ _)
  map_mul' w w' := Subtype.ext (Set.mulIndicator_mul' _ w.1 w'.1)

variable {ρ} {w : (ℓ.rLabel ρ hLR).gaugeGroup G}

theorem cutGauge_apply_of_notMem {x : Site C.size} (hx : x ∉ ρ.firstNbhd) :
    (ρ.cutGauge w).1 x = w.1 x :=
  Set.mulIndicator_of_mem (by simpa using hx) _

theorem cutGauge_apply_of_mem {x : Site C.size} (hx : x ∈ ρ.firstNbhd) :
    (ρ.cutGauge w).1 x = 1 :=
  Set.mulIndicator_of_notMem (by simpa using hx) _

/-- Where a transformation is `1`, so is its cut. -/
theorem cutGauge_apply_eq_one {x : Site C.size} (hx : w.1 x = 1) : (ρ.cutGauge w).1 x = 1 := by
  by_cases h : x ∈ ρ.firstNbhd
  exacts [cutGauge_apply_of_mem h, (cutGauge_apply_of_notMem h).trans hx]

/-- The cut is `1` near the components of the first class. -/
theorem cutGauge_apply_eq_one_of_mem_first {X : Finset (C.pi n ℓ.ord_le).Idx} (hX : X ∈ ρ.first)
    {x : Site C.size} (hx : x ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites X) (C.L ^ n)) :
    (ρ.cutGauge w).1 x = 1 :=
  cutGauge_apply_of_mem (ρ.siteNbhd_firstRegion_subset_firstNbhd
    (siteNbhd_mono (fun _ hy ↦ ρ.mem_firstRegion.2 ⟨X, hX, hy⟩) le_rfl hx))

/-- A transformation of the new label is `1` near the components of the second class, which are
relic regions of the new label. -/
theorem gaugeGroup_rLabel_apply_eq_one {Y : Finset (C.pi n ℓ.ord_le).Idx}
    (hY : Y ∈ ρ.treated \ ρ.first) {x : Site C.size}
    (hx : x ∈ siteNbhd ((C.pi n ℓ.ord_le).unionSites Y) (C.L ^ n)) : w.1 x = 1 :=
  apply_eq_one_of_mem_gaugeGroup w.2 ((mem_rLabel_relics ρ hLR).2 (.inl ⟨Y, hY, rfl⟩)) hx

/-- **The field `V_n` off the Haar distributed bonds of the new label does not see the cut**: such a
bond has an end in the region `Z_n` of the new label, which is that of the old one without the first
class. -/
theorem centre_notMem_firstNbhd {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ (ℓ.rLabel ρ hLR).haarBonds) {y : Site (C.cellNum n)} (hy : y ∈ bondEnds b) :
    (C.cells n ℓ.ord_le).centre y ∉ ρ.firstNbhd := fun h ↦
  disjoint_left.1 ρ.disjoint_firstNbhd_siteNbhd h
    (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting
      (rLabel_Z_self ρ hLR ▸ mem_bondsMeeting_Z_of_notMem_haarBonds hb) hy)

variable (ρ) in
theorem measurable_cutGauge : Measurable (ρ.cutGauge (hLR := hLR) (G := G)) := by
  refine Measurable.subtype_mk (measurable_pi_iff.2 fun x ↦ ?_)
  by_cases h : x ∈ ρ.firstNbhd
  · simp [Set.mulIndicator, h]
  · simpa [Set.mulIndicator, h, Function.comp_def] using
      (measurable_pi_apply x).comp measurable_subtype_coe

end Label.RChoice

namespace DensityTerm.ComponentForm.GaugeAction

variable [CompactSpace G.carrier]

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

section DensityTerm

variable {t : DensityTerm C G n} {f : t.ComponentForm} (a : f.GaugeAction) {P : ROperationParams}
  (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ) (ρ : t.label.RChoice)

/-- The new label of the operation. -/
local notation "ℓ⁺" => Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

/-- **The action on the fields of a component of the new label**: the cut acts on its old fields,
and its new fields `V_n` do not move. -/
def rAct (Y : ℓ⁺.largeComponents) : ℓ⁺.gaugeGroup G →* Equiv.Perm (f.RField P ρ Y.1) where
  toFun w := (a.act ⟨Y.1, (Label.mem_largeComponents_rLabel.1 Y.2).1⟩ (ρ.cutGauge w)).prodCongr
    (Equiv.refl _)
  map_one' := by ext φ <;> simp
  map_mul' w w' := by ext φ <;> simp

variable {a hL ρ}

theorem rAct_apply (Y : ℓ⁺.largeComponents) (w : ℓ⁺.gaugeGroup G) (φ : f.RField P ρ Y.1) :
    a.rAct (P := P) hL ρ Y w φ =
      (a.act ⟨Y.1, (Label.mem_largeComponents_rLabel.1 Y.2).1⟩ (ρ.cutGauge w) φ.1, φ.2) :=
  rfl

/-- The fields of a component near which the transformation is `1` do not move. -/
theorem rAct_eq_self {Y : ℓ⁺.largeComponents} {w : ℓ⁺.gaugeGroup G}
    (h : ∀ x ∈ siteNbhd ((C.pi n t.label.ord_le).unionSites Y.1) (C.L ^ n), w.1 x = 1)
    (φ : f.RField P ρ Y.1) : a.rAct (P := P) hL ρ Y w φ = φ := by
  have h1 : ∀ x ∈ siteNbhd ((C.pi n t.label.ord_le).unionSites Y.1) (C.L ^ n),
      (ρ.cutGauge w).1 x = 1 := fun x hx ↦ Label.RChoice.cutGauge_apply_eq_one (h x hx)
  have h2 := a.act_of_eq_one ⟨Y.1, (Label.mem_largeComponents_rLabel.1 Y.2).1⟩ (ρ.cutGauge w) h1 φ.1
  rw [rAct_apply, h2]

/-- **The old fields of the components transform by the cut**, with fixed values in the first
class, near which the cut is `1`. -/
theorem join_rAct (w : ℓ⁺.gaugeGroup G) (φ : f.RFields P hL ρ) (ψ : ∀ X ∈ ρ.first, f.Φ X) :
    RFields.join (hL := hL) (fun Y ↦ a.rAct hL ρ Y w (φ Y)) ψ =
      fun X ↦ a.act X (ρ.cutGauge w) (φ.join ψ X) := by
  funext ⟨X, hX⟩
  change RFields.joinAt _ ψ X hX = a.act ⟨X, hX⟩ _ (φ.joinAt ψ X hX)
  by_cases h : X ∈ ρ.first
  · have h1 : ∀ x ∈ siteNbhd ((C.pi n t.label.ord_le).unionSites X) (C.L ^ n),
        (ρ.cutGauge w).1 x = 1 := fun x hx ↦
      Label.RChoice.cutGauge_apply_eq_one_of_mem_first h hx
    rw [RFields.joinAt_of_mem _ _ hX h, RFields.joinAt_of_mem _ _ hX h]
    exact (a.act_of_eq_one ⟨X, hX⟩ (ρ.cutGauge w) h1 _).symm
  · rw [RFields.joinAt_of_notMem _ _ hX h, RFields.joinAt_of_notMem _ _ hX h]
    rfl

/-- The new field `V_n` off the Haar distributed bonds of the new label transforms by the induced
transformation. -/
theorem rRest_rAct (w : ℓ⁺.gaugeGroup G) (φ : f.RFields P hL ρ) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∉ ℓ⁺.haarBonds) :
    D.rRest hL (fun Y ↦ a.rAct hL ρ Y w (φ Y)) b.1 b.2 =
      (ℓ⁺.latticeGauge w.1 • D.rRest hL φ) b.1 b.2 := by
  by_cases h : ∃ Y : ℓ⁺.largeComponents, b ∈ ρ.fieldBonds P Y.1
  · obtain ⟨Y, hbY⟩ := h
    have hY : Y.1 ∈ ρ.treated \ ρ.first := mem_sdiff.2
      ⟨(Label.RChoice.mem_fieldBonds.1 hbY).1, (Label.mem_largeComponents_rLabel.1 Y.2).2⟩
    have h1 (y) (hy : y ∈ bondEnds b) : ℓ⁺.latticeGauge w.1 y = 1 :=
      Label.RChoice.gaugeGroup_rLabel_apply_eq_one hY
        (Scales.centre_mem_siteNbhd_of_mem_bondsMeeting
          (ρ.fieldBonds_subset_regionBonds hbY) hy)
    rw [GaugeTransform.smul_apply, h1 b.2 (by simp [bondEnds]),
      h1 (b.2 + unit _ b.1) (by simp [bondEnds]), one_mul, inv_one, mul_one,
      ROperationData.rRest_of_mem _ Y hbY, ROperationData.rRest_of_mem _ Y hbY]
    rfl
  · rw [not_exists] at h
    have hbh : b ∉ t.haarBonds := fun hbh ↦ by
      obtain ⟨Y, hY, hbY⟩ := Label.exists_mem_regionBonds_of_notMem_haarBonds_rLabel hbh hb
      have hYl := ρ.treated_subset (mem_sdiff.1 hY).1
      exact h ⟨Y, Label.mem_largeComponents_rLabel.2 ⟨hYl, (mem_sdiff.1 hY).2⟩⟩
        (Label.RChoice.mem_fieldBonds_of_mem_haarBonds hYl hbY hbh hb)
    have hw (y) (hy : y ∈ bondEnds b) :
        t.label.latticeGauge (ρ.cutGauge w).1 y = ℓ⁺.latticeGauge w.1 y :=
      Label.RChoice.cutGauge_apply_of_notMem (Label.RChoice.centre_notMem_firstNbhd hb hy)
    rw [ROperationData.rRest_of_forall_notMem _ h, join_rAct, a.rest_act _ _ _ hbh,
      GaugeTransform.smul_apply, GaugeTransform.smul_apply, hw b.2 (by simp [bondEnds]),
      hw (b.2 + unit _ b.1) (by simp [bondEnds]), ROperationData.rRest_of_forall_notMem _ h]

/-- **The action preserves the measure of the fields of a component**: for a component of the second
class it is the identity, and that of an untreated one is the old measure. -/
theorem measurePreserving_rAct (Y : ℓ⁺.largeComponents) (w : ℓ⁺.gaugeGroup G) :
    MeasurePreserving (a.rAct (P := P) hL ρ Y w) (D.fieldMeasure 𝔫 r s ρ Y.1)
      (D.fieldMeasure 𝔫 r s ρ Y.1) := by
  by_cases hY : Y.1 ∈ ρ.treated \ ρ.first
  · have h1 : ∀ x ∈ siteNbhd ((C.pi n t.label.ord_le).unionSites Y.1) (C.L ^ n), w.1 x = 1 :=
      fun x hx ↦ Label.RChoice.gaugeGroup_rLabel_apply_eq_one hY hx
    have h2 : ⇑(a.rAct (P := P) hL ρ Y w) = id := funext fun φ ↦ rAct_eq_self h1 φ
    rw [h2]
    exact MeasurePreserving.id _
  · have h : D.fieldMeasure 𝔫 r s ρ Y.1 = f.refMeasure P ρ r Y.1 := by
      simp [ROperationData.fieldMeasure, ROperationData.fieldDensity, hY]
    have h1 := a.measurePreserving_act ⟨Y.1, (Label.mem_largeComponents_rLabel.1 Y.2).1⟩
      (ρ.cutGauge w)
    rw [h]
    exact h1.prod (MeasurePreserving.id _)

variable (P) in
/-- The action on the fields of a component is Borel, jointly in the transformation. -/
theorem measurable_rAct (Y : ℓ⁺.largeComponents) :
    Measurable fun p : ℓ⁺.gaugeGroup G × f.RField P ρ Y.1 ↦ a.rAct hL ρ Y p.1 p.2 := by
  have h1 := a.measurable_act ⟨Y.1, (Label.mem_largeComponents_rLabel.1 Y.2).1⟩
  have h2 : Measurable fun p : ℓ⁺.gaugeGroup G × f.RField P ρ Y.1 ↦ (ρ.cutGauge p.1, p.2.1) :=
    (ρ.measurable_cutGauge.comp measurable_fst).prodMk measurable_snd.fst
  exact (h1.comp h2).prodMk measurable_snd.snd

variable (a) in
/-- The map of the fields of the new term by `w`: the induced gauge transformation on the Haar
distributed field `V_n`, and the action on the fields of the components. -/
def rFieldAct (w : ℓ⁺.gaugeGroup G) (y : f.RSpace P hL ρ) : f.RSpace P hL ρ :=
  (ℓ⁺.latticeGauge w.1 • y.1, fun Y ↦ a.rAct hL ρ Y w (y.2 Y))

/-- The new field `V_n` transforms by the induced transformation. -/
theorem rBlock_rFieldAct (w : ℓ⁺.gaugeGroup G) (y : f.RSpace P hL ρ) :
    D.rBlock (a.rFieldAct w y) = ℓ⁺.latticeGauge w.1 • D.rBlock y := by
  funext μ z
  by_cases hb : (μ, z) ∈ ℓ⁺.haarBonds
  · rw [ROperationData.rBlock, ROperationData.rBlock, GField.glue_of_mem hb,
      GaugeTransform.smul_apply, GField.glue_of_mem hb]
    rfl
  · rw [ROperationData.rBlock, ROperationData.rBlock, GField.glue_of_notMem hb,
      GaugeTransform.smul_apply, GField.glue_of_notMem hb]
    exact rRest_rAct D w y.2 hb

variable {D} in
/-- **The field at which the state of the new term is read moves by the cut**, up to the Haar
distributed field `V_n`: the fields of the components do. -/
theorem split_basePoint_rFieldAct (w : ℓ⁺.gaugeGroup G) (y : f.RSpace P hL ρ) :
    (f.split (D.basePoint (a.rFieldAct w y))).2 =
      (f.split (a.fieldAct (ρ.cutGauge w) (D.basePoint y))).2 := by
  rw [split_fieldAct]
  simp only [ROperationData.basePoint, split_fibrePoint]
  exact join_rAct w y.2 _

end DensityTerm

section CoreTerm

variable [NeZero N] {t : CoreTerm C G n} {f : t.ComponentForm} (a : f.GaugeAction)
  {P : ROperationParams} (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
  (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) (ρ : t.label.RChoice)

/-- The new label of the operation. -/
local notation "ℓ⁺" => Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

/-- **The action on the component form of the new term with its state**, for the operation of Core
`def:r-operation`, `thm:r-operation`.  The construction of the action is not in the Core. -/
protected def rCoreForm : (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).GaugeAction where
  act := a.rAct hL ρ
  measurable_act := measurable_rAct P
  measurePreserving_act := measurePreserving_rAct D 𝔫 r s
  act_of_eq_one Y w h φ := by
    have h' : ∀ x ∈ siteNbhd ((C.pi n t.label.ord_le).unionSites Y.1) (C.L ^ n), w.1 x = 1 := h
    exact rAct_eq_self h' φ
  rest_act w φ b hb := by
    have hb' : b ∉ ℓ⁺.haarBonds := hb
    have h := rRest_rAct (a := a) (hL := hL) D w φ hb'
    have e1 : (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).rest (fun X ↦ a.rAct hL ρ X w (φ X)) b.1 b.2 =
      D.rRest hL (fun Y ↦ a.rAct hL ρ Y w (φ Y)) b.1 b.2 := rfl
    have e2 : ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).label.latticeGauge w.1 •
      (D.rCoreForm hL 𝔫 r s c 𝔱 ρ).rest φ) b.1 b.2 =
        (ℓ⁺.latticeGauge w.1 • D.rRest hL φ) b.1 b.2 := rfl
    exact (e1.trans h).trans e2.symm
  weight_act _ _ _ _ := rfl

variable {a D hL 𝔫 r s c 𝔱 ρ}

theorem fieldAct_rCoreForm (w : ℓ⁺.gaugeGroup G) (y : f.RSpace P hL ρ) :
    (a.rCoreForm D hL 𝔫 r s c 𝔱 ρ).fieldAct w y = a.rFieldAct w y :=
  rfl

namespace StateCovariant

variable (h : a.StateCovariant) (hf : f.StateLocal)
include h hf

/-- **The outer variables of the new term transform by the cut off the first class**, with no
condition on them, for the operation of Core `def:r-operation`.  Not in the Core. -/
theorem outerVariables_rCoreForm (w : ℓ⁺.gaugeGroup G) (y : f.RSpace P hL ρ) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).outerVariables (a.rFieldAct w y) =
      C.adLatticeForms (fun x ↦ ((ρ.cutGauge w).1 x : (Matrix (Fin N) (Fin N) ℂ)ˣ))
        ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).outerVariables y) := by
  rw [ROperationData.outerVariables_rCoreTerm, ROperationData.outerVariables_rCoreTerm,
    ← h.outerVariables_fieldAct, CoreTerm.outerVariables_eq_latticeForm,
    CoreTerm.outerVariables_eq_latticeForm, hf.fluct_eq _ _ (split_basePoint_rFieldAct w y)]

/-- The pending variables of the new term do not move. -/
theorem pending_rCoreForm (w : ℓ⁺.gaugeGroup G) (y : f.RSpace P hL ρ) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).pending (a.rFieldAct w y) =
      (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).pending y := by
  rw [ROperationData.pending_rCoreTerm, ROperationData.pending_rCoreTerm,
    hf.pending_eq _ _ (split_basePoint_rFieldAct w y), h.pending_fieldAct]

/-- **The data of the new term transform by `w` where the term has them**: at the scales `j < n`
its bonds have their ends outside the new `Ω_{j+1}`, hence outside `firstNbhd`, and at the scale `n`
the datum is the field `V_n`. -/
theorem data_rCoreForm (hρ : ρ.TreatsSmallOld P.toOperationParams) (w : ℓ⁺.gaugeGroup G)
    (y : f.RSpace P hL ρ) :
    Set.EqOn
      ((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).data (a.rFieldAct w y)).toBond
      (((D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).data y).gauge w.1).toBond ℓ⁺.termDataBonds := by
  rintro ⟨j, b⟩ ⟨hj, hb⟩
  change j ≤ n at hj
  have hjk : j ≤ C.k := hj.trans t.label.ord_le
  simp only [Data.toBond_apply]
  rcases hj.lt_or_eq with hj | rfl
  · have hw (z) (hz : z ∈ bondEnds b) :
        (ρ.cutGauge w).1 ((C.cells j hjk).centre z) = w.1 ((C.cells j hjk).centre z) := by
      refine Label.RChoice.cutGauge_apply_of_notMem
        (Label.RChoice.notMem_firstNbhd_of_notMem_Ω ρ
        (hLR := C.lt_L_mul_R_of_le_L hL n) hj fun hzΩ ↦ hb hjk ?_)
      rw [bondEnds, Sym2.mem_iff] at hz
      rcases hz with rfl | rfl
      exacts [Scales.mem_bondsMeeting.2 (.inl hzΩ), Scales.mem_bondsMeeting.2 (.inr hzΩ)]
    have hbt : (⟨j, b⟩ : C.toScales.Bond) ∈ t.label.termDataBonds := by
      refine ⟨hj.le, fun _ hb' ↦ hb hjk (Scales.bondsMeeting_mono ?_ hb')⟩
      rw [Label.rLabel_Ω_of_le ρ _ hj]
      exact subset_union_left
    rw [ROperationData.data_rCoreTerm, ROperationData.data_rCoreTerm,
      Label.RChoice.newData_of_ne hj.ne, hf.data_eq _ _ (split_basePoint_rFieldAct w y),
      Function.update_of_ne hj.ne]
    exact (h.data_fieldAct (ρ.cutGauge w) (D.basePoint y) hbt).trans
      (Data.gauge_apply_congr hjk (by rw [Label.RChoice.newData_of_ne hj.ne])
        (hw _ (Sym2.mem_mk_left _ _)) (hw _ (Sym2.mem_mk_right _ _)))
  · have hd (x : f.RSpace P hL ρ) : (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).data x j = D.rBlock x :=
      (ROperationData.stateLocal_rCoreForm hρ hf).data_self x
    rw [Data.gauge_apply_of_le _ _ hjk, hd, hd, rBlock_rFieldAct D]
    rfl

/-- **The state of the new term of an operation transforms with its fields** (`StateCovariant`), if
that of the old term does and reads the fields of the components only, for a choice which treats
small and old components.

The hypothesis `h₀`, that the old outer variables vanish at the bonds which start near the first
class, is not in the Core.  It is needed because the statement asks that the outer variables
transform by `w` at all the bonds, and they transform by the cut (`outerVariables_rCoreForm`).  It
holds along the run, where they are `0` (`CoreTerm.outerVariables_newStepTerm_eq_zero`,
`CoreTerm.outerVariables_rCoreTerm_eq_zero`, `RunData.outerVariables_run_eq_zero`);
once a step writes them, the covariance is to be asked at the bonds which meet the region `Z_n` of
the label only (debt #920). -/
theorem rCoreForm (hρ : ρ.TreatsSmallOld P.toOperationParams)
    (h₀ : ∀ (y : f.RSpace P hL ρ) j (hj : j ≤ C.k) μ z, (C.cells j hj).centre z ∈ ρ.firstNbhd →
      t.outerVariables (D.basePoint y) j μ z = 0) :
    (a.rCoreForm D hL 𝔫 r s c 𝔱 ρ).StateCovariant where
  data_fieldAct := h.data_rCoreForm hf hρ
  outerVariables_fieldAct w y := by
    refine (h.outerVariables_rCoreForm hf w y).trans (Scales.adLatticeForms_congr fun j hj μ z ↦ ?_)
    by_cases hz : (C.cells j hj).centre z ∈ ρ.firstNbhd
    · exact .inr ((congrFun (congrFun (congrFun
        (D.outerVariables_rCoreTerm hL 𝔫 r s c 𝔱 ρ y) j) μ) z).trans (h₀ y j hj μ z hz))
    · exact .inl (congrArg _ (Label.RChoice.cutGauge_apply_of_notMem hz))
  pending_fieldAct := h.pending_rCoreForm hf

end StateCovariant

end CoreTerm

end DensityTerm.ComponentForm.GaugeAction

/-! ### The outer variables after a step and after an operation -/

namespace CoreTerm

variable [CompactSpace G.carrier] [NeZero N] (t : CoreTerm C G n)

/-- **The outer variables of a new term of a step are those of the old term**, at the point of the
fibre at which the fluctuation is `0`: the step does not write its own variable `A'^out` into the
state yet (debt #920; Core, `def:step-operation`). -/
theorem outerVariables_newStepTerm (c : DensityConstants C G) (f : t.ComponentForm)
    {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
    {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).outerVariables y =
      t.outerVariables (t.stepTermBase c f T Ω R Λ y) :=
  rfl

variable {t}

/-- **A step keeps terms without outer variables** (`outerVariables_newStepTerm`). -/
theorem outerVariables_newStepTerm_eq_zero (h : ∀ x, t.outerVariables x = 0)
    (c : DensityConstants C G) (f : t.ComponentForm) {r : ℝ} {L : ℕ} {O : OldTestsConstants}
    {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k}
    (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk) (hT : T.HasReferenceFamilies)
    (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx) (t' : ℝ≥0∞)
    (Λ : Finset (C.r (n + 1) hk).Idx) (y : (t.newStepTerm c f T hT Ω R t' Λ).Field) :
    (t.newStepTerm c f T hT Ω R t' Λ).outerVariables y = 0 :=
  (t.outerVariables_newStepTerm c f T hT Ω R t' Λ y).trans (h _)

/-- **An operation `𝐑` keeps terms without outer variables**: the new term has those of the old
one. -/
theorem outerVariables_rCoreTerm_eq_zero (h : ∀ x, t.outerVariables x = 0) {f : t.ComponentForm}
    {P : ROperationParams} (D : f.ROperationData P) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4)) (s : ℝ)
    (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales) (ρ : t.label.RChoice) (y) :
    (D.rCoreTerm hL 𝔫 r s c 𝔱 ρ).outerVariables y = 0 :=
  (D.outerVariables_rCoreTerm hL 𝔫 r s c 𝔱 ρ y).trans (h _)

end CoreTerm

end WilsonLoop

end CoreLean
