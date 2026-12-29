module

public import CoreLean.WilsonLoop.Core.AveragedData
public import CoreLean.WilsonLoop.Core.CarriedRIntegrals
public import CoreLean.WilsonLoop.Core.ComponentLocality
public import CoreLean.WilsonLoop.Core.RIntegratedHistory
public import CoreLean.WilsonLoop.Core.RIntegratedMean

/-!
# The operation `𝐑` with the integrals of the construction — `thm:r-operation`(i), (v)

The operation `𝐑ϱ` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`,
`thm:r-operation`) integrates the old fields of the components of the first class out; the Core
takes these integrals in the coordinates of the stages (`lem:stage-coordinates`).
`Density.rCoreMeanOn` (`Core/RIntegratedMean`) forms the operation from given integrals.  This file
chooses them, among those with the properties of the construction (`ROperationData.IsConstruction`),
as the step data of the construction are chosen (`Density.constructionStepData`), so that the
operation can be iterated along a run.

## Main definitions

* `DensityTerm.ComponentForm.HasROperationData`: a term, in a component form, has integrals over the
  old fields of its small and old components with the properties of the construction;
  `HasROperationData.data`: such integrals.  An operation on no component has them
  (`HasROperationData.of_eq_empty`).
* `Density.constructionROperationOn`: `𝐑ϱ` with these integrals, averaged over the orientations.
* `Density.constructionROperationMulOn`: `𝐑(W ϱ)`, for a factor `W` of the terms, with the integrals
  of `ϱ` ([WL] `eq:carried-step`).
* `Density.rCoreMeanFormOn`: the component forms of the terms of `𝐑ϱ`.

The sets `S` of the components which the operation may treat are a parameter.  Along a run they are
the small and old components of the terms, (i)–(v) of `def:treated-components`
(`Density.markedOldComponents`, `RunData.oldComponents`).

## Main statements

* `Density.stateLocal_rCoreMeanFormOn`, `Density.componentLocal_rCoreMeanFormOn`: the state of a
  term of `𝐑ϱ` is local in its component form if those of the terms of `ϱ` are.
* `Density.complexIntegral_constructionROperationMulOn_eq`: `𝐑(W ϱ)` is `𝐑ϱ` with the carried
  factor; `Density.complexIntegral_constructionROperationMulOn`: `∫ f d𝐑(W ϱ) = ∫ f d(W ϱ)`.

## Implementation notes

* **The coordinates are not pinned.**  The integrals are characterised by their properties
  (`ROperationData.IsConstruction`), not by the coordinates of the stages, and the integrals of
  `𝐑ϱ` do not depend on the choice (`lem:r-integrals`).
* **No integrals.**  The terms of `ϱ` which have no integrals of the construction are dropped, as
  the step without step data is the density without terms (`Density.stepOpt`).  By
  `thm:r-operation`(i) every term of a fresh density of the construction has them, so for these
  densities nothing is dropped.  The statements on the integrals of `𝐑ϱ` ask that every term has
  integrals; those on the form, the domination, and the carried factor do not.

## References

* Core, `def:r-operation`, `thm:r-operation`, `lem:stage-coordinates`, `lem:r-integrals`.
* Supplement, `S-prop:ensemble-operation`; [WL] `eq:carried-step`.
-/

@[expose] public section

open Asymptotics MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]

/-! ### The integrals of the construction -/

namespace DensityTerm.ComponentForm

variable {t : CoreTerm C G n} {P : ROperationParams} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ}

/-- **The term has integrals over the old fields of the components `S`** on which the operation acts
(Core, `lem:stage-coordinates`, `thm:r-operation`(i), (v)) in the component form `f`: data of the
operation with the properties of the construction (`ROperationData.IsConstruction`). -/
def HasROperationData (f : t.ComponentForm) (P : ROperationParams)
    (S : Finset (Finset (C.pi n t.label.ord_le).Idx)) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (s : ℝ) : Prop :=
  ∃ D : f.ROperationData P, D.IsConstruction S hL 𝔫 s

variable {f : t.ComponentForm} {S : Finset (Finset (C.pi n t.label.ord_le).Idx)}

/-- The data of the operation for a term, chosen among those of the construction. -/
def HasROperationData.data (h : f.HasROperationData P S hL 𝔫 s) : f.ROperationData P :=
  h.choose

theorem HasROperationData.isConstruction_data (h : f.HasROperationData P S hL 𝔫 s) :
    h.data.IsConstruction S hL 𝔫 s :=
  h.choose_spec

omit [NeZero N] in
/-- The components of a term with a field have fields. -/
theorem nonempty_fields [Nonempty t.Field] (f : t.ComponentForm) : Nonempty f.Fields :=
  ⟨(f.split (Classical.arbitrary t.Field)).2⟩

/-- **An operation on no component has integrals over the old fields**: there is nothing to
integrate, and the properties of the construction speak of the components of the operation only. -/
theorem HasROperationData.of_eq_empty [Nonempty t.Field] (f : t.ComponentForm) (h : S = ∅) :
    f.HasROperationData P S hL 𝔫 s :=
  ⟨{ integral := fun _ ↦ default, base := Classical.choice f.nonempty_fields },
    { exists_isChangeOfVariables := fun X hX _ ↦ by simp [h] at hX
      isOverSlab := fun X hX _ ↦ by simp [h] at hX
      exists_mass_le := fun X hX _ ↦ by simp [h] at hX
      mass_ne_zero := fun ρ _ hρ X hX ↦ by simpa [h] using hρ (ρ.first_subset hX) }⟩

end DensityTerm.ComponentForm

namespace Density

variable {ϱ : Density C G n}

/-! ### The new terms have fields

The integrals over the old fields contain values of these (`ROperationData.base`), so a term has
them only if it has a field. -/

/-- The terms of `𝐑ϱ` have fields, the terms of `ϱ` being those which have integrals over the old
fields. -/
theorem nonempty_field_term_rCoreMeanOn {F : ∀ i, (ϱ.term i).ComponentForm} {P : ROperationParams}
    {J : Set ϱ.Index} (D : ∀ i : J, (F i).ROperationData P) (S : ϱ.ComponentSets)
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G)
    (𝔱 : TransportRule G C.toScales)
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    Nonempty ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).Field :=
  ⟨(fun _ ↦ 1, fun Y ↦
    ((D p.1).base ⟨Y, (Label.mem_largeComponents_rLabel.1 Y.2).1⟩, fun _ ↦ 1))⟩

/-- The terms of `T ϱ` have fields if those of `ϱ` have. -/
theorem nonempty_field_term_stepOpt {c : DensityConstants C G} {hk : n < C.k}
    (h : ∀ i, Nonempty (ϱ.term i).Field) (σ : Option (ϱ.StepData c hk)) :
    ∀ p : (ϱ.stepOpt σ).Index, Nonempty ((ϱ.stepOpt σ).term p).Field :=
  forall_term_stepOpt (p := fun t ↦ Nonempty t.Field) fun σ _ p ↦
    have := h p.1
    ⟨((σ.componentForm p.1).nonempty_fields.some, fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 0)⟩

/-! ### The component forms of the new terms -/

section Forms

variable {F : ∀ i, (ϱ.term i).ComponentForm} {P : ROperationParams} {J : Set ϱ.Index}
  (D : ∀ i : J, (F i).ROperationData P) (S : ϱ.ComponentSets) (hL : 28 ≤ C.L)
  (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G) (𝔱 : TransportRule G C.toScales)

/-- **The component form of a term of `𝐑ϱ`** (Core, `def:density`(iv), `thm:r-operation`(v)):
`ROperationData.rCoreForm`, with the weight of the orientations in the integrand. -/
def rCoreMeanFormOn (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) :
    ((rCoreMeanOn D S hL 𝔫 s c 𝔱).term p).ComponentForm :=
  ((D p.1).rCoreForm hL 𝔫 p.2.1.extend s c 𝔱 p.2.2.choice).mulIntegrand _ measurable_const

variable {D S hL 𝔫 s c 𝔱}

/-- **The state of a term of `𝐑ϱ` is local on the fibres** (Core, `def:density`(iv),
`thm:r-operation`(i), (v)) if those of the terms of `ϱ` are. -/
theorem stateLocal_rCoreMeanFormOn (h : ∀ i, (F i).StateLocal)
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) : (rCoreMeanFormOn D S hL 𝔫 s c 𝔱 p).StateLocal :=
  (DensityTerm.ComponentForm.ROperationData.stateLocal_rCoreForm
    p.2.2.treatsSmallOld (h p.1)).mulIntegrand _ _

/-- **The state of a term of `𝐑ϱ` is local component by component** (Core, `def:density`(iv),
`thm:r-operation`(i), (v)) if those of the terms of `ϱ` are. -/
theorem componentLocal_rCoreMeanFormOn (h : ∀ i, (F i).ComponentLocal)
    (p : (rCoreMeanOn D S hL 𝔫 s c 𝔱).Index) : (rCoreMeanFormOn D S hL 𝔫 s c 𝔱 p).ComponentLocal :=
  (DensityTerm.ComponentForm.ROperationData.componentLocal_rCoreForm (h p.1)).mulIntegrand _ _

end Forms

/-! ### The operation -/

section Definition

variable (F : ∀ i, (ϱ.term i).ComponentForm) (P : ROperationParams) (S : ϱ.ComponentSets)
  (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) (c : DensityConstants C G)
  (𝔱 : TransportRule G C.toScales)

/-- The chosen integrals over the old fields, for the terms of `ϱ` which have integrals of the
construction. -/
def constructionROperationData (i : {i | (F i).HasROperationData P (S i) hL 𝔫 s}) :
    (F i).ROperationData P :=
  DensityTerm.ComponentForm.HasROperationData.data i.2

theorem isConstruction_constructionROperationData
    (i : {i | (F i).HasROperationData P (S i) hL 𝔫 s}) :
    (constructionROperationData F P S hL 𝔫 s i).IsConstruction (S i) hL 𝔫 s :=
  DensityTerm.ComponentForm.HasROperationData.isConstruction_data i.2

/-- **The operation `𝐑ϱ` with the integrals of the construction** (Core, `def:r-operation`,
`eq:joint-operation`, `thm:r-operation`(i), (v)), averaged over the orientations, for a density
whose terms have the component forms `F`: `Density.rCoreMeanOn` with the integrals
`HasROperationData.data`.  A term of `ϱ` without integrals of the construction is dropped; by
`thm:r-operation`(i) a fresh density of the construction has no such term. -/
abbrev constructionROperationOn : Density C G n :=
  rCoreMeanOn (constructionROperationData F P S hL 𝔫 s) S hL 𝔫 s c 𝔱

variable (W : ∀ i, (ϱ.term i).Field → ℂ) (hW : ∀ i, Measurable (W i))

/-- **The operation `𝐑(W ϱ)` on a density with a factor `W` of its terms, made with the integrals of
`ϱ`** (Supplement, `S-prop:ensemble-operation`; [WL] `eq:carried-step`): the integrals over the old
fields do not read the integrand (`ROperationData.mulIntegrand`), and the numerator is formed by the
operations of the density. -/
abbrev constructionROperationMulOn : Density C G n :=
  rCoreMeanOn (ϱ := ϱ.mulIntegrand W hW) (J := {i | (F i).HasROperationData P (S i) hL 𝔫 s})
    (F := fun i ↦ (F i).mulIntegrand (W i) (hW i))
    (fun i ↦ (constructionROperationData F P S hL 𝔫 s i).mulIntegrand (W i.1) (hW i.1)) S hL 𝔫 s c 𝔱

end Definition

/-! ### The operation on a density with a factor -/

variable {F : ∀ i, (ϱ.term i).ComponentForm} {P : ROperationParams} {S : ϱ.ComponentSets}
  {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G} {s : ℝ} {c : DensityConstants C G}
  {𝔱 : TransportRule G C.toScales}
  {W : ∀ i, (ϱ.term i).Field → ℂ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- **`𝐑(W ϱ)` is `𝐑ϱ` with the carried factor, as complex measures** ([WL] `eq:carried-step`;
Supplement `S-prop:ensemble-operation`(ii)), for a positive density whose terms are terms of a fresh
density (`Density.complexIntegral_rCoreMeanOn_mulIntegrand`). -/
theorem complexIntegral_constructionROperationMulOn_eq (hset : ϱ.IsIntegratedOutSetting P S 𝔫 s c)
    (hpos : ϱ.toDensityExpansion.IsPositive) (hW : ∀ i, Measurable (W i))
    (f : GField G (C.cellNum n) → E) :
    (constructionROperationMulOn F P S hL 𝔫 s c 𝔱 W hW).complexIntegral f =
      ((constructionROperationOn F P S hL 𝔫 s c 𝔱).mulIntegrand
        (rCoreMeanFactorOn (constructionROperationData F P S hL 𝔫 s) S hL 𝔫 s c 𝔱 W)
        (measurable_rCoreMeanFactorOn _ S hL 𝔫 s c 𝔱 hW)).complexIntegral f :=
  complexIntegral_rCoreMeanOn_mulIntegrand (isConstruction_constructionROperationData F P S hL 𝔫 s)
    hset hpos hW f

/-- **Core `lem:r-integrals` for a density with a factor: `∫ f d𝐑(W ϱ) = ∫ f d(W ϱ)`** ([WL]
`sec:two-integrals`: the operation preserves the integral "for complex measures as well"), for a
density with finitely many terms, all of which have integrals of the construction and are terms of a
fresh density, when the terms with the factor satisfy the hypotheses of `lem:r-integrals`. -/
theorem complexIntegral_constructionROperationMulOn [ConnectedSpace G.carrier] [Finite ϱ.Index]
    (hF : ∀ i, (F i).HasROperationData P (S i) hL 𝔫 s)
    (hset : ϱ.IsIntegratedOutSetting P S 𝔫 s c)
    (hS : ∀ i, S i ⊆ (ϱ.term i).smallOldComponents P)
    (hW : ∀ i, Measurable (W i)) (h : (ϱ.mulIntegrand W hW).IsRIntegralsSetting P S hL 𝔫 s)
    {f : GField G (C.cellNum n) → E}
    (hf : ∀ i, (ϱ.term i).label.IsRIntegralsTest P (S i) f) :
    (constructionROperationMulOn F P S hL 𝔫 s c 𝔱 W hW).complexIntegral f =
      (ϱ.mulIntegrand W hW).complexIntegral f :=
  complexIntegral_rCoreMeanOn (ϱ := ϱ.mulIntegrand W hW)
    (F := fun i ↦ (F i).mulIntegrand (W i) (hW i))
    (D := fun i ↦ (constructionROperationData F P S hL 𝔫 s i).mulIntegrand (W i.1) (hW i.1))
    (fun i ↦ (isConstruction_constructionROperationData F P S hL 𝔫 s i).mulIntegrand (hW i.1))
    (hset.mulIntegrand hW fun i ↦ ((h i).choose_spec 1).integrable) hF hS h hf

end Density

end WilsonLoop

end CoreLean
