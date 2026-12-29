module

public import CoreLean.WilsonLoop.Core.LabelComponentBonds
public import CoreLean.WilsonLoop.Core.ComponentIntegral
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Constructions.PiWithDensity

/-!
# The fields of a term of `𝐑ϱ`

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`) forms
from a term `τ_t` with treated components `𝒳` and a first class `𝒳₁ ⊂ 𝒳` a term of the new label
(`Label.rLabel`).  This file writes out its fields and their reference measure, the new field
`V_n`, and the old fields as a function of the new ones and of the coordinates of the integrals
`𝐓'_n(X)`, `X ∈ 𝒳₁`, over the old fields of the components of the first class
(`Core/ComponentIntegral.lean`), for a component form `f` of `τ_t`.

* **The first class.**  A component `X ∈ 𝒳₁` has no fields of its own: `V_n` on all the bonds which
  meet `X` is a Haar distributed field of the new label, and the old fields of `X` are integrated
  out.
* **The second class.**  A component `Y ∈ 𝒳 ∖ 𝒳₁` keeps its old fields, which are pending
  variables, and has as new fields `V_n` on the bonds with an end in its box `Λ_Y` and on the old
  Haar distributed bonds near `Y` (`Label.RChoice.fieldBonds`): `(Y, n)` is a relic region of the
  new label, on whose bonds `V_n` is not among the Haar distributed fields.  Its reference measure
  is `τ_Y` times the Haar measure off `G_r` and the Dirac masses at `1` on `G_r`
  (`thm:r-operation`(v): "`k^r_Y` times Haar measure off `G_r` on the slice", without the density
  `k^r_Y`).  The measure of the new term has a density with respect to it
  (`Core/RIntegratedMeasure.lean`).
* **The untreated components** keep their fields and their measure.

## Main definitions

Let `f` be a component form of `τ_t`, `ρ` the choice of the treated components, and `D` the
integrals over the old fields.

* `DensityTerm.ComponentForm.RField`, `refMeasure`: the fields of a component of the new label and
  their reference measure.
* `DensityTerm.ComponentForm.RSpace`, `rRefMeasure`: the fields of the new term and their
  reference measure.
* `DensityTerm.ComponentForm.ROperationData.rBlock`: the new field `V_n`; `rRest`: its values off
  the Haar distributed bonds.
* `DensityTerm.ComponentForm.ROperationData.RCoord`, `coordMeasure`: the coordinates of the
  integrals over the first class, and their measure.
* `DensityTerm.ComponentForm.ROperationData.oldPoint`: the field of `τ_t` at a field of the new term
  and the coordinates; `basePoint`: the one at the base values of the first class; `density`: the
  product of the densities of the integrals.

## Main statements

* `DensityTerm.ComponentForm.ROperationData.rRest_congr`: on the bonds of a component of the new
  label the new field `V_n` is a function of the fields of the component (`def:density`(iv)).
* `DensityTerm.ComponentForm.ROperationData.toBlock_oldPoint_eq`: off the boxes of the treated
  components the old field `V_n` is the new one, wherever the densities do not vanish.

## References

* Core, `def:r-operation`, the text after `lem:r-integrals`, `lem:r-term`, `thm:r-operation`(i),
  (v), `def:density`(iv), `lem:stage-coordinates`.
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace DensityTerm.ComponentForm

variable {t : DensityTerm C G n} (f : t.ComponentForm) (P : ROperationParams)
  (hL : 28 ≤ C.L) (ρ : t.label.RChoice)
  (r : Finset (C.pi n t.label.ord_le).Idx → SignedPerm (Fin 4))

-- The unifier must not unfold the new label in the types of the fields.
attribute [local irreducible] Label.rLabel

/-- The new label of the operation. -/
local notation "ℓ⁺" => Label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)

/-! ### The fields and their measure -/

/-- **The fields of a component `Y` of the new label** (Core, `thm:r-operation`(v)): its old fields,
and `V_n` on the bonds on which it is a new field of `Y` (`Label.RChoice.fieldBonds`). -/
abbrev RField (Y : Finset (C.pi n t.label.ord_le).Idx) : Type :=
  f.Φ Y × (ρ.fieldBonds P Y → G.carrier)

/-- **The reference measure of the fields of a component `Y` of the new label** (Core,
`thm:r-operation`(v), without the density `k^r_Y`): the measure `τ_Y` of the old fields times, on
the bonds with a new field, the Haar measure off the set `G_r` of the box and the Dirac masses at
`1` on `G_r`. -/
def refMeasure (Y : Finset (C.pi n t.label.ord_le).Idx) : Measure (f.RField P ρ Y) :=
  (f.τ Y).prod (Measure.piDiracOn {b | b.1 ∈ t.label.boxGaugeTreeAt P Y (r Y)} 1 (haar G))

instance (Y : Finset (C.pi n t.label.ord_le).Idx) : SigmaFinite (f.refMeasure P ρ r Y) := by
  unfold refMeasure
  infer_instance

/-- The fields of the components of the new label. -/
abbrev RFields : Type :=
  ∀ Y : ℓ⁺.largeComponents, f.RField P ρ Y

/-- **The fields of the new term**: the Haar distributed field `V_n` and the fields of the
components of the new label (Core, `def:density`(iv)). -/
abbrev RSpace : Type :=
  (ℓ⁺.haarBonds → G.carrier) × f.RFields P hL ρ

/-- **The reference measure of the fields of the new term** (Core, `def:density`(iv),
`thm:r-operation`(v)): the Haar measure on the Haar distributed bonds of the new label times the
reference measures of the fields of its components. -/
def rRefMeasure : Measure (f.RSpace P hL ρ) :=
  (Measure.pi fun _ ↦ haar G).prod
    (Measure.pi fun Y : ℓ⁺.largeComponents ↦ f.refMeasure P ρ r Y)

instance : SigmaFinite (f.rRefMeasure P hL ρ r) := by
  unfold rRefMeasure
  infer_instance

variable {f P hL ρ}

/-- The fields of a component `X` of the old label which is not of the first class, from the fields
of the components of the new label. -/
def RFields.keptField (φ : f.RFields P hL ρ) (X : Finset (C.pi n t.label.ord_le).Idx)
    (hX : X ∈ t.label.largeComponents) (h : X ∉ ρ.first) : f.RField P ρ X :=
  φ ⟨X, Label.mem_largeComponents_rLabel.2 ⟨hX, h⟩⟩

open Classical in
/-- The old fields of a component `X`: those which the new label keeps, and `ψ` in the first
class. -/
def RFields.joinAt (φ : f.RFields P hL ρ) (ψ : ∀ X ∈ ρ.first, f.Φ X)
    (X : Finset (C.pi n t.label.ord_le).Idx) (hX : X ∈ t.label.largeComponents) : f.Φ X :=
  if h : X ∈ ρ.first then ψ X h else (φ.keptField X hX h).1

/-- **The old fields of the components**: those which the new label keeps, and `ψ` in the first
class. -/
def RFields.join (φ : f.RFields P hL ρ) (ψ : ∀ X ∈ ρ.first, f.Φ X) : f.Fields :=
  fun X ↦ φ.joinAt ψ X.1 X.2

theorem RFields.joinAt_of_mem (φ : f.RFields P hL ρ) (ψ : ∀ X ∈ ρ.first, f.Φ X)
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ t.label.largeComponents)
    (h : X ∈ ρ.first) : φ.joinAt ψ X hX = ψ X h :=
  dite_eq_left h

theorem RFields.joinAt_of_notMem (φ : f.RFields P hL ρ) (ψ : ∀ X ∈ ρ.first, f.Φ X)
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ t.label.largeComponents)
    (h : X ∉ ρ.first) : φ.joinAt ψ X hX = (φ.keptField X hX h).1 :=
  dite_eq_right h

/-- On the bonds of a component `X` the old field `V_n` is a function of the old fields of `X`. -/
theorem RFields.rest_join_congr {φ φ' : f.RFields P hL ρ} {ψ ψ' : ∀ X ∈ ρ.first, f.Φ X}
    {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ t.label.largeComponents)
    (h : φ.joinAt ψ X hX = φ'.joinAt ψ' X hX) {b : Fin 4 × Site (C.cellNum n)}
    (hb : b ∈ t.componentBonds X) :
    f.rest (φ.join ψ) b.1 b.2 = f.rest (φ'.join ψ') b.1 b.2 :=
  f.rest_congr ⟨X, hX⟩ _ _ h b hb

@[fun_prop]
theorem _root_.Measurable.rFields_join {α : Type*} [MeasurableSpace α] {φ : α → f.RFields P hL ρ}
    {ψ : α → ∀ X ∈ ρ.first, f.Φ X} (hφ : Measurable φ)
    (hψ : ∀ X hX, Measurable fun a ↦ ψ a X hX) : Measurable fun a ↦ (φ a).join (ψ a) := by
  refine measurable_pi_iff.2 fun ⟨X, hX⟩ ↦ ?_
  by_cases h : X ∈ ρ.first
  · have he : (fun a ↦ (φ a).joinAt (ψ a) X hX) = fun a ↦ ψ a X h :=
      funext fun a ↦ (φ a).joinAt_of_mem (ψ a) hX h
    exact he ▸ hψ X h
  · have he : (fun a ↦ (φ a).joinAt (ψ a) X hX) = fun a ↦ ((φ a).keptField X hX h).1 :=
      funext fun a ↦ (φ a).joinAt_of_notMem (ψ a) hX h
    have hk : Measurable fun a ↦ (φ a).keptField X hX h := (measurable_pi_apply _).comp hφ
    exact he ▸ hk.fst

variable (hL ρ)

namespace ROperationData

variable (D : f.ROperationData P)

variable {ρ} in
/-- The integral over the old fields of a component of the first class. -/
abbrev firstIntegral {X : Finset (C.pi n t.label.ord_le).Idx} (hX : X ∈ ρ.first) :
    f.ComponentIntegral P ⟨X, ρ.first_subset_largeComponents hX⟩ :=
  D.integral ⟨X, ρ.first_subset_largeComponents hX⟩

/-! ### The new field `V_n` -/

variable {ρ} in
open Classical in
/-- **The new field `V_n` off the Haar distributed bonds of the new label**: the new fields of the
components of the second class, and elsewhere, on the slabs of these components and on the bonds of
the untreated ones, the old field `V_n`, a function of the old fields of the component. -/
def rRest (φ : f.RFields P hL ρ) : GField G (C.cellNum n) := fun μ x ↦
  if h : ∃ Y : ℓ⁺.largeComponents, (μ, x) ∈ ρ.fieldBonds P Y.1 then
    (φ h.choose).2 ⟨_, h.choose_spec⟩
  else f.rest (φ.join fun X hX ↦ D.base ⟨X, ρ.first_subset_largeComponents hX⟩) μ x

@[fun_prop]
theorem measurable_rRest : Measurable (D.rRest hL (ρ := ρ)) := by
  refine measurable_pi_iff.2 fun μ ↦ measurable_pi_iff.2 fun x ↦ ?_
  unfold rRest
  split_ifs with h
  · exact (measurable_pi_apply _).comp (measurable_snd.comp (measurable_pi_apply _))
  · exact (measurable_pi_apply x).comp ((measurable_pi_apply μ).comp (f.measurable_rest.comp
      (measurable_id.rFields_join fun _ _ ↦ measurable_const)))

variable {hL ρ D} in
/-- On a bond with a new field of the component `Y`, the new field `V_n` is this field. -/
theorem rRest_of_mem (φ : f.RFields P hL ρ) (Y : ℓ⁺.largeComponents)
    {b : Fin 4 × Site (C.cellNum n)} (hb : b ∈ ρ.fieldBonds P Y.1) :
    D.rRest hL φ b.1 b.2 = (φ Y).2 ⟨b, hb⟩ := by
  have h : ∃ Y : ℓ⁺.largeComponents, (b.1, b.2) ∈ ρ.fieldBonds P Y.1 := ⟨Y, hb⟩
  have hY : h.choose = Y := Subtype.ext <| Label.eq_of_mem_regionBonds
    (Label.mem_largeComponents_rLabel.1 h.choose.2).1 (Label.mem_largeComponents_rLabel.1 Y.2).1
    (ρ.fieldBonds_subset_regionBonds h.choose_spec) (ρ.fieldBonds_subset_regionBonds hb)
  have key : ∀ (Y' : ℓ⁺.largeComponents) (hY' : Y' = Y)
      (h' : (b.1, b.2) ∈ ρ.fieldBonds P Y'.1), (φ Y').2 ⟨_, h'⟩ = (φ Y).2 ⟨b, hb⟩ := by
    rintro _ rfl _
    rfl
  exact (dite_eq_left h).trans (key _ hY _)

variable {hL ρ D} in
/-- On a bond without a new field of a component, the new field `V_n` is the old one. -/
theorem rRest_of_forall_notMem (φ : f.RFields P hL ρ) {b : Fin 4 × Site (C.cellNum n)}
    (hb : ∀ Y : ℓ⁺.largeComponents, b ∉ ρ.fieldBonds P Y.1) :
    D.rRest hL φ b.1 b.2 =
      f.rest (φ.join fun X hX ↦ D.base ⟨X, ρ.first_subset_largeComponents hX⟩) b.1 b.2 :=
  dite_eq_right (not_exists.2 hb)

variable {hL ρ D} in
/-- On a bond of a component `Y` of the new label without a new field of it, the new field `V_n` is
the old one. -/
theorem rRest_of_notMem_fieldBonds (φ : f.RFields P hL ρ) (Y : ℓ⁺.largeComponents)
    {b : Fin 4 × Site (C.cellNum n)} (hbY : b ∈ t.label.regionBonds Y.1)
    (hb : b ∉ ρ.fieldBonds P Y.1) :
    D.rRest hL φ b.1 b.2 =
      f.rest (φ.join fun X hX ↦ D.base ⟨X, ρ.first_subset_largeComponents hX⟩) b.1 b.2 :=
  rRest_of_forall_notMem φ fun Y' hb' ↦ hb (Label.eq_of_mem_regionBonds
    (Label.mem_largeComponents_rLabel.1 Y'.2).1 (Label.mem_largeComponents_rLabel.1 Y.2).1
    (ρ.fieldBonds_subset_regionBonds hb') hbY ▸ hb')

/-- **On the bonds of a component of the new label the new field `V_n` is a function of the fields
of the component** (Core, `def:density`(iv)). -/
theorem rRest_congr (Y : ℓ⁺.largeComponents) {φ φ' : f.RFields P hL ρ}
    (h : φ Y = φ' Y) {b : Fin 4 × Site (C.cellNum n)} (hbY : b ∈ t.label.regionBonds Y.1)
    (hb : b ∉ ℓ⁺.haarBonds) :
    D.rRest hL φ b.1 b.2 = D.rRest hL φ' b.1 b.2 := by
  obtain ⟨hY, hYf⟩ := Label.mem_largeComponents_rLabel.1 Y.2
  by_cases hbY' : b ∈ ρ.fieldBonds P Y.1
  · exact (rRest_of_mem φ Y hbY').trans ((congrFun (congrArg Prod.snd h) _).trans
      (rRest_of_mem φ' Y hbY').symm)
  rw [rRest_of_notMem_fieldBonds φ Y hbY hbY', rRest_of_notMem_fieldBonds φ' Y hbY hbY']
  have hk : φ.keptField Y.1 hY hYf = φ'.keptField Y.1 hY hYf := h
  refine RFields.rest_join_congr hY ?_ (mem_sdiff.2 ⟨hbY, fun hbh ↦
    hbY' (Label.RChoice.mem_fieldBonds_of_mem_haarBonds hY hbY hbh hb)⟩)
  rw [RFields.joinAt_of_notMem _ _ hY hYf, RFields.joinAt_of_notMem _ _ hY hYf, hk]

variable {hL ρ} in
/-- **The new field `V_n`** (Core, `def:density`(iv)): the identity on the Haar distributed bonds of
the new label, and `rRest` on the others. -/
def rBlock (y : f.RSpace P hL ρ) : GField G (C.cellNum n) :=
  GField.glue ℓ⁺.haarBonds y.1 (D.rRest hL y.2)

@[fun_prop]
theorem measurable_rBlock : Measurable (D.rBlock (hL := hL) (ρ := ρ)) :=
  (GField.measurable_glue _).comp (f := fun y : f.RSpace P hL ρ ↦ (y.1, D.rRest hL y.2))
    (measurable_fst.prodMk ((D.measurable_rRest hL ρ).comp measurable_snd))

/-! ### The old fields over a new field -/

/-- The coordinates of the integrals over the old fields of the first class. -/
abbrev RCoord : Type := ∀ X : ρ.first, (D.firstIntegral X.2).Coord

/-- The measure of the coordinates. -/
def coordMeasure : Measure (D.RCoord ρ) :=
  Measure.pi fun X ↦ (D.firstIntegral X.2).ν

instance : SigmaFinite (D.coordMeasure ρ) := by
  unfold coordMeasure
  infer_instance

variable {ρ} in
/-- The arguments of the integral over the old fields of `X ∈ 𝒳₁`: the field `V_n` on the bonds
of `X` off its box, and the coordinates. -/
def rArg (X : ρ.first) (V : GField G (C.cellNum n)) (β : D.RCoord ρ) :
    (t.label.offBoxBonds P X → G.carrier) × (D.firstIntegral X.2).Coord :=
  (GField.restrict (t.label.offBoxBonds P X) V, β X)

@[fun_prop]
theorem measurable_rArg (X : ρ.first) :
    Measurable fun p : GField G (C.cellNum n) × D.RCoord ρ ↦ D.rArg X p.1 p.2 :=
  ((GField.measurable_restrict _).comp measurable_fst).prodMk
    ((measurable_pi_apply X).comp measurable_snd)

variable {hL ρ} in
/-- **The field of `τ_t` over a field of the new term** and the coordinates of the integrals over
the first class: `V_n` on the old Haar distributed bonds is the new one, the kept components have
their fields, and the fields of `X ∈ 𝒳₁` are those which the coordinates give (Core,
`eq:preparatory-field`). -/
def oldPoint (y : f.RSpace P hL ρ) (β : D.RCoord ρ) : t.Field :=
  f.fibrePoint (y.2.join fun X hX ↦ (D.firstIntegral hX).point (D.rArg ⟨X, hX⟩ (D.rBlock y) β))
    (GField.restrict t.haarBonds (D.rBlock y))

variable {hL ρ} in
/-- **The field of `τ_t` at which the state of the new term is read**: that over the field of the
new term with the base values in the components of the first class. -/
def basePoint (y : f.RSpace P hL ρ) : t.Field :=
  f.fibrePoint (y.2.join fun X hX ↦ D.base ⟨X, ρ.first_subset_largeComponents hX⟩)
    (GField.restrict t.haarBonds (D.rBlock y))

@[fun_prop]
theorem measurable_oldPoint :
    Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.oldPoint p.1 p.2 := by
  have hV : Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦ D.rBlock p.1 := by fun_prop
  refine f.split.symm.measurable.comp (((GField.measurable_restrict _).comp hV).prodMk
    ((measurable_snd.comp measurable_fst).rFields_join fun X hX ↦ ?_))
  exact (D.firstIntegral hX).measurable_point.comp
    ((D.measurable_rArg ρ ⟨X, hX⟩).comp (hV.prodMk measurable_snd))

@[fun_prop]
theorem measurable_basePoint : Measurable (D.basePoint (hL := hL) (ρ := ρ)) :=
  f.split.symm.measurable.comp (((GField.measurable_restrict _).comp
    (D.measurable_rBlock hL ρ)).prodMk (measurable_snd.rFields_join fun _ _ ↦ measurable_const))

variable {ρ} in
/-- **The density of the integrals over the first class**, the product of the Jacobians
(`eq:stage-jacobian`), at the field `V_n` and the coordinates. -/
def density (V : GField G (C.cellNum n)) (β : D.RCoord ρ) : ℝ≥0 :=
  ∏ X : ρ.first, (D.firstIntegral X.2).dens (D.rArg X V β)

@[fun_prop]
theorem measurable_density :
    Measurable fun p : GField G (C.cellNum n) × D.RCoord ρ ↦ D.density p.1 p.2 :=
  Finset.measurable_fun_prod _ fun X _ ↦
    (D.firstIntegral X.2).measurable_dens.comp (D.measurable_rArg ρ X)

/-- The density of the integrals over the first class is a measurable function of the field of the
new term and of the coordinates. -/
theorem measurable_density_rBlock : Measurable fun p : f.RSpace P hL ρ × D.RCoord ρ ↦
    D.density (D.rBlock p.1) p.2 := by fun_prop

variable {ρ} in
/-- **The total mass of the integrals over the first class** is the product of their masses. -/
theorem lintegral_density (V : GField G (C.cellNum n)) :
    ∫⁻ β, D.density V β ∂D.coordMeasure ρ = ∏ X : ρ.first,
      (D.firstIntegral X.2).mass (GField.restrict (t.label.offBoxBonds P X) V) := by
  simp only [density, ENNReal.ofNNReal_finsetProd]
  exact lintegral_fintype_prod_eq_prod (μ := fun X : ρ.first ↦ (D.firstIntegral X.2).ν)
    (f := fun X β ↦
      ((D.firstIntegral X.2).dens (GField.restrict (t.label.offBoxBonds P X) V, β) : ℝ≥0∞))
    fun X ↦ measurable_coe_nnreal_ennreal.comp
      ((D.firstIntegral X.2).measurable_dens.comp measurable_prodMk_left)

variable {hL ρ} in
/-- **The old field `V_n` over a field of the new term**, for any values `ψ` of the old fields of
the first class: off the boxes of the treated components it is the new one, on the slabs of the
first class if `ψ` is over it there. -/
theorem toBlock_fibrePoint_join_eq (y : f.RSpace P hL ρ) (ψ : ∀ X ∈ ρ.first, f.Φ X)
    {b : Fin 4 × Site (C.cellNum n)} (hb : ∀ X ∈ ρ.treated, b ∉ t.label.treatedBoxBonds P X)
    (hψ : ∀ X ∈ ρ.first, b ∈ t.label.slabBonds P X →
      f.rest (y.2.join ψ) b.1 b.2 = D.rBlock y b.1 b.2) :
    t.toBlock (f.fibrePoint (y.2.join ψ) (GField.restrict t.haarBonds (D.rBlock y))) b.1 b.2 =
      D.rBlock y b.1 b.2 := by
  rw [toBlock_fibrePoint]
  by_cases hbh : b ∈ t.haarBonds
  · rw [GField.glue_of_mem hbh]
    rfl
  rw [GField.glue_of_notMem hbh]
  obtain ⟨X, hX, hbX⟩ := Label.exists_mem_largeComponents_of_notMem_haarBonds hbh
  by_cases hXf : X ∈ ρ.first
  · exact hψ X hXf (Label.mem_slabBonds.2
      ⟨Label.mem_offBoxBonds.2 ⟨hbX, hb X (ρ.first_subset hXf)⟩, hbh⟩)
  · have hbn : b ∉ ℓ⁺.haarBonds := fun h ↦ by
      obtain ⟨h, h'⟩ := (Label.mem_haarBonds_rLabel ρ _).1 h
      obtain ⟨X', hX', hbX'⟩ := h.resolve_left hbh
      obtain rfl := Label.eq_of_mem_regionBonds hX (ρ.treated_subset hX') hbX hbX'
      exact h' X (mem_sdiff.2 ⟨hX', hXf⟩) hbX
    have hbf : ∀ Y : ℓ⁺.largeComponents, b ∉ ρ.fieldBonds P Y.1 := fun Y h ↦ by
      obtain ⟨hY, hbY, hbs⟩ := Label.RChoice.mem_fieldBonds.1 h
      exact hbs (Label.mem_slabBonds.2 ⟨Label.mem_offBoxBonds.2 ⟨hbY, hb _ hY⟩, hbh⟩)
    refine Eq.trans ?_ ((GField.glue_of_notMem hbn).trans (rRest_of_forall_notMem _ hbf)).symm
    refine RFields.rest_join_congr hX ?_ (mem_sdiff.2 ⟨hbX, hbh⟩)
    rw [RFields.joinAt_of_notMem _ _ hX hXf, RFields.joinAt_of_notMem _ _ hX hXf]

variable {hL ρ} in
/-- **Off the boxes of the treated components the old field `V_n` is the new one**, wherever the
densities of the integrals do not vanish (Core, `def:box-weight`(iv), `eq:preparatory-field`), if
the old fields of the first class lie over `V_n` there (`ComponentIntegral.IsOverSlab`). -/
theorem toBlock_oldPoint_eq (hD : ∀ X : ρ.first, (D.firstIntegral X.2).IsOverSlab)
    (y : f.RSpace P hL ρ) (β : D.RCoord ρ) (hβ : D.density (D.rBlock y) β ≠ 0)
    {b : Fin 4 × Site (C.cellNum n)} (hb : ∀ X ∈ ρ.treated, b ∉ t.label.treatedBoxBonds P X) :
    t.toBlock (D.oldPoint y β) b.1 b.2 = D.rBlock y b.1 b.2 :=
  D.toBlock_fibrePoint_join_eq y _ hb fun X hXf hbs ↦
    hD ⟨X, hXf⟩ _ (Finset.prod_ne_zero_iff.1 hβ ⟨X, hXf⟩ (mem_univ _)) _
      (RFields.joinAt_of_mem _ _ (ρ.first_subset_largeComponents hXf) hXf) b hbs

variable {hL ρ} in
/-- **On the bonds which meet no treated component the old field `V_n` is the new one**, at the
field at which the state is read. -/
theorem toBlock_basePoint_eq (y : f.RSpace P hL ρ) {b : Fin 4 × Site (C.cellNum n)}
    (hb : ∀ X ∈ ρ.treated, b ∉ t.label.regionBonds X)
    (hb' : ∀ X ∈ ρ.treated, b ∉ t.label.treatedBoxBonds P X) :
    t.toBlock (D.basePoint y) b.1 b.2 = D.rBlock y b.1 b.2 :=
  D.toBlock_fibrePoint_join_eq y _ hb' fun X hXf hbs ↦ absurd
    (Label.mem_offBoxBonds.1 (Label.slabBonds_subset_offBoxBonds hbs)).1 (hb X (ρ.first_subset hXf))

end ROperationData

end DensityTerm.ComponentForm

end WilsonLoop

end CoreLean
