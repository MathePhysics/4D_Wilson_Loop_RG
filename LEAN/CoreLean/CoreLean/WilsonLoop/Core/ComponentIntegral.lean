module

public import CoreLean.WilsonLoop.Core.OperationFactorsTerm
public import CoreLean.WilsonLoop.Core.RLabelComponents
public import CoreLean.WilsonLoop.Core.TermFibre

/-!
# The integral over the old fields of a small and old component

The operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:r-operation`)
integrates the old fields of a component `X` of the first class out, *the field `V_n` on the bonds
of `X` being fixed*: in the new label `X` belongs to the region of small fields, and `V_n` on its
bonds is a Haar distributed field.  In the old label the field `V_n` on the slab of `X`
(`Label.slabBonds`) is a function of the old fields of `X`, an average of the fields of lower
scales.  So the integral needs coordinates of the old fields of `X` of which `V_n` on the slab is
one: the coordinates of the stages, `lem:stage-coordinates`, with the Jacobian of
`eq:stage-jacobian`.  The Core writes `𝐓'_n(X)` for the resulting integral (`thm:r-operation`(v)).

This file records that integral as data (`DensityTerm.ComponentForm.ComponentIntegral`), and, apart
from it, what is proved about it (`ComponentIntegral.IsChangeOfVariables`,
`DensityTerm.ComponentForm.ROperationData.IsConstruction`), so that one existence statement is
owed: that the terms of the construction have such integrals.

## Main definitions

* `DensityTerm.ComponentForm.ComponentIntegral`: coordinates `β` of the old fields of `X` with a
  fixed measure, the old fields as a function of the field `W` on the bonds of `X` off its box and
  of `β`, and a density.  The integral is
  `(𝐓'_n(X) F)(W) = ∫ F(φ_X(W, β)) J(W, β) dν(β)`.
* `DensityTerm.ComponentForm.ROperationData`: such an integral for every component of `Z_n`, what
  the operation takes besides the component form of a term.
* `DensityTerm.ComponentForm.ComponentIntegral.IsChangeOfVariables`: the integral is a change of
  variables of the measure of the old fields on a set `S` (`eq:stage-jacobian`).
* `DensityTerm.ComponentForm.ROperationData.IsConstruction`: the properties of the integrals of a
  term of the construction.

## Implementation notes

* **Densities, not disintegrations.**  A disintegration of `τ_X` over the field `V_n` on the slab
  is fixed almost everywhere only.  Here the measure `ν` of the coordinates does not depend on `W`,
  and `W` enters the integral through functions, as in `eq:stage-jacobian`.  So continuity in `W`,
  which the value of a carried factor at one field needs, can be stated as a property of the same
  data.
* **What the integral reads.**  The coordinates depend on the field `V_n` on *all* the bonds of `X`
  off its box, not only on the slab: the reference field of a stage is formed with the minimiser on
  the support `X`, whose data on the layer `n` contain the old Haar field near `X`.  That the
  integral reads the field off the box, and near `X` only, is built into the type of `W`.
* **The coordinates are not pinned.**  The Core takes the integrals in the coordinates of the
  stages.  `ROperationData.IsConstruction` characterises them by their properties and does not ask
  for these coordinates: other coordinates with the same properties qualify, among them, it appears,
  the old fields of `X` themselves.  The integrals of `𝐑ϱ` do not depend on the choice
  (`Density.sameComplexIntegrals_term_rCoreMeanOn`, `lem:r-integrals`).
* **The carrier `S`.**  The coordinates exist only where the tests of the stages do not vanish
  (`lem:stage-coordinates`(ii)), so the change of variables holds on a set `S` which contains the
  fields at which `Π^Θ_X` and the integrand of the term do not vanish.  The integrand is part of the
  condition because the outer variables `A'_j` of the steps have the Lebesgue measure, which is not
  finite: the total mass of `J ν` is bounded only on the domain of the steps, outside of which the
  integrand vanishes.
* **`mass_ne_zero`** (tentative): the Core does not state it.  It says that the integral of the
  function `J ≥ 0` does not vanish at almost every field `V_n` at which the new test function does
  not vanish.  What `def:density`(iv) of the new term asks, "almost every field at which
  `χ_n(Ω_n) ≠ 0` has a history", is that at almost every such field the old history set has
  positive mass.  This clause gives it for every old term with this property, and is necessary for
  it at almost every field of the new term: where the new test function does not vanish, the old one
  does not at any old field over `V_n`, almost every such old field is then in the old history set,
  and the mass of the integral is their measure.  The clause asks more than that: at almost every
  field `W` near `X`, for every field `V_n` of the torus which is `W` there.  Only `def:density`(iv)
  needs it; the exponentiation `eq:r-exponentiation` of the new term does not.  The carrier `S`
  plays no part in this, since neither the history set nor the test function reads the integrand or
  `Π^Θ_X`.
  The expected proof of the clause: at such a `V_n` the averages of the minimiser `U_n(V_n)` are
  old fields over `V_n` at which every test of the stages is satisfied with room (`lem:old-tests`),
  and so are the fields near them.

## References

* Core, `lem:stage-coordinates`, `eq:stage-jacobian`, `def:r-operation`, `thm:r-operation`(v),
  `def:density`(iv), `lem:old-tests`.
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

/-- **The old fields near a component** `X`: the Haar distributed field on the bonds which meet `X`
and have no end in its box (for a small and old component no Haar distributed bond has one,
`Label.IsSmallOld.disjoint_treatedBoxBonds_haarBonds`), and the fields of `X`. -/
abbrev NearFields (X : Finset (C.pi n t.label.ord_le).Idx) : Type :=
  (t.label.nearHaarBonds P X → G.carrier) × f.Φ X

/-- The old fields near a component as a function of the fields of the term. -/
def nearFields (X : t.label.largeComponents) (x : t.Field) : f.NearFields P X :=
  (fun b ↦ (f.split x).1 ⟨b, (mem_inter.1 b.2).2⟩, (f.split x).2 X)

@[fun_prop]
theorem measurable_nearFields (X : t.label.largeComponents) : Measurable (f.nearFields P X) :=
  (measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply _).comp
    (measurable_fst.comp f.split.measurable)).prodMk
      ((measurable_pi_apply X).comp (measurable_snd.comp f.split.measurable))

/-- **The integral `𝐓'_n(X)` over the old fields of a component** `X` (Core, `thm:r-operation`(v),
`lem:stage-coordinates`), as data: coordinates `β` with a σ-finite measure `ν`, the old fields of
`X` as a function `point (W, β)` of the field `W` on the bonds of `X` off its box and of `β`, and a
density `dens (W, β)`, the Jacobian on the domain of the coordinates and `0` off it.  What makes it
the integral of the Core is `ComponentIntegral.IsChangeOfVariables`, with
`ComponentIntegral.IsOverSlab`. -/
structure ComponentIntegral (X : t.label.largeComponents) where
  /-- The coordinates of the old fields of `X`. -/
  Coord : Type
  [measurableSpace : MeasurableSpace Coord]
  /-- The measure of the coordinates; it does not depend on the field `V_n`. -/
  ν : Measure Coord
  [sigmaFinite : SigmaFinite ν]
  /-- The old fields of `X` at the field `W` on its bonds off the box and the coordinates `β`. -/
  point : (t.label.offBoxBonds P X → G.carrier) × Coord → f.Φ X
  measurable_point : Measurable point
  /-- The density of the integral: the Jacobian, and `0` off the domain of the coordinates. -/
  dens : (t.label.offBoxBonds P X → G.carrier) × Coord → ℝ≥0
  measurable_dens : Measurable dens

attribute [instance] ComponentIntegral.measurableSpace ComponentIntegral.sigmaFinite

attribute [fun_prop] ComponentIntegral.measurable_point ComponentIntegral.measurable_dens

/-- **What the operation takes besides the component form of a term**: the integrals over the old
fields of its components.  It is data only; what is proved about it for the terms of the
construction is `ROperationData.IsConstruction`. -/
structure ROperationData where
  /-- The integral over the old fields of the component `X`. -/
  integral : ∀ X : t.label.largeComponents, f.ComponentIntegral P X
  /-- Values of the old fields.  Those of the first class are the values at which the parts of the
  state which the new label does not read are evaluated. -/
  base : f.Fields

/-- The integral `0`, without coordinates. -/
instance (X : t.label.largeComponents) : Inhabited (f.ComponentIntegral P X) where
  default :=
    { Coord := Empty
      ν := 0
      point := fun p ↦ p.2.elim
      measurable_point := measurable_of_empty _
      dens := fun p ↦ p.2.elim
      measurable_dens := measurable_of_empty _ }

open Classical in
/-- **The data of the operation from integrals at the small and old components**: the operation
integrates over the old fields of these components only, so the integral at the others is `0`. -/
def ROperationData.ofSmallOld (K : ∀ X : t.label.largeComponents,
    t.label.IsSmallOld P.toOperationParams X → f.ComponentIntegral P X) (base : f.Fields) :
    f.ROperationData P where
  integral X := if h : t.label.IsSmallOld P.toOperationParams X then K X h else default
  base := base

variable {f P} in
theorem ROperationData.integral_ofSmallOld {K : ∀ X : t.label.largeComponents,
    t.label.IsSmallOld P.toOperationParams X → f.ComponentIntegral P X} {base : f.Fields}
    {X : t.label.largeComponents} (h : t.label.IsSmallOld P.toOperationParams X) :
    (ROperationData.ofSmallOld f P K base).integral X = K X h :=
  dite_eq_left h

namespace ComponentIntegral

variable {f P} {X : t.label.largeComponents} (K : f.ComponentIntegral P X)

/-- The mass of the integral at the field `W` on the bonds off the box: `∫ J(W, β) dν(β)`. -/
def mass (W : t.label.offBoxBonds P X → G.carrier) : ℝ≥0∞ :=
  ∫⁻ β, K.dens (W, β) ∂K.ν

theorem measurable_mass : Measurable K.mass :=
  (measurable_coe_nnreal_ennreal.comp K.measurable_dens).lintegral_prod_right'

/-- **The old fields near a component**, as a function of the field on the bonds of `X` off its box
and of the coordinates: the old Haar field near `X` and the old fields of `X`. -/
def oldFields (p : (t.label.offBoxBonds P X → G.carrier) × K.Coord) :
    f.NearFields P X :=
  (fun b ↦ p.1 ⟨b, (mem_inter.1 b.2).1⟩, K.point p)

@[fun_prop]
theorem measurable_oldFields : Measurable K.oldFields :=
  (measurable_pi_iff.2 fun _ ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
    K.measurable_point

/-- **The old fields lie over the field `V_n` on the slab** (Core, `eq:preparatory-field`): where
the density does not vanish, the old field `V_n` on the slab of `X`, a function of the old fields of
`X`, is the argument `W` of the integral. -/
def IsOverSlab : Prop :=
  ∀ p, K.dens p ≠ 0 → ∀ φ : f.Fields, φ X = K.point p →
    ∀ b (hb : b ∈ t.label.slabBonds P X),
      f.rest φ b.1 b.2 = p.1 ⟨b, Label.slabBonds_subset_offBoxBonds hb⟩

/-- **The integral is a change of variables on the set `S`** (Core, `lem:stage-coordinates`(iii),
`eq:stage-jacobian`): the measure `J(W, β) dW dν(β)`, `dW` the Haar measure of the field on the
bonds of `X` off its box, is carried by `(W, β) ↦ (W, φ_X(W, β))` to the Haar measure of the old
Haar field near `X` times `τ_X`, restricted to `S`. -/
structure IsChangeOfVariables (S : Set (f.NearFields P X)) : Prop where
  measurableSet : MeasurableSet S
  map_oldFields : (((Measure.pi fun _ ↦ haar G).prod K.ν).withDensity
    fun p ↦ (K.dens p : ℝ≥0∞)).map K.oldFields =
      ((Measure.pi fun _ ↦ haar G).prod (f.τ X)).restrict S

end ComponentIntegral

end DensityTerm.ComponentForm

namespace CoreTerm

open DensityTerm.ComponentForm

variable {t : CoreTerm C G n} {f : t.ComponentForm} {P : ROperationParams}

/-- **The properties of the integrals of a term of the construction** (Core,
`lem:stage-coordinates`, `thm:r-operation`(v)), for every small and old component `X` in the set `S`
of the components on which the operation acts: the integral is a change of variables on a set which
carries the integrand of the term times `Π^Θ_X`; the old fields which it gives lie over the field
`V_n` on the slab; its masses are bounded; and it does not vanish where the test function of a new
label in which `X` is of the first class does not.  These properties do not pin the coordinates,
which in the Core are those of the stages (implementation notes).  Here `𝔫` are the numbers of the
stages of the operation at the order `n` (the tests, thresholds and couplings which `Π^Θ_X` and the
test functions read), and `s` is the number of the critical sets with which the backgrounds
`V^r_Λ` of the boxes in `Π^Θ_X` are formed (`def:box-background`(iii), `c₉ M^{-10}` in the Core;
`DensityConstants.boxSmallness`). -/
structure _root_.CoreLean.WilsonLoop.DensityTerm.ComponentForm.ROperationData.IsConstruction
    [NeZero N] (D : f.ROperationData P) (S : Finset (Finset (C.pi n t.label.ord_le).Idx))
    (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G) (s : ℝ) : Prop where
  /-- `eq:stage-jacobian`, on a set which carries the integrand times `Π^Θ_X`.  The fields near `X`
  at which `Π^Θ_X` does not vanish are such a set
  (`CoreTerm.exists_measurableSet_operationGaugeFactor_ne_zero`,
  `Core/OperationFactorLocality.lean`). -/
  exists_isChangeOfVariables : ∀ X : t.label.largeComponents, X.1 ∈ S →
    t.label.IsSmallOld P.toOperationParams X →
      ∃ A, (D.integral X).IsChangeOfVariables A ∧ ∀ x, t.integrand x ≠ 0 →
        ∀ R, t.operationGaugeFactor P hL 𝔫 X R s x ≠ 0 → f.nearFields P X x ∈ A
  /-- `eq:preparatory-field` on the slab: the old fields which the integral gives lie over the field
  `V_n`. -/
  isOverSlab : ∀ X : t.label.largeComponents, X.1 ∈ S →
    t.label.IsSmallOld P.toOperationParams X → (D.integral X).IsOverSlab
  /-- The masses `∫ J(W, β) dν(β)` are bounded.  The bound may depend on the term and on the
  parameters: it gives the convergence of the integrals, not the bounds of
  `thm:r-operation`(vi), which are uniform. -/
  exists_mass_le : ∀ X : t.label.largeComponents, X.1 ∈ S →
    t.label.IsSmallOld P.toOperationParams X → ∃ m : ℝ≥0, ∀ W, (D.integral X).mass W ≤ m
  /-- Where the new test function does not vanish, neither does the mass, for almost every field
  near `X`: the old fields over it, almost all of which have a history, have positive measure
  (`def:density`(iv)); see the implementation notes for what of it is necessary. -/
  mass_ne_zero : ∀ (ρ : t.label.RChoice), ρ.TreatsSmallOld P.toOperationParams → ρ.treated ⊆ S →
    ∀ X : t.label.largeComponents, X.1 ∈ ρ.first →
      ∀ᵐ W ∂(Measure.pi fun _ : t.label.offBoxBonds P X ↦ haar G), ∀ V : GField G (C.cellNum n),
        GField.restrict (t.label.offBoxBonds P X) V = W →
          𝔫.toHistoryTests.labelTest (t.label.rLabel ρ (C.lt_L_mul_R_of_le_L hL n)) V ≠ 0 →
            (D.integral X).mass W ≠ 0

end CoreTerm

end WilsonLoop

end CoreLean
