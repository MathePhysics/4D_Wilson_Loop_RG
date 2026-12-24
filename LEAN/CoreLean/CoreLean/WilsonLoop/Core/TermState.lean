module

public import CoreLean.WilsonLoop.Core.EffectiveTerms
public import CoreLean.WilsonLoop.Core.Variational

@[expose] public section

/-!
# The state of a term of a density — data, background, fluctuation, pending and boundary fields

A term of a density of the order `n` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:density`, `eq:density`) carries at each of its fields the objects which its effective action
and the operations read: the data of its label (the fields `V_j` of the layers), the background
`U_n` on the set `W⁺`, the fluctuation fields, the pending variables of its relic regions, and the
boundary fields `h_i` (`def:other-terms`(ii), `def:boundary-field`).  The step and the operation
(`def:step-operation`, `def:r-operation`; [WL] `eq:history-factor`) multiply the function under the
operation by factors read off these objects and integrate against them.  This file bundles them
into one structure, `TermState`, with the product σ-algebra, so that a term carries one map
`state : Field → TermState …` and one measurability field (`CoreLean.WilsonLoop.CoreTerm`), and a
factor read off the state is measurable by composition.

## Main definitions

* `CoreLean.WilsonLoop.TermState G S W P`: the data, the background on `W`, the fluctuation
  fields, the pending variables (of the type `P`) and the boundary fields.
* `TermState.backgroundField`, `TermState.backgroundConfig`: the background on the torus, `U_n` on
  `W` continued by the datum `V₀` of the layer `0`.
* `TermState.measurableEquivProd`: the measurable equivalence with the product of the five spaces,
  through which the measurable space of the states is defined.

## Main statements

* `TermState.measurable_data`, …, `TermState.measurable_boundaryField`: the projections are
  measurable; `Measurable.termStateMk`: a map into the states is measurable if its five components
  are (both `fun_prop` lemmas).
* `TermState.measurable_backgroundField`, `TermState.measurable_backgroundConfig`: the background
  on the torus is a measurable function of the state.

## Implementation notes

The measurable space is the comap of the product σ-algebra under the map to the product of the
components (`TermState.toProd`), the Mathlib pattern for the measurable space of a structure
(as for `Subtype` or `ULift`); `TermState.measurableEquivProd` makes the two spaces measurably
equivalent.  The data, the background and the fields are countable products of second countable
Borel spaces, and the pending variables carry any measurable space.
-/

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

/-- **The state of a term at a field** (Core, `def:density`; the data which `def:step-operation`
and `def:r-operation` read): the data `V_j` of the label on the layers, the background `U_n` on the
set of sites `W` (the set `W⁺` of the label), the fluctuation fields of the label, the pending
variables of its relic regions (of the type `P`), and the boundary fields `h_i` at the background
(`def:other-terms`(ii)). -/
@[ext]
structure TermState (G : GaugeGroup N) (S : Scales) (W : Finset (Site S.size)) (P : Type*) where
  /-- The data of the label: the fields `V_j` on the layers. -/
  data : Data G S
  /-- The background `U_n` on `W`. -/
  background : SupportField G W
  /-- The fluctuation fields of the label. -/
  fluct : ScaleForms N S.size
  /-- The pending variables of the relic regions. -/
  pending : P
  /-- The boundary fields `h_i` of the background. -/
  boundaryField : ScaleForms N S.size

namespace TermState

variable {G : GaugeGroup N} {S : Scales} {W : Finset (Site S.size)} {P : Type*}

/-- The background on the torus, as a gauge field: `U_n` on `W`, continued by the datum `V₀` of
the layer `0` (`Data.background`). -/
def backgroundField (s : TermState G S W P) : GField G S.size :=
  s.background.extend s.data.background

/-- The background on the torus: `U_n` on `W`, continued by the datum `V₀` of the layer `0`. -/
def backgroundConfig (s : TermState G S W P) : Config N S.size :=
  s.backgroundField.toConfig

/-- The background of a state is a gauge field with values in `G`. -/
theorem isGField_backgroundConfig (s : TermState G S W P) :
    LatticeKappa.IsGField G s.backgroundConfig :=
  GField.isGField_toConfig _

/-! ### The measurable space of the states -/

variable (G S W P) in
/-- The product of the spaces of the five components of a state. -/
abbrev Components :=
  Data G S × SupportField G W × ScaleForms N S.size × P × ScaleForms N S.size

/-- A state as the tuple of its five components. -/
def toProd (s : TermState G S W P) : Components G S W P :=
  (s.data, s.background, s.fluct, s.pending, s.boundaryField)

/-- The state with the five components of a tuple. -/
def ofProd (p : Components G S W P) : TermState G S W P :=
  ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2⟩

variable (G S W P) in
/-- The states are the tuples of their five components. -/
@[simps]
def equivProd : TermState G S W P ≃ Components G S W P where
  toFun := toProd
  invFun := ofProd
  left_inv _ := rfl
  right_inv _ := rfl

variable [MeasurableSpace P]

/-- The measurable space of the states: the product σ-algebra of the five components, pulled back
by `TermState.toProd`. -/
instance instMeasurableSpace : MeasurableSpace (TermState G S W P) :=
  MeasurableSpace.comap toProd inferInstance

/-- The map to the tuple of the components is measurable. -/
theorem measurable_toProd : Measurable (toProd : TermState G S W P → Components G S W P) :=
  comap_measurable _

/-- A map into the states is measurable iff its tuple of components is. -/
theorem measurable_iff {α : Type*} [MeasurableSpace α] {f : α → TermState G S W P} :
    Measurable f ↔ Measurable fun a ↦ (f a).toProd :=
  measurable_comap_iff

/-- The state with the components of a tuple is a measurable function of the tuple. -/
theorem measurable_ofProd : Measurable (ofProd : Components G S W P → TermState G S W P) :=
  measurable_iff.2 measurable_id

variable (G S W P) in
/-- **The states are measurably the tuples of their five components.** -/
@[simps! apply symm_apply]
def measurableEquivProd : TermState G S W P ≃ᵐ Components G S W P where
  toEquiv := equivProd G S W P
  measurable_toFun := measurable_toProd
  measurable_invFun := measurable_ofProd

/-- The data of a state are a measurable function of the state. -/
@[fun_prop]
theorem measurable_data : Measurable (data : TermState G S W P → Data G S) :=
  measurable_fst.comp measurable_toProd

/-- The background on `W` is a measurable function of the state. -/
@[fun_prop]
theorem measurable_background :
    Measurable (background : TermState G S W P → SupportField G W) :=
  measurable_fst.comp (measurable_snd.comp measurable_toProd)

/-- The fluctuation fields are a measurable function of the state. -/
@[fun_prop]
theorem measurable_fluct : Measurable (fluct : TermState G S W P → ScaleForms N S.size) :=
  measurable_fst.comp (measurable_snd.comp (measurable_snd.comp measurable_toProd))

/-- The pending variables are a measurable function of the state. -/
@[fun_prop]
theorem measurable_pending : Measurable (pending : TermState G S W P → P) :=
  measurable_fst.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_toProd)))

/-- The boundary fields are a measurable function of the state. -/
@[fun_prop]
theorem measurable_boundaryField :
    Measurable (boundaryField : TermState G S W P → ScaleForms N S.size) :=
  measurable_snd.comp
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp measurable_toProd)))

/-- The background on the torus is a measurable function of the state. -/
@[fun_prop]
theorem measurable_backgroundField :
    Measurable (backgroundField : TermState G S W P → GField G S.size) :=
  (GField.measurable_glue _).comp
    (measurable_background.prodMk (Data.continuous_background.measurable.comp measurable_data))

/-- The background configuration on the torus is a measurable function of the state. -/
@[fun_prop]
theorem measurable_backgroundConfig :
    Measurable (backgroundConfig : TermState G S W P → Config N S.size) :=
  GField.continuous_toConfig.measurable.comp measurable_backgroundField

end TermState

variable {G : GaugeGroup N} {S : Scales} {W : Finset (Site S.size)} {P : Type*} [MeasurableSpace P]
  {α : Type*} [MeasurableSpace α]

/-- **A map into the states is measurable if its five components are.** -/
@[fun_prop]
theorem _root_.Measurable.termStateMk {d : α → Data G S} {b : α → SupportField G W}
    {F : α → ScaleForms N S.size} {p : α → P} {h : α → ScaleForms N S.size} (hd : Measurable d)
    (hb : Measurable b) (hF : Measurable F) (hp : Measurable p) (hh : Measurable h) :
    Measurable fun a ↦ TermState.mk (d a) (b a) (F a) (p a) (h a) :=
  TermState.measurable_iff.2 (hd.prodMk (hb.prodMk (hF.prodMk (hp.prodMk hh))))

end WilsonLoop

end CoreLean
