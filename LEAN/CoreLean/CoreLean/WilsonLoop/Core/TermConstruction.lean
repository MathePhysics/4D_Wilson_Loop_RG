module

public import CoreLean.WilsonLoop.Core.Density

/-!
# Building terms of a density — from the components of the state, and by changing the integrand

The step and the operation `𝐑` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-operation`, `def:r-operation`, `thm:step-density`) build new terms of densities: they
form the state of a new term from measurable maps of its fields, and they multiply the function
under the operation of a term by factors read off its state (the factor `F_{n+1}` of
`thm:step-density`; [WL] `eq:history-factor`).  This file gives the constructors of
`CoreLean.WilsonLoop.CoreTerm` for these two moves, with their API, and the unfolding lemmas of the
components of the state.

## Main definitions

* `CoreLean.WilsonLoop.CoreTerm.ofComponents`: the term with a given labelled term, action and
  measurable components of the state.
* `CoreLean.WilsonLoop.CoreTerm.withIntegrand`, `CoreLean.WilsonLoop.CoreTerm.mulIntegrand`: the
  term with its integrand replaced by, or multiplied by, a measurable function of its fields, its
  other data kept; on the underlying expansion terms they are `ExpansionTerm.withIntegrand` and
  `ExpansionTerm.mulIntegrand`.

## Main statements

* `CoreTerm.data_apply`, …: the components of the state, unfolded.
* `CoreTerm.mulIntegrand_one`, `CoreTerm.mulIntegrand_mulIntegrand`,
  `CoreTerm.isPositive_mulIntegrand`: multiplying by `1`, by two factors in turn, and by a
  nonnegative factor.
-/

@[expose] public section

open MeasureTheory

open scoped ComplexOrder NNReal

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {n : ℕ}

namespace CoreTerm

variable (t : CoreTerm C G n)

/-! ### The components of the state -/

/-- The data at a field are the data of the state. -/
theorem data_apply (x : t.Field) : t.data x = (t.state x).data :=
  rfl

/-- The background at a field is the background of the state. -/
theorem background_apply (x : t.Field) : t.background x = (t.state x).background :=
  rfl

/-- The fluctuation fields at a field are those of the state. -/
theorem fluct_apply (x : t.Field) : t.fluct x = (t.state x).fluct :=
  rfl

/-- The pending variables at a field are those of the state. -/
theorem pending_apply (x : t.Field) : t.pending x = (t.state x).pending :=
  rfl

/-- The boundary fields at a field are those of the state. -/
theorem boundaryField_apply (x : t.Field) : t.boundaryField x = (t.state x).boundaryField :=
  rfl

/-! ### A term from the components of its state -/

/-- **The term with the given components of its state**: the labelled term `T`, the type of the
pending variables with its σ-algebra, the action, the data, the background on `W⁺`, the fluctuation
fields, the pending variables and the boundary fields as measurable functions of the fields, the
formation of the label, a measurable history set and a measurable weight.  The state is measurable
by `Measurable.termStateMk`. -/
@[simps -fullyApplied toDensityTerm action state formation history weight]
def ofComponents (T : DensityTerm C G n) (P : Type) [MeasurableSpace P]
    (action : TermAction N C P) (data : T.Field → Data G C.toScales)
    (background : T.Field → SupportField G T.label.supportPlus)
    (fluct : T.Field → ScaleForms N C.size) (pending : T.Field → P)
    (boundaryField : T.Field → ScaleForms N C.size) (hdata : Measurable data)
    (hbackground : Measurable background) (hfluct : Measurable fluct)
    (hpending : Measurable pending) (hboundaryField : Measurable boundaryField)
    (formation : T.label.Formation) (history : Set T.Field) (hhistory : MeasurableSet history)
    (weight : T.Field → ℝ≥0) (hweight : Measurable weight) :
    CoreTerm C G n where
  toDensityTerm := T
  Pending := P
  action := action
  state x := ⟨data x, background x, fluct x, pending x, boundaryField x⟩
  measurable_state := hdata.termStateMk hbackground hfluct hpending hboundaryField
  formation := formation
  history := history
  measurableSet_history := hhistory
  weight := weight
  measurable_weight := hweight

section ofComponents

/-! The components of the state of `ofComponents` are the given maps. -/

variable (T : DensityTerm C G n) (P : Type) [MeasurableSpace P] (action : TermAction N C P)
  (data : T.Field → Data G C.toScales) (background : T.Field → SupportField G T.label.supportPlus)
  (fluct : T.Field → ScaleForms N C.size) (pending : T.Field → P)
  (boundaryField : T.Field → ScaleForms N C.size) (hdata : Measurable data)
  (hbackground : Measurable background) (hfluct : Measurable fluct)
  (hpending : Measurable pending) (hboundaryField : Measurable boundaryField)
  (formation : T.label.Formation) (history : Set T.Field) (hhistory : MeasurableSet history)
  (weight : T.Field → ℝ≥0) (hweight : Measurable weight)

@[simp]
theorem data_ofComponents :
    (ofComponents T P action data background fluct pending boundaryField hdata hbackground hfluct
      hpending hboundaryField formation history hhistory weight
      hweight).data = data :=
  rfl

@[simp]
theorem background_ofComponents :
    (ofComponents T P action data background fluct pending boundaryField hdata hbackground hfluct
      hpending hboundaryField formation history hhistory weight
      hweight).background = background :=
  rfl

@[simp]
theorem fluct_ofComponents :
    (ofComponents T P action data background fluct pending boundaryField hdata hbackground hfluct
      hpending hboundaryField formation history hhistory weight
      hweight).fluct = fluct :=
  rfl

@[simp]
theorem pending_ofComponents :
    (ofComponents T P action data background fluct pending boundaryField hdata hbackground hfluct
      hpending hboundaryField formation history hhistory weight
      hweight).pending = pending :=
  rfl

@[simp]
theorem boundaryField_ofComponents :
    (ofComponents T P action data background fluct pending boundaryField hdata hbackground hfluct
      hpending hboundaryField formation history hhistory weight
      hweight).boundaryField = boundaryField :=
  rfl

end ofComponents

/-! ### Replacing and multiplying the integrand -/

/-- The term with the integrand replaced by a measurable function `F` of its fields, and all its
other data kept: on the underlying expansion term, `ExpansionTerm.withIntegrand`. -/
def withIntegrand (F : t.Field → ℂ) (hF : Measurable F) : CoreTerm C G n :=
  { t with toExpansionTerm := t.toExpansionTerm.withIntegrand F hF }

@[simp]
theorem toExpansionTerm_withIntegrand (F : t.Field → ℂ) (hF : Measurable F) :
    (t.withIntegrand F hF).toExpansionTerm = t.toExpansionTerm.withIntegrand F hF :=
  rfl

@[simp]
theorem integrand_withIntegrand (F : t.Field → ℂ) (hF : Measurable F) :
    (t.withIntegrand F hF).integrand = F :=
  rfl

@[simp]
theorem state_withIntegrand (F : t.Field → ℂ) (hF : Measurable F) :
    (t.withIntegrand F hF).state = t.state :=
  rfl

@[simp]
theorem action_withIntegrand (F : t.Field → ℂ) (hF : Measurable F) :
    (t.withIntegrand F hF).action = t.action :=
  rfl

@[simp]
theorem history_withIntegrand (F : t.Field → ℂ) (hF : Measurable F) :
    (t.withIntegrand F hF).history = t.history :=
  rfl

@[simp]
theorem formation_withIntegrand (F : t.Field → ℂ) (hF : Measurable F) :
    (t.withIntegrand F hF).formation = t.formation :=
  rfl

@[simp]
theorem weight_withIntegrand (F : t.Field → ℂ) (hF : Measurable F) :
    (t.withIntegrand F hF).weight = t.weight :=
  rfl

/-- Replacing the integrand by itself leaves the term as it is. -/
@[simp]
theorem withIntegrand_integrand : t.withIntegrand t.integrand t.measurable_integrand = t :=
  rfl

/-- The term with a replaced integrand depends on the integrand only. -/
theorem withIntegrand_congr {F F' : t.Field → ℂ} (hF : Measurable F) (hF' : Measurable F')
    (h : F = F') : t.withIntegrand F hF = t.withIntegrand F' hF' := by
  subst h
  rfl

/-- **The term with the integrand multiplied by a measurable function `f` of its fields**, its
other data kept (Core, `thm:step-density`, the factor `F_{n+1}`): on the underlying expansion term,
`ExpansionTerm.mulIntegrand`. -/
def mulIntegrand (f : t.Field → ℂ) (hf : Measurable f) : CoreTerm C G n :=
  t.withIntegrand (fun x ↦ t.integrand x * f x) (t.measurable_integrand.mul hf)

@[simp]
theorem toExpansionTerm_mulIntegrand (f : t.Field → ℂ) (hf : Measurable f) :
    (t.mulIntegrand f hf).toExpansionTerm = t.toExpansionTerm.mulIntegrand f hf :=
  rfl

@[simp]
theorem integrand_mulIntegrand (f : t.Field → ℂ) (hf : Measurable f) (x : t.Field) :
    (t.mulIntegrand f hf).integrand x = t.integrand x * f x :=
  rfl

@[simp]
theorem state_mulIntegrand (f : t.Field → ℂ) (hf : Measurable f) :
    (t.mulIntegrand f hf).state = t.state :=
  rfl

@[simp]
theorem action_mulIntegrand (f : t.Field → ℂ) (hf : Measurable f) :
    (t.mulIntegrand f hf).action = t.action :=
  rfl

@[simp]
theorem history_mulIntegrand (f : t.Field → ℂ) (hf : Measurable f) :
    (t.mulIntegrand f hf).history = t.history :=
  rfl

@[simp]
theorem formation_mulIntegrand (f : t.Field → ℂ) (hf : Measurable f) :
    (t.mulIntegrand f hf).formation = t.formation :=
  rfl

@[simp]
theorem weight_mulIntegrand (f : t.Field → ℂ) (hf : Measurable f) :
    (t.mulIntegrand f hf).weight = t.weight :=
  rfl

/-- The term with a multiplied integrand depends on the factor only. -/
theorem mulIntegrand_congr {f f' : t.Field → ℂ} (hf : Measurable f) (hf' : Measurable f')
    (h : f = f') : t.mulIntegrand f hf = t.mulIntegrand f' hf' := by
  subst h
  rfl

/-- Multiplying by `1` leaves the term as it is. -/
@[simp]
theorem mulIntegrand_one : t.mulIntegrand 1 measurable_const = t :=
  (t.withIntegrand_congr _ t.measurable_integrand (funext fun x ↦ mul_one (t.integrand x))).trans
    t.withIntegrand_integrand

/-- Multiplying by `f` and then by `g` is multiplying by `f g`. -/
theorem mulIntegrand_mulIntegrand (f g : t.Field → ℂ) (hf : Measurable f) (hg : Measurable g) :
    (t.mulIntegrand f hf).mulIntegrand g hg = t.mulIntegrand (f * g) (hf.mul hg) :=
  t.withIntegrand_congr _ _ (funext fun x : t.Field ↦ mul_assoc (t.integrand x) (f x) (g x))

/-- **Multiplying by a nonnegative function preserves positivity.** -/
theorem isPositive_mulIntegrand {t : CoreTerm C G n} (ht : t.IsPositive) {f : t.Field → ℂ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) : (t.mulIntegrand f hf).IsPositive :=
  ExpansionTerm.isPositive_mulIntegrand ht hf hf0

end CoreTerm

end WilsonLoop

end CoreLean
