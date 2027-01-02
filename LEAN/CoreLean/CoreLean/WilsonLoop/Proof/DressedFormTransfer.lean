module

public import CoreLean.WilsonLoop.Proof.FullyDressed

/-!
# Dressed loop forms on different terms — [WL] `def:dressed-loop`

## Main definitions

* `CoreTerm.withFluct` equips a copy of a term with measurable fluctuation fields.
* `DressedLoopForm.onTerm` and `FullDressedLoopForm.onTerm` keep the data of a form
  when changing the term of the same order on which the form is evaluated.

## Main statements

`DressedLoopForm.value_onTerm_congr` identifies the two values whenever the backgrounds
and outer variables agree. Its special case `DressedLoopForm.value_congr` compares two
fields of a single term.

## Implementation notes

Only the data of the form are transferred. The bounds and the other conditions of the
dressed class at the new term would require separate proofs. In particular, a change of
fluctuation fields may change what an insertion reads.

## References

* [WL] `def:dressed-loop`, `eq:dressed-loop`, `sec:collar-groups`.
* Core `def:step-operation`.
-/

@[expose] public section

noncomputable section

namespace CoreLean.WilsonLoop

section Fluctuation

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k}

/-- Replace the fluctuation fields in the state by a measurable function on the same
field space. This allows the insertions of [WL] `sec:collar-groups` to read the outer
variables of Core `def:step-operation` while retaining the measure and integrand. -/
@[simps! toDensityTerm]
def CoreTerm.withFluct (t : CoreTerm C G k) (A : t.Field → ScaleForms N C.size)
    (hA : Measurable A) : CoreTerm C G k :=
  { t with
    state := fun x ↦ { t.state x with fluct := A x }
    measurable_state := by
      have h := t.measurable_state
      exact Measurable.termStateMk (TermState.measurable_data.comp h)
        (TermState.measurable_background.comp h) hA (TermState.measurable_pending.comp h)
        (TermState.measurable_boundaryField.comp h) }

variable (A : t.Field → ScaleForms N C.size) (hA : Measurable A)

@[simp]
theorem CoreTerm.fluct_withFluct : (t.withFluct A hA).fluct = A := rfl

@[simp]
theorem CoreTerm.backgroundField_withFluct :
    (t.withFluct A hA).backgroundField = t.backgroundField := rfl

@[simp]
theorem CoreTerm.integrand_withFluct : (t.withFluct A hA).integrand = t.integrand := rfl

@[simp]
theorem CoreTerm.outerVariables_withFluct (x : t.Field) :
    (t.withFluct A hA).outerVariables x = C.latticeForm (A x) := rfl

@[simp]
theorem CoreTerm.withFluct_fluct : t.withFluct t.fluct t.measurable_fluct = t := rfl

end Fluctuation

section Transfer

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {κ : Type*} [DecidableEq κ]
  {d : κ → ℕ} {γ : κ → List (Bond C.size)}

/-- Use the same groups, insertions and scalar data of [WL] `def:dressed-loop` on
another term of the same order. -/
def DressedLoopForm.onTerm {t : CoreTerm C G k} (F : DressedLoopForm t γ (d := d))
    (t' : CoreTerm C G k) : DressedLoopForm t' γ (d := d) where
  groups := F.groups
  Incompatible := F.Incompatible
  incompatible_symm := F.incompatible_symm
  incompatible_of_not_disjoint := F.incompatible_of_not_disjoint
  insertion := F.insertion
  domain := F.domain
  θ := F.θ
  constant := F.constant
  localTerm := F.localTerm
  attached := F.attached
  atoms := F.atoms
  perInsertionCoeff := F.perInsertionCoeff
  subtracted := F.subtracted
  stepSpace := F.stepSpace

@[simp]
theorem DressedLoopForm.onTerm_self {t : CoreTerm C G k}
    (F : DressedLoopForm t γ (d := d)) : F.onTerm t = F := rfl

@[simp]
theorem DressedLoopForm.onTerm_onTerm {t : CoreTerm C G k}
    (F : DressedLoopForm t γ (d := d)) (t' t'' : CoreTerm C G k) :
    (F.onTerm t').onTerm t'' = F.onTerm t'' := rfl

/-- Transfer the form of [WL] `def:dressed-loop` with its real configurations and
the sizes of its groups at production. -/
def FullDressedLoopForm.onTerm {t : CoreTerm C G k} (F : FullDressedLoopForm t γ (d := d))
    (t' : CoreTerm C G k) : FullDressedLoopForm t' γ (d := d) where
  toDressedLoopForm := F.toDressedLoopForm.onTerm t'
  realConf := F.realConf
  madeSize := F.madeSize

@[simp]
theorem FullDressedLoopForm.onTerm_self {t : CoreTerm C G k}
    (F : FullDressedLoopForm t γ (d := d)) : F.onTerm t = F := rfl

@[simp]
theorem FullDressedLoopForm.onTerm_onTerm {t : CoreTerm C G k}
    (F : FullDressedLoopForm t γ (d := d)) (t' t'' : CoreTerm C G k) :
    (F.onTerm t').onTerm t'' = F.onTerm t'' := rfl

end Transfer

/-- In [WL] `eq:dressed-loop` the leading words and transports read the background,
the insertions also read the outer variables, and the scalar factors are fixed by
the form. These data suffice to compare the values across terms. -/
theorem DressedLoopForm.value_onTerm_congr {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ}
    {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ} {γ : κ → List (Bond C.size)}
    (π : ∀ c, UnitaryRep G (d c)) {t t' : CoreTerm C G k} (F : DressedLoopForm t γ (d := d)) (a : ℂ)
    (hG : G.LieInput) (κ₀ : ℂ) {x : t.Field} {y : t'.Field}
    (hU : t.backgroundField x = t'.backgroundField y)
    (hA : t.outerVariables x = t'.outerVariables y) :
    F.value π a hG κ₀ x = (F.onTerm t').value π a hG κ₀ y := by
  have hT : t.loopTransport π x = t'.loopTransport π y := by
    funext c b
    simp only [CoreTerm.loopTransport, hU]
  have hI : ∀ W, F.insertionAt a hG x W = (F.onTerm t').insertionAt a hG y W := fun W ↦ by
    simp only [DressedLoopForm.insertionAt, CoreTerm.backgroundConfig_eq, hU, hA]
    rfl
  have hF : ∀ 𝔅, F.familyTerm π a hG x 𝔅 = (F.onTerm t').familyTerm π a hG y 𝔅 := fun 𝔅 ↦ by
    simp only [DressedLoopForm.familyTerm, DressedLoopForm.word, hT, hI]
    rfl
  simp only [DressedLoopForm.value, DressedLoopForm.familySum, CoreTerm.leadingWord, hU, funext hF]
  rfl

section

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} {k : ℕ} {t : CoreTerm C G k}
  {κ : Type*} [DecidableEq κ] [Fintype κ] {d : κ → ℕ} (π : ∀ c, UnitaryRep G (d c))
  {γ : κ → List (Bond C.size)}

/-- On a single term the value in [WL] `eq:dressed-loop` depends on the field only
through the background and the outer variables. -/
theorem DressedLoopForm.value_congr (F : DressedLoopForm t γ (d := d)) (a : ℂ) (hG : G.LieInput)
    (κ₀ : ℂ) {x y : t.Field} (hU : t.backgroundField x = t.backgroundField y)
    (hA : t.outerVariables x = t.outerVariables y) :
    F.value π a hG κ₀ x = F.value π a hG κ₀ y :=
  F.value_onTerm_congr π a hG κ₀ (t' := t) hU hA

end

end CoreLean.WilsonLoop
