module

public import CoreLean.WilsonLoop.Core.Density
public import CoreLean.WilsonLoop.Core.StepSetting

@[expose] public section

/-!
# The outer variables of the steps, as fields of a term

A step `j + 1` of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-operation`)
integrates the inner fluctuation field and keeps its *outer variable* `A'_j`, a function on the
bonds of `𝖻^*(Ω_{j+1})` which are not in `𝖻^*(Λ_{j+1})`, positive bonds of `T^{(j)}`, as a field
of the label ("the new fields of the label are the field `V_n` … and the outer variable").  In a
small and old component the operation `𝐑` reads these variables: the test `χ^{(j)}_cpl` of the
stage `m = j - h` is a function of `A'_j` (`def:preparatory-tests`(iv), "the fluctuation field of
the label"), and after the stages the fields of the label in the component are, besides the data
and the coordinates of the stages, "the outer variables `A'_j` of the steps `j + 1` in `X`, for
`h ≤ j < n`" (the remark after `prop:preparatory`).

The state of a term records the fluctuation fields of its label as `ScaleForms`: the entry `i` is
the field of the scale `i`, which lives on the bonds of `T^{(i-1)}`, the value at a positive bond
`(μ, y)` being recorded at its direction and the fine site of its first end
(`Scales.fineBond`).  So the outer variable `A'_j` of the step `j + 1`, on the bonds of `T^{(j)}`,
is the entry `j + 1` read at the records of the bonds of `T^{(j)}`: the index is shifted by one,
and the fine sites are coarse-grained to the centres of the cells of `T^{(j)}`.  It is the Core's
`A'_j` once the step construction writes `A'_j` there (see the implementation notes).

## Main definitions

* `CoreLean.WilsonLoop.Scales.latticeForm`: the field of the scale `j + 1` of a family of
  `ScaleForms`, as a `1`-form on `T^{(j)}`.
* `CoreLean.WilsonLoop.TermState.outerVariables`, `CoreLean.WilsonLoop.CoreTerm.outerVariables`:
  the family `(A'_j)_j` of the outer variables of the steps, at a state and at a field of a term,
  in the form which the products of the operation take (`Label.IsSmallOld.operationProduct`).

## Main statements

* `Scales.latticeForm_apply`, `Scales.latticeForm_fineBond`: the values on the bonds of `T^{(j)}`,
  for `j ≤ k`; `Scales.latticeForm_of_lt`: `0` above the scales of the system.
* `Scales.latticeForm_congr`: the form of the scale `j + 1` reads the entry `j + 1` only.
* `Scales.continuous_latticeForm`, `Scales.measurable_latticeForm`,
  `TermState.measurable_outerVariables`,
  `CoreTerm.measurable_outerVariables`: continuity and measurability.

## Implementation notes

* **A convention for the steps.**  No step of the Lean writes the fluctuation fields of a term
  yet.  `outerVariables` is a `1`-form on all the bonds of `T^{(j)}`; it equals the Core's `A'_j`
  on the outer bonds `𝖻^*(Ω_{j+1}) \ 𝖻^*(Λ_{j+1})` once the step construction writes the outer
  variable `A'` (not the outer field `Ψ_{j+1}(A')`, a function of it and of the boundary field)
  into `fluct (j + 1)` at the records `fineBond j`.  This is the field of the label which the
  measure integrates and `def:preparatory-tests`(iv) tests, "the fluctuation field of the label".

## References

* Core, `def:step-operation` and the remark after it, `def:preparatory-tests`(iv), the remark after
  `prop:preparatory`, `def:other-terms`(ii) (the fields of the scale `i` on the bonds of
  `T^{(i-1)}`), `def:density`(iv), `def:r-operation`(i).
-/

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

namespace Scales

variable (S : Scales)

open Classical in
/-- **The field of the scale `j + 1` as a `1`-form on `T^{(j)}`**: the entry `j + 1` of a family
`F` of fields of all the scales (`ScaleForms`), which lives on the bonds of `T^{(j)}`, read at the
records `(μ, x)` of the positive bonds `(μ, y)` of `T^{(j)}`, `x` the centre of the cell of `y`
(`Scales.fineBond`); `0` for `j > k`.  It reads any `ScaleForms`: the fluctuation fields of a term
(`TermState.outerVariables`) and also its boundary fields, which are recorded at the same pairs
(`Label.stepBoundaryField_fineBond`). -/
def latticeForm (F : ScaleForms N S.size) (j : ℕ) : Form1 N (S.cellNum j) :=
  if hj : j ≤ S.k then fun μ y ↦ F (j + 1) μ ((S.cells j hj).centre y) else 0

variable {S}

/-- The value of the form of the scale `j + 1` at a positive bond `(μ, y)` of `T^{(j)}`; `simp`
uses it once it is given `j ≤ k`. -/
@[simp]
theorem latticeForm_apply {j : ℕ} (hj : j ≤ S.k) (F : ScaleForms N S.size) (μ : Fin 4)
    (y : Site (S.cellNum j)) :
    S.latticeForm F j μ y = F (j + 1) μ ((S.cells j hj).centre y) := by
  simp [latticeForm, hj]

/-- **The form of the scale `j + 1` at a bond `b` of `T^{(j)}` is the entry `j + 1` at the record
of `b`.** -/
theorem latticeForm_fineBond {j : ℕ} (hj : j ≤ S.k) (F : ScaleForms N S.size)
    (b : Fin 4 × Site (S.cellNum j)) :
    S.latticeForm F j b.1 b.2 = F (j + 1) (S.fineBond j hj b).1 (S.fineBond j hj b).2 :=
  latticeForm_apply hj F b.1 b.2

/-- Above the scales of the system the form is `0`. -/
theorem latticeForm_of_lt {j : ℕ} (hj : S.k < j) (F : ScaleForms N S.size) :
    S.latticeForm F j = 0 := by
  simp [latticeForm, Nat.not_le.2 hj]

/-- **The form of the scale `j + 1` reads the entry `j + 1` only.** -/
theorem latticeForm_congr {F F' : ScaleForms N S.size} {j : ℕ} (h : F (j + 1) = F' (j + 1)) :
    S.latticeForm F j = S.latticeForm F' j := by
  simp [latticeForm, h]

variable (S) in
/-- The form of the scale `j + 1` is a continuous function of the fields. -/
@[fun_prop]
theorem continuous_latticeForm (j : ℕ) :
    Continuous fun F : ScaleForms N S.size ↦ S.latticeForm F j := by
  by_cases hj : j ≤ S.k
  · simp only [latticeForm, hj, dite_true]
    fun_prop
  · simp only [latticeForm, hj, dite_false]
    exact continuous_const

variable (S) in
/-- **The forms of all the scales are a measurable function of the fields.** -/
@[fun_prop]
theorem measurable_latticeForm :
    Measurable fun F : ScaleForms N S.size ↦ S.latticeForm F := by
  refine Measurable.of_eval fun j ↦ ?_
  by_cases hj : j ≤ S.k
  · simp only [latticeForm, hj, dite_true]
    fun_prop
  · simp only [latticeForm, hj, dite_false]
    exact measurable_const

end Scales

namespace TermState

variable {G : GaugeGroup N} {S : Scales} {W : Finset (Site S.size)} {P : Type*}

/-- **The outer variables of the steps at a state** (Core, `def:step-operation`,
`def:preparatory-tests`(iv)): for every `j`, the outer variable `A'_j` of the step `j + 1`, a
`1`-form on `T^{(j)}`, the fluctuation field of the scale `j + 1` of the state read on `T^{(j)}`
(`Scales.latticeForm`); the Core's `A'_j` on the outer bonds once the step construction writes the
outer variable into `fluct (j + 1)` at the records `fineBond j`. -/
def outerVariables (s : TermState G S W P) (j : ℕ) : Form1 N (S.cellNum j) :=
  S.latticeForm s.fluct j

/-- The outer variables are the forms of the fluctuation fields. -/
theorem outerVariables_eq_latticeForm (s : TermState G S W P) :
    s.outerVariables = S.latticeForm s.fluct :=
  rfl

/-- **`A'_j` at a bond `b` of `T^{(j)}` is the fluctuation field of the scale `j + 1` at the record
of `b`.** -/
theorem outerVariables_fineBond (s : TermState G S W P) {j : ℕ} (hj : j ≤ S.k)
    (b : Fin 4 × Site (S.cellNum j)) :
    s.outerVariables j b.1 b.2 = s.fluct (j + 1) (S.fineBond j hj b).1 (S.fineBond j hj b).2 :=
  Scales.latticeForm_fineBond hj _ b

variable [MeasurableSpace P]

/-- **The outer variables are a measurable function of the state.** -/
@[fun_prop]
theorem measurable_outerVariables :
    Measurable (outerVariables : TermState G S W P → (j : ℕ) → Form1 N (S.cellNum j)) :=
  (S.measurable_latticeForm).comp measurable_fluct

end TermState

namespace CoreTerm

variable {C : CubeSystem} {G : GaugeGroup N} {n : ℕ} (t : CoreTerm C G n)

/-- **The outer variables of the steps at a field of a term** (Core, `def:step-operation`,
`def:preparatory-tests`(iv), the remark after `prop:preparatory`): for every `j`, the outer
variable `A'_j` of the step `j + 1` of the label, a `1`-form on `T^{(j)}`; the fluctuation field
of the scale `j + 1` of the term read on `T^{(j)}` (`TermState.outerVariables`).  The operation
of the order `n` reads it for `h ≤ j < n`. -/
def outerVariables (x : t.Field) (j : ℕ) : Form1 N (C.cellNum j) :=
  (t.state x).outerVariables j

/-- The outer variables at a field are those of the state. -/
theorem outerVariables_apply (x : t.Field) : t.outerVariables x = (t.state x).outerVariables :=
  rfl

/-- The outer variables are the forms of the fluctuation fields. -/
theorem outerVariables_eq_latticeForm (x : t.Field) :
    t.outerVariables x = C.latticeForm (t.fluct x) :=
  rfl

/-- **`A'_j` at a bond `b` of `T^{(j)}` is the fluctuation field of the scale `j + 1` of the term
at the record of `b`.** -/
theorem outerVariables_fineBond (x : t.Field) {j : ℕ} (hj : j ≤ C.k)
    (b : Fin 4 × Site (C.cellNum j)) :
    t.outerVariables x j b.1 b.2 =
      t.fluct x (j + 1) (C.fineBond j hj b).1 (C.fineBond j hj b).2 :=
  (t.state x).outerVariables_fineBond hj b

/-- **The outer variables are a measurable function of the fields of the term.** -/
@[fun_prop]
theorem measurable_outerVariables : Measurable t.outerVariables :=
  TermState.measurable_outerVariables.comp t.measurable_state

end CoreTerm

end WilsonLoop

end CoreLean
