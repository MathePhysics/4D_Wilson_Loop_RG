module

public import CoreLean.WilsonLoop.Core.StepInnerIntegral
public import CoreLean.WilsonLoop.Lattice.ComplexTransport

@[expose] public section

/-!
# The block field `e^{iB'}V^{(n)}` of a step and its minimal configuration

At the step `n` the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`, `prop:action-fluctuation`)
moves the field `V^{(n)} = M^n(U_{n+1})` about which the step expands (`def:step-setting`(iii),
`eq:evaluation-field`) by a field `B'` with values in `𝔤` on the bonds `𝖻(Ω_{n+1})` of `T^{(n)}`:
the *block field* `e^{iB'}V^{(n)}`.  The minimal configuration of the old sequence for the data
with this field at the scale `n` is, up to a gauge transformation, the background `U_{n+1}` moved
by the background field `e^{ia₀𝓗(𝔟)}` of the constraint field `𝔟 = a_n⁻¹B'`; [WL]
(`sec:localisation-expansion`) reads the words of the dressed loop at this configuration, which
at the field `B' = g_nCA - hD̃(g_nCA)` of a fluctuation `A` is the configuration of integration of
the step (`eq:step-field`, `HistoryTests.BoundaryChangeStep.oldBackground`).

This file defines, for a step `S` (`HistoryTests.BoundaryChangeStep`) and every field `B'` with
values in `𝔤`, the block field and the minimal configuration at its data.

## Main definitions

In the namespace `HistoryTests.BoundaryChangeStep`, for a step `S` of the order `n`:
* `S.evaluationField`: the field `V^{(n)} = M^n(U_{n+1})` of the step;
* `S.blockField B' hB'`: the block field, `e^{iB'}V^{(n)}` on `𝖻(Ω_{n+1})` and the field `V_n` of
  the step on the other bonds;
* `S.blockData B' hB'`: the data of the step with the block field on the layer `n`;
* `S.blockBackground B' hB'`: the minimal configuration of the old label at these data
  (`Label.backgroundField`).

## Main statements

* `blockField_apply_of_mem`, `blockField_apply_of_notMem`, `blockField_mem_extensions`: the block
  field on and off `𝖻(Ω_{n+1})`.
* `blockField_congr`: it reads `B'` on `𝖻(Ω_{n+1})` only.
* `blockField_zero`: at `B' = 0` it is `V^{(n)}` on `𝖻(Ω_{n+1})`, completed by `V_n`.
* `oldBackground_eq_blockBackground_of_stepField_eq`: the configuration of integration `U_n(A)`
  is the minimal configuration at the block field of any field `B'` whose block field is the field
  `eq:step-field` of `A`.  The field `B'(A) = g_nCA - hD̃(g_nCA)` is one
  (`HistoryTests.BoundaryChangeStep.stepField_eq_blockField`,
  `HistoryTests.BoundaryChangeStep.oldBackground_eq_blockBackground`, `Core/StepMoveField.lean`).

## Implementation notes

* **Off `𝖻(Ω_{n+1})`.**  The Core's block field is `V^{(n)}` on the other bonds of `T^{(n)}` in
  `Ω_n`, and [WL]'s configuration of integration has the field `V_n` of the step there
  (`HistoryTests.stepField_apply_of_notMem`).  The block field takes `V_n`, so that the field
  `eq:step-field` of a fluctuation is a block field.  The two agree: off `𝖻(Ω_{n+1})` the layer `n`
  of the new sequence carries the data `V_n`, and `U_{n+1}` has the averages of its data (the
  remark after Core `def:step-setting`).
* **The field `B'`** is a `1`-form on all the bonds of `T^{(n)}` with matrix values in `𝔤`, of
  which the block field reads the bonds of `𝖻(Ω_{n+1})` only (`blockField_congr`): the form in
  which the field of the localisation expansion takes it (`LocalisationField`, with `B'` on the
  lattice `Site (C.cellNum n)`).

## References

* Core, `def:step-setting`, `eq:evaluation-field`, `prop:action-fluctuation`, `eq:step-field`.
* [WL] (`WILSON_LOOPS_CONTINUUM_LIMIT.tex`), `sec:localisation-expansion`.
-/

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier]

namespace HistoryTests.BoundaryChangeStep

variable {H : HistoryTests C G} {eM₁ R₂ : ℕ}
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {σ : ℓ.StepChoice hk} (S : H.BoundaryChangeStep eM₁ R₂ σ)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The field `V^{(n)} = M^n(U_{n+1})` of a step** (Core, `def:step-setting`(iii),
`eq:evaluation-field`): the field of `T^{(n)}` about which the step expands, the average of the
order `n` of the background `U_{n+1}` (`evaluationField_eq`). -/
abbrev evaluationField : GField G (C.cellNum n) :=
  H.stepEvaluationField ℓ σ S.hLR S.W.sites S.V S.Vn

/-- `V^{(n)}` is the average of the order `n` of the background `U_{n+1}` of the step. -/
theorem evaluationField_eq :
    S.evaluationField = fieldAverage C.toScales H.cubeTest.hr n hk.le S.background :=
  H.stepEvaluationField_eq ..

/-- **The block field `e^{iB'}V^{(n)}` of a step** (Core, `prop:action-fluctuation`:
`V_n = e^{iB'}V^{(n)}` on `𝖻(𝒪)`; [WL] `sec:localisation-expansion`, "the minimal configuration
of the step `k` at the block field `e^{iB'}V^{(k)}`"): for a field `B'` with values in `𝔤`, the
gauge field of `T^{(n)}` which is `e^{iB'(b)}V^{(n)}(b)` on the bonds `b` of `𝖻(Ω_{n+1})` and the
field `V_n` of the step on the other bonds (see the implementation notes of the module). -/
def blockField (B' : Fin 4 → Site (C.cellNum n) → Mat) (hB' : ∀ μ x, B' μ x ∈ G.lie) :
    GField G (C.cellNum n) :=
  GField.glue (C.stepBonds hk σ.region)
    (GField.restrict _ (S.evaluationField.move B' hB')) S.Vn

variable {B' : Fin 4 → Site (C.cellNum n) → Matrix (Fin N) (Fin N) ℂ}
  {hB' : ∀ μ x, B' μ x ∈ G.lie} {μ : Fin 4} {x : Site (C.cellNum n)}

/-- **The block field is `e^{iB'}V^{(n)}` on `𝖻(Ω_{n+1})`.** -/
theorem blockField_apply_of_mem (hb : (μ, x) ∈ C.stepBonds hk σ.region) :
    S.blockField B' hB' μ x = S.evaluationField.move B' hB' μ x := by
  rw [blockField, GField.glue_of_mem hb, GField.restrict_apply]

/-- **The block field is `V_n` off `𝖻(Ω_{n+1})`.** -/
theorem blockField_apply_of_notMem (hb : (μ, x) ∉ C.stepBonds hk σ.region) :
    S.blockField B' hB' μ x = S.Vn μ x := by
  rw [blockField, GField.glue_of_notMem hb]

/-- The block field is an extension of `V_n` into `𝖻(Ω_{n+1})`. -/
theorem blockField_mem_extensions :
    S.blockField B' hB' ∈ GField.extensions (C.stepBonds hk σ.region) S.Vn :=
  fun _ hb ↦ S.blockField_apply_of_notMem hb

/-- **The block field reads `B'` on `𝖻(Ω_{n+1})` only.** -/
theorem blockField_congr {B'' : Fin 4 → Site (C.cellNum n) → Mat} {hB'' : ∀ μ x, B'' μ x ∈ G.lie}
    (h : ∀ μ x, (μ, x) ∈ C.stepBonds hk σ.region → B' μ x = B'' μ x) :
    S.blockField B' hB' = S.blockField B'' hB'' := by
  funext μ x
  by_cases hb : (μ, x) ∈ C.stepBonds hk σ.region
  · rw [S.blockField_apply_of_mem hb, S.blockField_apply_of_mem hb]
    ext1
    simp [GField.coe_move_apply, h μ x hb]
  · rw [S.blockField_apply_of_notMem hb, S.blockField_apply_of_notMem hb]

/-- **At `B' = 0` the block field is `V^{(n)}` on `𝖻(Ω_{n+1})`**, completed by `V_n`. -/
theorem blockField_zero :
    S.blockField 0 (fun _ _ ↦ G.zero_mem_lie) =
      GField.glue (C.stepBonds hk σ.region) (GField.restrict _ S.evaluationField) S.Vn := by
  funext μ x
  by_cases hb : (μ, x) ∈ C.stepBonds hk σ.region
  · rw [S.blockField_apply_of_mem hb, GField.glue_of_mem hb, GField.restrict_apply]
    ext1
    simp [GField.coe_move_apply]
  · rw [S.blockField_apply_of_notMem hb, GField.glue_of_notMem hb]

variable (B' hB')

/-- **The data at the block field**: the data `V` of the step with the block field on the
layer `n`. -/
def blockData : Data G C.toScales :=
  Function.update S.V n (S.blockField B' hB')

@[simp]
theorem blockData_self : S.blockData B' hB' n = S.blockField B' hB' :=
  Function.update_self ..

@[simp]
theorem blockData_of_ne {j : ℕ} (hj : j ≠ n) : S.blockData B' hB' j = S.V j :=
  Function.update_of_ne hj ..

/-- **The minimal configuration at the block field** (Core, `prop:action-fluctuation`: `U_n(V_n)`,
"a minimal configuration of the old sequence for the data with this field at scale `n`"; [WL]
`sec:localisation-expansion`): the background of the old label `ℓ` at the data with the block
field on the layer `n` (`Label.backgroundField`), the minimal configuration of the sequence of the
label in the axial gauge of the rule of the tests. -/
def blockBackground : GField G C.size :=
  ℓ.backgroundField H.cubeTest H.𝔱 (S.blockData B' hB')

variable {B' hB'}

/-- **The configuration of integration is a minimal configuration at a block field**: if the field
`eq:step-field` of a fluctuation `A` is the block field of `B'`, the configuration `U_n(A)`
(`oldBackground`) is the minimal configuration at that block field.  The field `eq:step-field` of
every `A` is the block field of its field `B'(A)` (`stepField_eq_blockField`,
`oldBackground_eq_blockBackground`, `Core/StepMoveField.lean`). -/
theorem oldBackground_eq_blockBackground_of_stepField_eq {A : S.unitBonds → LieSpace S.P.hG}
    (h : S.stepField A = S.blockField B' hB') : S.oldBackground A = S.blockBackground B' hB' := by
  rw [oldBackground, blockBackground, fieldData, blockData, h]

end HistoryTests.BoundaryChangeStep

end WilsonLoop

end CoreLean
