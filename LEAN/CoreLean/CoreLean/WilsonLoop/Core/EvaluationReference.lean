module

public import CoreLean.WilsonLoop.Core.CoordinateSetting
public import CoreLean.WilsonLoop.Core.StepBackground

/-!
# The reference field of the coordinates from a minimiser

The Core (`Continuum Limit Drafts/BALABAN_CORE.tex`) forms the coordinates of the fluctuation
(`thm:fluctuation-coordinates`), in the case of a step and in a stage of the operation `𝐑`
(`lem:stage-coordinates`), about the field `V^{(n)} = M^n(U)` of a minimal configuration `U`
(`eq:evaluation-field`).  The coordinates read the reference field on the set `𝖻'` of the variables
and on the bonds `𝖿'` of the fixed field.  The reference field of the library is `V^{(n)}` on `𝖻'`,
completed by the fixed field `F` on the other bonds (`evaluationReference`), so that it depends on
the data of `U` only through the values of `V^{(n)}` on `𝖻'`.  On `𝖿'` the two agree for regular
data equal to `F` there (`prop:unit-linearising`(iv)).

## Main definitions

* `CoreLean.WilsonLoop.evaluationReference`: `V^{(n)}` on `𝖻'`, completed by `F`.

## Main statements

* `CoreLean.WilsonLoop.evaluationReference_apply_of_mem`, `evaluationReference_apply_of_notMem`,
  `restrict_fine_evaluationReference`: the field on and off `𝖻'`.
* `CoreLean.WilsonLoop.evaluationReference_congr`: it reads the data through `V^{(n)}`, and the
  fixed field off `𝖻'`, only.
* `CoreLean.WilsonLoop.measurable_evaluationReference`: it is a Borel function of the fixed field
  and the data where the minimiser is.

## Implementation notes

The cases are the reference field of a step (`HistoryTests.stepReference`, `Core/StepField.lean`)
and that of a stage (`Label.IsSmallOld.stageReference_eq_evaluationReference`,
`Core/StageCoordinates.lean`).  Under the hypotheses of `thm:minimiser` the fields form a reference
family (`MinimiserConstants.exists_isReferenceFamily_evaluationReference`,
`Core/SupportReferenceFamily.lean`).

## References

* Core, `thm:fluctuation-coordinates`, `lem:stage-coordinates`(i), `eq:evaluation-field`.
-/

@[expose] public section

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ}

/-- **The reference field formed from a minimiser** (Core, `thm:fluctuation-coordinates`, the case
of a step: `V^{ref}_W = V^{(n)}_W`, and `lem:stage-coordinates`(i)), on the unit lattice of
`T^{(n+1)}`: the field `V^{(n)} = M^n(U)` of the minimal configuration `U` for the data `V`
(`evaluationField`) on the set `𝖻'` of the sets `𝔖` of the coordinates, completed by the fixed field
`F` on the other bonds. -/
def evaluationReference (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))
    (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)
    (𝔖 : CoordinateSets S.L (S.cellNum (n + 1))) (F : GField G (S.L * S.cellNum (n + 1)))
    (V : Data G S) : GField G (S.L * S.cellNum (n + 1)) :=
  GField.glue 𝔖.fine (GField.restrict 𝔖.fine ((evaluationField hr D W hG 𝔱 a₀v a₁v n hn V).cast
    (S.L_mul_cellNum_succ (by omega)).symm)) F

variable {hr : G.IsLogRadius r} {D : DomainSeq S e he R} {W : Finset (Site S.size)}
  {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v : ℝ} {n : ℕ} {hn : n + 1 ≤ S.k}
  {𝔖 : CoordinateSets S.L (S.cellNum (n + 1))} {F F' : GField G (S.L * S.cellNum (n + 1))}
  {V V' : Data G S}

/-- **The reference field is `V^{(n)}` on `𝖻'`.** -/
theorem evaluationReference_apply_of_mem {b : Fin 4 × Site (S.L * S.cellNum (n + 1))}
    (hb : b ∈ 𝔖.fine) :
    evaluationReference hr D W hG 𝔱 a₀v a₁v n hn 𝔖 F V b.1 b.2 =
      (evaluationField hr D W hG 𝔱 a₀v a₁v n hn V).cast (S.L_mul_cellNum_succ (by omega)).symm
        b.1 b.2 := by
  rw [evaluationReference, GField.glue_of_mem hb, GField.restrict_apply]

/-- **The reference field is the fixed field off `𝖻'`.** -/
theorem evaluationReference_apply_of_notMem {b : Fin 4 × Site (S.L * S.cellNum (n + 1))}
    (hb : b ∉ 𝔖.fine) :
    evaluationReference hr D W hG 𝔱 a₀v a₁v n hn 𝔖 F V b.1 b.2 = F b.1 b.2 := by
  rw [evaluationReference, GField.glue_of_notMem hb]

/-- The reference field restricted to `𝖻'` is `V^{(n)}` restricted to it. -/
@[simp]
theorem restrict_fine_evaluationReference :
    GField.restrict 𝔖.fine (evaluationReference hr D W hG 𝔱 a₀v a₁v n hn 𝔖 F V) =
      GField.restrict 𝔖.fine ((evaluationField hr D W hG 𝔱 a₀v a₁v n hn V).cast
        (S.L_mul_cellNum_succ (by omega)).symm) :=
  GField.restrict_glue _ _

/-- **The reference field reads the data through `V^{(n)}`, and the fixed field off `𝖻'`, only.** -/
theorem evaluationReference_congr
    (h : evaluationField hr D W hG 𝔱 a₀v a₁v n hn V = evaluationField hr D W hG 𝔱 a₀v a₁v n hn V')
    (hF : ∀ b ∉ 𝔖.fine, F b.1 b.2 = F' b.1 b.2) :
    evaluationReference hr D W hG 𝔱 a₀v a₁v n hn 𝔖 F V =
      evaluationReference hr D W hG 𝔱 a₀v a₁v n hn 𝔖 F' V' := by
  rw [evaluationReference, evaluationReference, h]
  exact GField.glue_congr_right _ fun μ x hx ↦ hF (μ, x) hx

/-- **The reference field is a Borel function of the fixed field and the data** where the minimiser
is a Borel function of the data (`measurable_evaluationField`). -/
theorem measurable_evaluationReference {α : Type*} [MeasurableSpace α]
    {F : α → GField G (S.L * S.cellNum (n + 1))} {V : α → Data G S}
    (hU : Measurable (axialMinimiser hr D W hG 𝔱 a₀v a₁v)) (hF : Measurable F) (hV : Measurable V) :
    Measurable fun a ↦ evaluationReference hr D W hG 𝔱 a₀v a₁v n hn 𝔖 (F a) (V a) :=
  (GField.measurable_glue _).comp (((GField.measurable_restrict _).comp
    ((GField.continuous_cast _).measurable.comp
      ((measurable_evaluationField n hn hU).comp hV))).prodMk hF)

end WilsonLoop

end CoreLean
