module

public import CoreLean.WilsonLoop.Core.AxialMinimiser
public import CoreLean.WilsonLoop.Core.UnitAverage

@[expose] public section

/-!
# The field about which a step expands

In the setting of a step of the Core (`Continuum Limit Drafts/BALABAN_CORE.tex`,
`def:step-setting`(iii)), the data `V` of the new sequence are regular, `U_{n+1}` is the minimal
configuration for `V` in the axial gauge, and the step expands about the field

`V^{(n)} = M^n(U_{n+1})` (`eq:evaluation-field`),

a gauge field of `T^{(n)}`.  The objects of `def:unit-average` of the step are the unit averages
of `Core/UnitAverage.lean` at this background, on the unit lattice of `T^{(n+1)}`, with the set
`𝖼(𝒪)` of the positive bonds of `T^{(n+1)}` with an end in `𝒪 = Ω_{n+1}`:
`Q̃ = unitQ r L V^{(n)}`, `C̃ = unitC r L V^{(n)}`, `q_c = unitQc r L V^{(n)} c`,
`h = unitH r L V^{(n)} 𝖼(𝒪)` and `C = unitProj r L V^{(n)} 𝖼(𝒪)`, with `V^{(n)}` read on that
lattice (`evaluationConfig`); read on `T^{(n)}`, the central bonds `unitCentralBond L c` of
the unit lattice are the central bonds `Scales.centralBondAt n hn c`.

## Main definitions

* `CoreLean.WilsonLoop.stepBackgroundField`: `U_{n+1}`, the axial minimiser on `W`
  (`axialMinimiser`), continued off `W` by the datum `V₀`.
* `CoreLean.WilsonLoop.evaluationField`: `V^{(n)} = M^n(U_{n+1})`.
* `CoreLean.WilsonLoop.evaluationConfig`: `V^{(n)}` as a configuration of the unit lattice of
  `T^{(n+1)}`, the lattice with `L · cellNum (n + 1)` sites per side.

## Main statements

* `CoreLean.WilsonLoop.measurable_evaluationField`: `V^{(n)}` is a measurable function of the data
  where the minimiser is (`measurable_axialMinimiser`).
* `CoreLean.WilsonLoop.continuousOn_stepBackgroundField`: `U_{n+1}` is continuous in the data
  where the minimiser is.
* `CoreLean.WilsonLoop.isGaugeField_evaluationConfig`: `V^{(n)}` is a gauge field.
* `CoreLean.WilsonLoop.evaluationField_eq_fieldAverage`: `V^{(n)}` is the average of `U_{n+1}`.

## Implementation notes

* The Core uses the mean transports `𝔱 = m` throughout `sec:fluctuation-field`; the field here is
  defined for every transport rule `𝔱` (`TransportRule`), of which the axial gauge depends.
* On a support `W` (`thm:support`) the minimiser is a field on `W`; `M^n` is applied to its
  continuation by `V₀`, as in the constraints `fieldsWithData`.  On the bonds of `T^{(n)}` in
  `Ω_n` the continuation does not matter (the averages are local); the Core calls `V^{(n)}` a
  field on `(Ω_n)^{(n)}_b`.
* Off regular data the minimiser takes its junk value `1`, and so does `V^{(n)}`.
* **The group.**  The statements do not assume the group connected; the Core's group is compact and
  connected (`sec:group`).  Where `thm:minimiser` enters, it is the hypothesis `MinimalOrbit`, which
  `exists_isMinimalOrbit` proves for a connected group.

## References

* Core, `def:step-setting`(iii), `eq:evaluation-field`, `def:unit-average`, `thm:minimiser`,
  `thm:support`, `def:axial-gauge`.
-/

open MeasureTheory

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ}

section Evaluation

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ}
  {he : e ≤ S.mT} {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R)
  (W : Finset (Site S.size)) (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ)

/-- **The configuration `U_{n+1}` about which a step expands** (Core, `def:step-setting`(iii)):
the minimal configuration for the data `V` in the axial gauge, the minimiser on `W` continued
off `W` by the datum `V₀`; for `W = 𝕋` the minimiser of the torus. -/
def stepBackgroundField (V : Data G S) : GField G S.size :=
  (axialMinimiser hr D W hG 𝔱 a₀v a₁v V).extend V.background

/-- **The field `V^{(n)} = M^n(U_{n+1})` about which a step of the order `n` expands** (Core,
`def:step-setting`(iii), `eq:evaluation-field`): the average of the order `n` of the minimal
configuration `U_{n+1}` for the data `V` in the axial gauge (`stepBackgroundField`), a gauge
field of `T^{(n)}`. -/
def evaluationField (n : ℕ) (hn : n + 1 ≤ S.k) (V : Data G S) : GField G (S.cellNum n) :=
  fieldAverage S hr n (by omega) (stepBackgroundField hr D W hG 𝔱 a₀v a₁v V)

/-- **The field `V^{(n)}` on the unit lattice of `T^{(n+1)}`**: the configuration of the lattice
with `L · cellNum (n + 1) = cellNum n` sites per side at which the unit averages of the step are
formed (`unitQ`, `unitC`, `unitQc`, `unitH`, `unitProj`). -/
def evaluationConfig (n : ℕ) (hn : n + 1 ≤ S.k) (V : Data G S) :
    Config N (S.L * S.cellNum (n + 1)) :=
  ((evaluationField hr D W hG 𝔱 a₀v a₁v n hn V).cast
    (S.L_mul_cellNum_succ (by omega)).symm).toConfig

variable {hr D W hG 𝔱 a₀v a₁v}

/-- `V^{(n)}` is the average of the order `n` of `U_{n+1}`. -/
theorem evaluationField_eq_fieldAverage (n : ℕ) (hn : n + 1 ≤ S.k) (V : Data G S) :
    evaluationField hr D W hG 𝔱 a₀v a₁v n hn V =
      fieldAverage S hr n (by omega) (stepBackgroundField hr D W hG 𝔱 a₀v a₁v V) :=
  rfl

/-- `V^{(n)}` is a gauge field. -/
theorem isGaugeField_evaluationConfig (n : ℕ) (hn : n + 1 ≤ S.k) (V : Data G S) :
    (evaluationConfig hr D W hG 𝔱 a₀v a₁v n hn V).IsGaugeField :=
  fun μ x ↦ G.unitary _ (((evaluationField hr D W hG 𝔱 a₀v a₁v n hn V).cast _ μ x).2)

/-- **`V^{(n)}` is a measurable function of the data** where the minimiser is (by
`measurable_axialMinimiser` under the hypotheses of `thm:minimiser`). -/
theorem measurable_evaluationField (n : ℕ) (hn : n + 1 ≤ S.k)
    (hU : Measurable (axialMinimiser hr D W hG 𝔱 a₀v a₁v)) :
    Measurable (evaluationField hr D W hG 𝔱 a₀v a₁v n hn) :=
  (measurable_averagePow G hr S.L n).comp ((GField.continuous_cast _).measurable.comp
    (Data.continuous_background.measurable.supportFieldExtend hU))

/-- **`U_{n+1}` depends continuously on the data** on a set where the minimiser does
(`thm:background-field`(iii)). -/
theorem continuousOn_stepBackgroundField {s : Set (Data G S)}
    (hU : ContinuousOn (axialMinimiser hr D W hG 𝔱 a₀v a₁v) s) :
    ContinuousOn (stepBackgroundField hr D W hG 𝔱 a₀v a₁v) s :=
  Data.continuous_background.continuousOn.supportFieldExtend hU

/-- **`V^{(n)}` at a bond depends continuously on the data** on a set where the minimiser does
(`thm:background-field`(iii)) and `U_{n+1}` lies in the domain of the averages over the blocks
of the bond (`fineAvgDomainOn`, on which the average is continuous,
`continuousOn_fieldAverage_bondCells`). -/
theorem continuousOn_evaluationField_apply {n : ℕ} (hn : n + 1 ≤ S.k) {s : Set (Data G S)}
    (hU : ContinuousOn (axialMinimiser hr D W hG 𝔱 a₀v a₁v) s)
    (b : Fin 4 × Site (S.cellNum n))
    (hs : ∀ V ∈ s, stepBackgroundField hr D W hG 𝔱 a₀v a₁v V ∈
      fineAvgDomainOn S hr (S.bondCells (by omega) b) n (by omega)) :
    ContinuousOn (fun V ↦ evaluationField hr D W hG 𝔱 a₀v a₁v n hn V b.1 b.2) s :=
  (continuousOn_fieldAverage_bondCells S hr _ b).comp (continuousOn_stepBackgroundField hU) hs

/-- **The background of the trivial data is the trivial field** (Core, `eq:moved-minimiser` at
`B = 0` and the trivial base, `def:polarisation`): the minimiser of the trivial data is `1`
(`axialMinimiser_one`), continued by the trivial datum. -/
theorem stepBackgroundField_one [NeZero N] [NeZero R] (hRM : 2 * S.L ≤ R * S.L ^ e)
    (hWL : D.ContainsLayerBlocks W) (hW : D.ContainsΩOneBonds W) {B₃ : ℝ}
    (H : MinimalOrbit hr D W hG a₀v a₁v B₃) (ha₀ : 0 ≤ a₀v) (ha₁ : 0 ≤ a₁v)
    (h𝔱 : 𝔱.TransportsOne) :
    stepBackgroundField hr D W hG 𝔱 a₀v a₁v 1 = 1 := by
  rw [stepBackgroundField, axialMinimiser_one hRM hWL hW H ha₀ ha₁ h𝔱,
    Data.background_one, SupportField.extend_one_one]

end Evaluation

end WilsonLoop

end CoreLean
