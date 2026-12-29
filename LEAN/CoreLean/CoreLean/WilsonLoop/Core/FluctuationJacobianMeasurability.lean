module

public import CoreLean.WilsonLoop.Core.FluctuationJacobian
public import CoreLean.WilsonLoop.Core.UnitQcLieContinuity

/-!
# The Jacobian of the coordinates of the fluctuation is continuous in the reference field

The Jacobian `𝒥(W, B̃)` of `eq:jacobian` (`fluctJacobian`, Core
`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:fluctuation-coordinates`(iii)) is formed at the
reference field `V = V^ref_W`.  A step of the renormalisation group integrates it against the
field outside the region, on which the reference field depends (`thm:step-identity`,
`lem:step-term`), so its measurability is needed jointly in `V` and `B̃`.  This file proves that
`(V, B̃) ↦ 𝒥(V, B̃)` is continuous, hence Borel, on the pairs where `V` is a setting of the
coordinates and `‖B̃‖_∞ ≤ a_8`.

## Main statements

* `continuousOn_glue_fluctCoord`: the field `Ψ(V, B̃) ∪ V` is continuous on the domain of the
  coordinates (`thm:fluctuation-coordinates`(iii)).
* `measurable_glue_fluctCoord_comp`: it is Borel along Borel families `x ↦ (V(x), B̃(x))` of
  points of that domain.
* `IsCoordinateSetting.fluctJacobian_eq_div`: at one reference field,
  `𝒥(V, B̃) = ∏_{b ∈ 𝖻'^*} σ(B̃(b)) / ∏_{c ∈ 𝖼'} |det L q_c(Ψ(V, B̃) ∪ F)|`, with the maps `L q_c`
  formed at `Ψ(V, B̃)` completed by the fixed field.
* `continuousOn_fluctJacobian`: `(V, B̃) ↦ 𝒥(V, B̃)` is continuous on the settings of the
  coordinates and `‖B̃‖_∞ ≤ a_8` (`fluctChartDomain`).
* `measurable_fluctJacobian`: it is Borel there.
* `measurable_fluctJacobian_comp`, `measurable_fluctJacobian_div_comp`: `𝒥(V, B̃)` and the ratio
  `𝒥(V, B̃)/𝒥(V, 0)` are Borel along Borel families of points of the domain.

## Implementation notes

* **The route through the chart.**  `fluctJacobian` contains the determinant `linearisingDet` of
  a derivative of `B ↦ h D̃(B)`, where `D̃` is a fixed point chosen classically.  Its continuity in
  the reference field is not proved here; instead the identity of the Jacobian of the adapted chart
  with `𝒥` (`chartJacobian_eq_fluctJacobian`) writes `𝒥` with the density `σ` and the
  determinants `det L q_c` at `Ψ(V, B̃)` only (`IsCoordinateSetting.fluctJacobian_eq_div`), which
  are continuous: `Ψ` by `continuousOn_fluctCoord_prod`, `det L q_c` by
  `continuousAt_det_unitQcLie`.  No derivative of a family of maps has to be measured.
* The identity is applied at one reference field through the reference family on a point
  (`IsCoordinateSetting.isReferenceFamily_singleton`), since `chartJacobian_eq_fluctJacobian` is
  stated for a family; on `fluctChartDomain` the reference field is its own fixed field
  (`IsCoordinateSetting.self`): `𝒥` does not depend on the fixed field.

## References

* Core, `thm:fluctuation-coordinates`(iii), `eq:jacobian`, `eq:central-change`,
  `lem:haar-density`.
-/

@[expose] public section

open Function MeasureTheory Topology Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

open GaugeGroup

namespace WilsonLoop

variable {G : GaugeGroup N} [CompactSpace G.carrier] {hG : G.LieInput} {m : ℕ} {r : ℝ}
  {L : ℕ} [NeZero (L * m)] {S : CoordinateSets L m} {a₈ : ℝ}

omit [CompactSpace G.carrier] in
/-- **The field `Ψ(V, B̃) ∪ V` is continuous on the domain of the coordinates** (Core,
`thm:fluctuation-coordinates`(iii)): the coordinates `Ψ` are continuous on `fluctChartDomain`
(`continuousOn_fluctCoord_prod`), and so is the gluing to the reference field. -/
theorem continuousOn_glue_fluctCoord (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    ContinuousOn (fun q : GField G (L * m) × (S.starBonds → LieSpace hG) ↦
      GField.glue S.fine (fluctCoord hG r L S q.1 q.2) q.1) (fluctChartDomain hG r S a₈) :=
  (GField.continuous_glue S.fine).comp_continuousOn
    ((continuousOn_fluctCoord_prod hr hL hm ha₈').prodMk continuousOn_fst)

/-- **The Jacobian `eq:jacobian` through the chart, at one reference field** (Core, the proof of
`thm:fluctuation-coordinates`(iii)): for a gauge field `V` which forms a setting of the
coordinates with a fixed field `F` and `‖B̃‖_∞ ≤ a_8`,
`𝒥(V, B̃) = ∏_{b ∈ 𝖻'^*} σ(B̃(b)) / ∏_{c ∈ 𝖼'} |det L q_c|`, the maps `L q_c` being formed at
`Ψ(V, B̃)` completed by `F`.  It is the Jacobian of the adapted chart
(`chartJacobian_eq_fluctJacobian`, `det_kappaBlock_averageChartDeriv`), for the reference family
on one point.  This is the form of `𝒥` in the charts recentred at `Ψ(V, B̃)` (ledger #294): its
`q_c` are those of `Ψ(V, B̃)` completed by `F`, not the Core's `q_c` of `V^ref`. -/
theorem IsCoordinateSetting.fluctJacobian_eq_div (hr : G.IsLogRadius r) (hL : Odd L)
    (hm : 3 ≤ m) {F V : GField G (L * m)} (hS : IsCoordinateSetting G r S F.toConfig V.toConfig)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L)
    {B : S.starBonds → LieSpace hG} (hB : ‖lieForm hG S.starBonds B‖ ≤ a₈) :
    fluctJacobian hG r L S V.toConfig B =
      (∏ s, haarDensity hG (B s)) / ∏ c : S.coarse, |LinearMap.det
        (unitQcLie hG r L (GField.glue S.fine (fluctCoord hG r L S V B) F).toConfig c.1)| := by
  have : NeZero m := ⟨by omega⟩
  rw [← chartJacobian_eq_fluctJacobian hL hm (hS.isReferenceFamily_singleton hr) ha₈' rfl hB,
    chartJacobian, det_kappaBlock_averageChartDeriv hL hm, Finset.abs_prod]

/-- **`𝒥` is continuous jointly in the reference field and `B̃`** (Core,
`thm:fluctuation-coordinates`(iii), `eq:jacobian`): `(V, B̃) ↦ 𝒥(V, B̃)` is continuous on
`fluctChartDomain`, the pairs where `V` is a setting of the coordinates and `‖B̃‖_∞ ≤ a_8`.
By `IsCoordinateSetting.fluctJacobian_eq_div` it is a quotient of continuous functions there: `σ`
is continuous on the ball `‖X‖ < log 2`, which contains the values of `B̃`
(`lt_log_two_of_mul_le_unitFixedRadius`); `Ψ` is continuous (`continuousOn_fluctCoord_prod`), and
so is `det L q_c` at `Ψ(V, B̃)` completed by `V`, whose loops lie inside the ball
(`IsCoordinateSetting.avgLoopsLtAt_glue_fluctCoord`); and these determinants do not vanish
(`IsCoordinateSetting.isRealUnitAverage_glue_fluctCoord`). -/
theorem continuousOn_fluctJacobian (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    ContinuousOn (fun q : GField G (L * m) × (S.starBonds → LieSpace hG) ↦
      fluctJacobian hG r L S q.1.toConfig q.2) (fluctChartDomain hG r S a₈) := by
  set T := fluctChartDomain hG r S a₈
  set z : GField G (L * m) × (S.starBonds → LieSpace hG) → GField G (L * m) :=
    fun q ↦ GField.glue S.fine (fluctCoord hG r L S q.1 q.2) q.1
  -- the numerator: `σ` on the ball `‖X‖ < log 2`
  have ha₈ := lt_log_two_of_mul_le_unitFixedRadius hr.pos hL.pos ha₈'
  have hnum : ContinuousOn (fun q : GField G (L * m) × (S.starBonds → LieSpace hG) ↦
      ∏ s, haarDensity hG (q.2 s)) T :=
    continuousOn_finsetProd _ fun s _ ↦ (continuousOn_haarDensity hG).comp
      (continuous_apply s |>.comp continuous_snd).continuousOn fun q hq ↦
        (mem_chartBall hG).2 ((norm_val_le_norm_lieForm _ s).trans_lt (hq.2.trans_lt ha₈))
  -- the denominator: `det L q_c` at `Ψ(V, B̃)` completed by `V`
  have hz : ContinuousOn (fun q ↦ (z q).toConfig) T :=
    GField.continuous_toConfig.comp_continuousOn
      (continuousOn_glue_fluctCoord hr hL (by omega) ha₈')
  have hden : ContinuousOn (fun q ↦
      ∏ c : S.coarse, |LinearMap.det (unitQcLie hG r L (z q).toConfig c.1)|) T :=
    continuousOn_finsetProd _ fun c _ ↦ ((continuousOn_det_unitQcLie hG hL hr.lt_one.le c.1).comp
      hz fun q hq ↦ hq.1.avgLoopsLtAt_glue_fluctCoord hr hL (by omega) ha₈' hq.2 c.2).abs
  have hne : ∀ q ∈ T, ∏ c : S.coarse, |LinearMap.det (unitQcLie hG r L (z q).toConfig c.1)| ≠ 0 :=
    fun q hq ↦ Finset.prod_ne_zero_iff.2 fun c _ ↦ abs_ne_zero.2 <|
      (hq.1.isRealUnitAverage_glue_fluctCoord hr hL (by omega) ha₈' hq.2).det_unitQcLie_ne_zero hG
        c.2
  exact (hnum.div hden hne).congr fun q hq ↦ hq.1.fluctJacobian_eq_div hr hL hm ha₈' hq.2

/-- **`𝒥` is Borel jointly in the reference field and `B̃`** (Core,
`thm:fluctuation-coordinates`(iii), `eq:jacobian`) on `fluctChartDomain`: its restriction there is
measurable, being continuous (`continuousOn_fluctJacobian`). -/
theorem measurable_fluctJacobian (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) :
    Measurable ((fluctChartDomain hG r S a₈).domRestrict
      fun q ↦ fluctJacobian hG r L S q.1.toConfig q.2) :=
  (continuousOn_fluctJacobian hr hL hm ha₈').domRestrict.measurable

/-! ### Borel families of points of the domain of the coordinates

The statements below are along families `x ↦ (V(x), B̃(x))` of any measurable space of
parameters, whose points lie in `fluctChartDomain`: the torus versions
(`IsChartFamily.measurable_torusMovedField`, `IsChartFamily.measurable_torusJacobianRatio`) are
their specialisations.  The versions along the histories of a step
(`measurable_stepField_comp`, `measurable_stepJacobianRatio_comp` in
`Core/StepDataMeasurability.lean`) still repeat the argument, and can be made specialisations as
well. -/

section Family

variable {α : Type*} [MeasurableSpace α] {V : α → GField G (L * m)}
  {B : α → S.starBonds → LieSpace hG}

omit [CompactSpace G.carrier] in
/-- **The field `Ψ(V, B̃) ∪ V` is Borel along a Borel family of points of the domain of the
coordinates** (Core, `thm:fluctuation-coordinates`(iii)): it is continuous on the domain
(`continuousOn_glue_fluctCoord`). -/
theorem measurable_glue_fluctCoord_comp (hr : G.IsLogRadius r) (hL : Odd L) (hm : 2 ≤ m)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) (hV : Measurable V)
    (hB : Measurable B) (hVB : ∀ x, (V x, B x) ∈ fluctChartDomain hG r S a₈) :
    Measurable fun x ↦ GField.glue S.fine (fluctCoord hG r L S (V x) (B x)) (V x) :=
  (continuousOn_glue_fluctCoord (hG := hG) (S := S) hr hL hm ha₈').domRestrict.measurable.comp
    ((hV.prodMk hB).subtype_mk (h := hVB))

/-- **`𝒥(V, B̃)` is Borel along a Borel family of points of the domain of the coordinates**
(Core, `thm:fluctuation-coordinates`(iii), `eq:jacobian`; `measurable_fluctJacobian`). -/
theorem measurable_fluctJacobian_comp (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) (hV : Measurable V)
    (hB : Measurable B) (hVB : ∀ x, (V x, B x) ∈ fluctChartDomain hG r S a₈) :
    Measurable fun x ↦ fluctJacobian hG r L S (V x).toConfig (B x) := by
  -- the composition is unfolded by `dsimp` before it meets the goal: the unifier would otherwise
  -- unfold `fluctJacobian`
  have h := (measurable_fluctJacobian hr hL hm ha₈').comp ((hV.prodMk hB).subtype_mk (h := hVB))
  dsimp only [Function.comp_def, Set.domRestrict_apply] at h
  exact h

/-- **The Jacobian ratio `𝒥(V, B̃)/𝒥(V, 0)` is Borel along a Borel family of points of the
domain of the coordinates** (Core, `eq:jacobian`, `eq:fluctuation-weight`): the domain contains
the pairs `(V, 0)` along with `(V, B̃)` (`measurable_fluctJacobian_comp`). -/
theorem measurable_fluctJacobian_div_comp (hr : G.IsLogRadius r) (hL : Odd L) (hm : 3 ≤ m)
    (ha₈' : (2 + 4 * L ^ 3 * unitConst r L) * a₈ ≤ unitFixedRadius r L) (hV : Measurable V)
    (hB : Measurable B) (hVB : ∀ x, (V x, B x) ∈ fluctChartDomain hG r S a₈) :
    Measurable fun x ↦
      fluctJacobian hG r L S (V x).toConfig (B x) / fluctJacobian hG r L S (V x).toConfig 0 :=
  (measurable_fluctJacobian_comp hr hL hm ha₈' hV hB hVB).div
    (measurable_fluctJacobian_comp hr hL hm ha₈' hV measurable_const fun x ↦
      ⟨(hVB x).1, by simpa using (norm_nonneg _).trans (hVB x).2⟩)

end Family

end WilsonLoop

end CoreLean
