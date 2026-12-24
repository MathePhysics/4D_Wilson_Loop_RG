module

public import CoreLean.WilsonLoop.Core.StepIdentity

@[expose] public section

/-!
# The objects of the step identity are Borel in the data of the label as well

The objects of the right side of `eq:step-identity` (Core,
`Continuum Limit Drafts/BALABAN_CORE.tex`,
`thm:step-identity`) are functions of the data `V` of the label, of the field `V^{out}_n`, of the
field `W ∈ 𝒲` and of the fluctuation `A`.  `Core/StepFieldMeasurability.lean` and the measurability
section of `Core/StepIdentity.lean` prove them Borel in `(V^{out}_n, W, A)` at fixed data.  The
step of a term of a density (the proof of `lem:step-term`) fixes the fields of the components of
the term, on which the data of the label depend, and the new term `T^{(n+1)}` integrates over them:
its integrand must be Borel in the data too.  This file proves the measurability of these objects
along Borel maps of any parameter into the data, the field `V^{out}_n`, the field `W` and the
fluctuation, on the sets where they are meaningful.

## Main statements

* `Measurable.data_withStep`, `HistoryTests.measurable_stepNewData_comp`: the data after a step
  are Borel in the old data and the new fields.
* `HistoryTests.measurableSet_stepRegularSet_comp`: the set of the parameters at which `W ∈ 𝒲` is
  Borel.
* `HistoryTests.measurable_stepEvaluationFieldAt_comp`,
  `HistoryTests.measurable_stepReference_comp`: the evaluation field and `V^{ref}_W` are Borel,
  in the setting of `thm:minimiser`.
* `HistoryTests.measurable_centralFactor_stepReference_comp`,
  `HistoryTests.measurable_stepOuterWeight_comp`: the central factor at `V^{ref}_W` and
  `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` are Borel where `W ∈ 𝒲`.
* `HistoryTests.measurable_stepField_comp`, `HistoryTests.measurable_stepJacobianRatio_comp`,
  `HistoryTests.measurable_stepFluctFactor_comp`: the field `eq:step-field`, `𝒥 / 𝒥|_{A=0}` and
  the factors of the integrand over `A` are Borel along parameters at which the case of a step of
  `thm:fluctuation-coordinates` holds and `W ∈ 𝒲` (and `g_n ‖A‖_∞ ≤ a`).

## Implementation notes

* **The form.**  The statements are about a parameter `a` of any measurable space and Borel maps
  `a ↦ V`, `a ↦ V^{out}_n`, `a ↦ W`, `a ↦ A` along which the objects are meaningful at every
  parameter (the case of a step holds, `W ∈ 𝒲`, `A` in the domain); a statement on a set of
  parameters is the case of the parameters of the subtype.  The fixed-data statements of
  `Core/StepFieldMeasurability.lean` are the case of constant data.  Deriving them from these is a
  move of those files (not done here, to leave their many importers unbuilt).

## References

* Core, `thm:step-identity` and its proof, `thm:fluctuation-coordinates`(iii), `eq:jacobian`,
  `eq:step-constant`, `def:step-weights`(iii), `lem:step-term`.
-/

open MeasureTheory Set

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

variable {N : ℕ} {α : Type*} [MeasurableSpace α]

/-- **The data after a step are Borel in the old data and the two new fields**
(`Data.withStep`). -/
@[fun_prop]
theorem Measurable.data_withStep {G : GaugeGroup N} {S : Scales} {n : ℕ} {V : α → Data G S}
    {Vn : α → GField G (S.cellNum n)} {Vn' : α → GField G (S.cellNum (n + 1))} (hV : Measurable V)
    (hVn : Measurable Vn) (hVn' : Measurable Vn') :
    Measurable fun a ↦ (V a).withStep n (Vn a) (Vn' a) :=
  measurable_update'.comp ((measurable_update'.comp (hV.prodMk hVn)).prodMk hVn')

namespace HistoryTests

variable {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} (H : HistoryTests C G)
  {n : ℕ} {ℓ : Label C n} {hk : n < C.k} {hLR : 27 < 8 * C.L * C.R (n + 1)} {Ω : ℓ.newRegions hk}
  {V : α → Data G C.toScales} {Vo : α → GField G (C.cellNum n)}
  {w : α → (ℓ.stepCoordinateSets hLR Ω).coarse → G.carrier}

/-- **The data `stepNewData` are Borel in the data, `W` and `V^{out}_n`.** -/
theorem measurable_stepNewData_comp (hV : Measurable V) (hw : Measurable w)
    (hVo : Measurable Vo) : Measurable fun a ↦ H.stepNewData ℓ hLR Ω (V a) (w a) (Vo a) := by
  -- elaborated before its expected type: unified against it, `stepNewData` is unfolded too far
  exact (Measurable.data_withStep hV hVo
    ((H.measurable_stepNewField ℓ hLR Ω).comp (hw.prodMk hVo)) :)

/-- **The set of the parameters at which `W ∈ 𝒲` is Borel** (`measurableSet_isRegularData`). -/
theorem measurableSet_stepRegularSet_comp (W : Finset (Site C.size)) (ε : ℝ) (hV : Measurable V)
    (hw : Measurable w) (hVo : Measurable Vo) :
    MeasurableSet {a | w a ∈ H.stepRegularSet ℓ hLR Ω W (V a) ε (Vo a)} :=
  measurableSet_isRegularData H.cubeTest.hr (ℓ.stepSeq hLR Ω) W
    (fun i ↦ (measurable_pi_apply i).comp (H.measurable_stepNewData_comp hV hw hVo))
    (H.newDataConstant ε)

omit [MeasurableSpace α] in
/-- `a ↦ (V^{ref}_W, g_n A)` maps into the domain of the coordinates where the case of a step
holds, `W ∈ 𝒲` and `g_n ‖A‖_∞ ≤ b ≤ a₈`. -/
private theorem mk_stepReference_mem_fluctChartDomain {W : Finset (Site C.size)} {ε : ℝ}
    {A : α → ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG} {a₈ g b : ℝ}
    (hfam : ∀ a, H.IsStepReferenceFamily ℓ hLR Ω W (V a) ε (Vo a))
    (hwt : ∀ a, w a ∈ H.stepRegularSet ℓ hLR Ω W (V a) ε (Vo a)) (hg : 0 ≤ g) (hb : 0 ≤ b)
    (hba₈ : b ≤ a₈) (hAt : ∀ a, A a ∈ fluctDomain H.cubeTest.hG g b) (a : α) :
    (H.stepReference ℓ hLR Ω W (V a) (w a) (Vo a), H.stepScaledFluct ℓ hLR Ω g (A a)) ∈
      fluctChartDomain H.cubeTest.hG H.cubeTest.r (ℓ.stepCoordinateSets hLR Ω) a₈ :=
  ((hfam a).isCoordinateSetting (w a) (hwt a)).mk_mem_fluctChartDomain
    ((H.norm_lieForm_stepScaledFluct_le ℓ hLR Ω hg hb (hAt a)).trans hba₈)

variable [NeZero N] {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} (hS : H.MinimiserSetting K hr hG eMc) {heM₁ : K.eM₁ ≤ C.mT + C.k}
  (W : (ℓ.stepSeq hLR Ω).Support K.eM₁ heM₁ K.R₂)
include hS

/-- **The field `V^{(n)}_W` is Borel in the data, `W` and `V^{out}_n`**, in the setting of
`thm:minimiser` (`MinimiserSetting.measurable_evaluationField`). -/
theorem measurable_stepEvaluationFieldAt_comp (hV : Measurable V) (hw : Measurable w)
    (hVo : Measurable Vo) :
    Measurable fun a ↦ H.stepEvaluationFieldAt ℓ hLR Ω W.sites (V a) (w a) (Vo a) :=
  (hS.measurable_evaluationField (ℓ.stepSeq hLR Ω) W n hk).comp
    (H.measurable_stepNewData_comp hV hw hVo)

/-- **The reference field `V^{ref}_W` is Borel in the data, `W` and `V^{out}_n`**, in the setting
of `thm:minimiser`. -/
theorem measurable_stepReference_comp (hV : Measurable V) (hw : Measurable w)
    (hVo : Measurable Vo) :
    Measurable fun a ↦ H.stepReference ℓ hLR Ω W.sites (V a) (w a) (Vo a) :=
  (GField.measurable_glue _).comp
    (((GField.measurable_restrict _).comp ((GField.continuous_cast _).measurable.comp
      (H.measurable_stepEvaluationFieldAt_comp hS W hV hw hVo))).prodMk
      ((GField.continuous_cast _).measurable.comp hVo))

variable {ε : ℝ} (hfam : ∀ a, H.IsStepReferenceFamily ℓ hLR Ω W.sites (V a) ε (Vo a))
  (hwt : ∀ a, w a ∈ H.stepRegularSet ℓ hLR Ω W.sites (V a) ε (Vo a))
  (hV : Measurable V) (hw : Measurable w) (hVo : Measurable Vo)
include hfam hwt hV hw hVo

/-- **The factor `z(V^{ref}_W)` of the central bonds is Borel where the case of a step holds and
`W ∈ 𝒲`**: the loops of the bonds of `𝖼(Ω_{n+1})` lie strictly inside the ball there
(`IsCoordinateSetting.avgLoopsLtAt`), where `z` is Borel (`measurable_centralFactor`). -/
theorem measurable_centralFactor_stepReference_comp :
    Measurable fun a ↦ centralFactor H.cubeTest.hG H.cubeTest.r C.L
      (H.stepReference ℓ hLR Ω W.sites (V a) (w a) (Vo a)).toConfig
      (ℓ.stepCoordinateSets hLR Ω).coarse := by
  exact ((measurable_centralFactor H.cubeTest.hG C.odd_L H.cubeTest.hr.lt_one.le _).comp
    ((H.measurable_stepReference_comp hS W hV hw hVo).subtype_mk (h := fun a _ hc ↦
      ((hfam a).isCoordinateSetting (w a) (hwt a)).avgLoopsLtAt H.cubeTest.hr C.odd_L
        (by have := C.three_le_cellNum_succ hk; omega) hc)) :)

/-- **The factors `χ_{n+1}(Ω_{n+1}) e^{E₀} z^{(n)}` are Borel where the case of a step holds and
`W ∈ 𝒲`** (Core, `def:step-weights`(iii), `eq:step-constant`). -/
theorem measurable_stepOuterWeight_comp (g : ℝ) :
    Measurable fun a ↦ H.stepOuterWeight ℓ hLR Ω W.sites (V a) g (w a) (Vo a) :=
  (((H.measurable_regionTest (n + 1) hk _).comp ((H.measurable_stepNewField ℓ hLR Ω).comp
    (hw.prodMk hVo))).mul measurable_const).mul
    (H.measurable_centralFactor_stepReference_comp hS W hfam hwt hV hw hVo)

variable {A : α → ℓ.regionUnitBonds Ω → LieSpace H.cubeTest.hG} (hA : Measurable A) {a₈ : ℝ}
  (ha₈ : (2 + 4 * C.L ^ 3 * unitConst H.cubeTest.r C.L) * a₈ ≤ unitFixedRadius H.cubeTest.r C.L)
  {g b : ℝ} (hg : 0 ≤ g) (hb : 0 ≤ b) (hba₈ : b ≤ a₈)
  (hAt : ∀ a, A a ∈ fluctDomain H.cubeTest.hG g b)
include hA ha₈ hg hb hba₈ hAt

/-- **The field `eq:step-field` is Borel where the case of a step holds, `W ∈ 𝒲` and
`g_n ‖A‖_∞ ≤ b`**, for `0 ≤ b ≤ a_8` with `(2 + 4 L³ C_ul) a_8 ≤ a_7`: the coordinates `Ψ` are
continuous on their domain (`continuousOn_fluctCoord_prod`), into which `a ↦ (V^{ref}_W, g_n A)`
maps the parameters Borel-measurably (`IsReferenceFamily.isCoordinateSetting`). -/
theorem measurable_stepField_comp :
    Measurable fun a ↦ H.stepField ℓ hLR Ω W.sites (V a) g (A a) (w a) (Vo a) := by
  have hm := C.three_le_cellNum_succ hk
  have hκ : Measurable fun a ↦ (H.stepReference ℓ hLR Ω W.sites (V a) (w a) (Vo a),
      H.stepScaledFluct ℓ hLR Ω g (A a)) :=
    (H.measurable_stepReference_comp hS W hV hw hVo).prodMk
      ((H.continuous_stepScaledFluct ℓ hLR Ω g).measurable.comp hA)
  have hΨ := (continuousOn_fluctCoord_prod H.cubeTest.hr C.odd_L (by omega)
    ha₈).domRestrict.measurable.comp (hκ.subtype_mk (h :=
      H.mk_stepReference_mem_fluctChartDomain hfam hwt hg hb hba₈ hAt))
  have hVo' : Measurable fun a ↦ (Vo a).cast (C.L_mul_cellNum_succ (j := n) (by omega)).symm :=
    (GField.continuous_cast _).measurable.comp hVo
  exact ((GField.continuous_cast (C.L_mul_cellNum_succ (j := n) (by omega))).measurable.comp
    ((GField.measurable_glue _).comp (hΨ.prodMk hVo')) :)

/-- **The factor `𝒥 / 𝒥|_{A=0}` is Borel where the case of a step holds, `W ∈ 𝒲` and
`g_n ‖A‖_∞ ≤ b`** (Core, `eq:jacobian`): the Jacobian is continuous on the domain of the
coordinates (`continuousOn_fluctJacobian`), into which `a ↦ (V^{ref}_W, g_n A)` and
`a ↦ (V^{ref}_W, 0)` map the parameters. -/
theorem measurable_stepJacobianRatio_comp :
    Measurable fun a ↦ H.stepJacobianRatio ℓ hLR Ω W.sites (V a) g (A a) (w a) (Vo a) := by
  have hJ := (continuousOn_fluctJacobian (hG := H.cubeTest.hG) H.cubeTest.hr C.odd_L
    (C.three_le_cellNum_succ hk) (S := ℓ.stepCoordinateSets hLR Ω) ha₈).domRestrict.measurable
  have href := H.measurable_stepReference_comp hS W hV hw hVo
  have hnum := hJ.comp ((href.prodMk ((H.continuous_stepScaledFluct ℓ hLR Ω g).measurable.comp
    hA)).subtype_mk (h :=
      H.mk_stepReference_mem_fluctChartDomain hfam hwt hg hb hba₈ hAt))
  have hden := hJ.comp ((href.prodMk
    (measurable_const (a := (0 : (ℓ.stepCoordinateSets hLR Ω).starBonds →
      LieSpace H.cubeTest.hG)))).subtype_mk (h := fun a ↦
        ((hfam a).isCoordinateSetting (w a) (hwt a)).mk_mem_fluctChartDomain
          (by simpa using hb.trans hba₈)))
  exact (hnum.div hden :)

/-- **The factors `ζ χ_n e^{-g_n⁻² 𝐆} (𝒥/𝒥|_{A=0}) Φ` of the integrand over `A` are Borel where
the case of a step holds, `W ∈ 𝒲` and `g_n ‖A‖_∞ ≤ b`**, for a family `Φ` of functions Borel
jointly in the parameter and the field (`measurable_stepField_comp`,
`measurable_stepJacobianRatio_comp`, `measurable_stepFieldWeight`). -/
theorem measurable_stepFluctFactor_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] {Φ : α → GField G (C.cellNum n) → E}
    (hΦ : Measurable (Function.uncurry Φ)) :
    Measurable fun a ↦ H.stepFluctFactor ℓ hLR Ω W.sites (V a) g (Φ a) (A a) (w a) (Vo a) := by
  have hfield := H.measurable_stepField_comp hS W hfam hwt hV hw hVo hA ha₈ hg hb hba₈ hAt
  exact ((((H.measurable_stepFieldWeight ℓ hS Ω g).comp (hfield.prodMk
    ((H.measurable_stepNewField ℓ hLR Ω).comp (hw.prodMk hVo)))).mul
    (H.measurable_stepJacobianRatio_comp hS W hfam hwt hV hw hVo hA ha₈ hg hb hba₈ hAt)).smul
    (hΦ.comp (measurable_id.prodMk hfield)) :)

end HistoryTests

end WilsonLoop

end CoreLean
