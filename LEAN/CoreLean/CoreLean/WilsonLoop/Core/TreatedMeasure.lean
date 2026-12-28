module

public import CoreLean.WilsonLoop.Core.OldRegionFields
public import CoreLean.WilsonLoop.Core.RegionIndicatorComponents
public import CoreLean.WilsonLoop.Core.StepComponentForm
public import CoreLean.WilsonLoop.Core.StepTermComponentForm
public import CoreLean.WilsonLoop.ForMathlib.MeasureTheory.Measure.Sigma
public import CoreLean.WilsonLoop.ForMathlib.Topology.Algebra.Module.ExtendByZero
public import CoreLean.WilsonLoop.GaugeGroup.SmallFieldVolume

/-!
# The measure of a treated component

The integral `𝐓'_n(X)` over the old fields of a small and old component `X` of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, `thm:r-operation`(v)) is formed with a positive measure
`μ_X` on the variables `f = (B', (B_j), (A'_j), F)` (`def:component-measure`), which does not read
the new field.  This file defines the measure clause by clause and relates its variables to the
component forms of the terms.

**Debt.**  The fields of the old region are an argument `O : Label.OldRegionFields`, which must be
`Label.OldRegionFields.ofComponentForm` of the ancestor of the order `h`.  A statement about `μ_X`
must not take `O` existentially (see `Core/OldRegionFields.lean`).

## The definition of the Core

For the signed permutation `r` of the axes, `dμ^r_X(f)` is the product of
* `χ'(B') ∏_{b ∈ 𝐁₀ \ T^r_0} σ(B'(b)) dB'(b)`, the fluctuation field of the box;
* `χ'^{(j)}(B_j) g_j^{𝖽 #D*_j} dB_j` for `h ≤ j < n`, the coordinates of the stages;
* `χ^{(j)}_cpl(A'_j) ν^{(j)}_X(dA'_j)` for `h ≤ j < n`, the outer variables of the steps `j + 1`:
  `ν^{(j)}_X` is the Lebesgue measure on the bonds `𝖡^out_{Z_{j+1} ∩ X}` times `𝟏_{Λ_{j+1}}` and the
  factors of `χ^{(j)}` of the cubes in `X`;
* `χ_{h,1/2}(F) λ_h(dF)`, the fields of the old region: `λ_h` is the product of `τ⁰_{Z_h ∩ X}` and
  of the Haar measure of the field at scale `h` on the bonds with an end in `Ω_h ∩ W_h^{∼1}`.

The integral over the component is over the disjoint union of the spaces for the `384` signed
permutations, with the measure `dμ^r_X/384` on each.

## Main definitions

* `Label.IsSmallOld.boxVariableMeasure`, `Label.stageVariableMeasure`, `Label.outerVariableMeasure`
  (`ν^{(j)}_X`), `Label.cplVariableMeasure`: the factors; that of the old region is
  `Label.OldRegionFields.measure` (`Core/OldRegionFields.lean`).
* `Label.OldRegionFields`: the fields `F` of the old region with the measure `τ⁰`, and
  `Label.OldRegionFields.ofComponentForm`: those of a term of the order `h`.
* `Label.IsSmallOld.treatedMeasure`: **the measure `μ^r_X`**;
  `Label.IsSmallOld.treatedMeasureMean`: the measure on the disjoint union over `r`.
* `DensityTerm.ComponentForm.ComponentIntegral.ofTreatedMeasure`: the integrals over the old fields
  of a component (`ComponentIntegral`) formed with `μ_X`.

## Main results

* The measures are σ-finite.  `boxVariableMeasure_univ_le_one`, `stageVariableMeasure_univ`,
  `cplVariableMeasure_le`: the masses of the factors, whose densities are measurable
  (`measurable_outerVariableWeight`, `measurable_stageOuterTest_extendByZero`);
  `ae_treatedMeasure`: the bounds on `B'` and `B_j` in the support of `μ^r_X`.
* `Label.IsSmallOld.lintegral_treatedMeasureMean`: the integral over the disjoint union is the mean
  over `r`.
* `Label.AreSmallOld.regionIndicator_eq_mul_prod_extendByZero`: the indicator `𝟏_{Λ_{j+1}}` is
  the product of the condition on the label, of the factor of `Z_{j+1}` off the treated components,
  and of the factors in the measures of the treated components.
* `Label.mem_componentOuterBonds_step`,
  `CoreTerm.stepVarComponent_outer_eq_iff_mem_componentOuterBonds`:
  the outer variables of the last step in `X` are those which the component form of the new term
  (`CoreTerm.stepTermComponentForm`) assigns to `X`.

## Implementation notes

* **The masses.**  The Core does not normalise `μ_X`.  The outer variables have the Lebesgue
  measure and only the bonds of the tests are bounded, so `μ_X` is σ-finite and not finite in
  general; the weights of `def:left-behind`(K5) make the integrals converge.
* **`𝟏_{Λ_{j+1}}` in `X`.**  The indicator is a function of the outer variable on all the components
  of `Z_{j+1}`.  By `lem:region-components` it is the product of a condition on the label and of one
  function for each component (`CubeSystem.regionIndicator_eq_mul_prod`).  The factor of
  `Z_{j+1} ∩ X` is the one here, with `𝖱 = ∅`: by `eq:old-component` the set `𝖱` of the step `j + 1`
  is empty in `X`.  `Label.AreSmallOld.regionIndicator_eq_mul_prod_extendByZero` proves that the
  indicator is the product of these factors and of that of the rest of `Z_{j+1}`.
* **The label in `X` only.**  That `μ_X` depends on the label in `X` only is a theorem on two
  labels, `Label.IsSmallOld.measurePreserving_treatedVariablesEquiv`
  (`Core/TreatedMeasureLocality.lean`).
* **The threshold `ϑ_j/K_m`** of the cascade is the argument `t`, as in
  `CubeSystem.regionIndicator`.
* **The outer variables are extended by zero** (`ContinuousLinearMap.extendByZero`) off
  `𝖡^out_{Z_{j+1} ∩ X}` in the factors which read them, as `def:step-operation` says: the
  factors of the cubes outside `Λ_{j+1}` are read at the bonds which are not in `𝖻^*(Λ_{j+1})`.

## References

* Core, `def:component-measure`, `def:box-fluctuation`, `def:preparatory-tests`,
  `def:step-operation`, `lem:region-components`, `def:density`(iv), `thm:r-operation`(v).
-/

@[expose] public section

open Finset MeasureTheory

open scoped ENNReal NNReal Pointwise Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup

open ContinuousLinearMap (extendByZero extendByZero_apply_apply)

variable {N : ℕ} {C : CubeSystem} {n : ℕ} {G : GaugeGroup N}

/-! ### The bonds of the variables -/

namespace Label

variable (ℓ : Label C n) (P : OperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (j : ℕ)
  (hj : j < n)

/-- **The bonds `𝖡^out_{Z_{j+1} ∩ X}` of the outer variable `A'_j` of the step `j + 1` in `X`**
(Core, `def:step-operation`, `def:component-weight`): the bonds of `𝖻^*(Ω_{j+1})` with an end in
`Z_{j+1} ∩ X`.  They are not bonds of `𝖻^*(Λ_{j+1})`, since `Z_{j+1}` is the complement of `Λ_{j+1}`
(`disjoint_componentOuterBonds_bondsWithin`). -/
def componentOuterBonds : Finset (Fin 4 × Site (C.cellNum j)) :=
  C.stepStarBonds j (hj.trans_le ℓ.ord_le) (ℓ.Ω (j + 1)) ∩
    C.bondsMeeting j (hj.trans_le ℓ.ord_le).le (ℓ.Z (j + 1) ∩ (C.pi n ℓ.ord_le).unionSites X)

theorem disjoint_componentOuterBonds_bondsWithin :
    Disjoint (ℓ.componentOuterBonds X j hj)
      (C.bondsWithin j (hj.trans_le ℓ.ord_le).le (ℓ.Λ (j + 1))) := by
  refine disjoint_left.2 fun b hb hb' ↦ ?_
  obtain ⟨h₁, h₂⟩ := Scales.mem_bondsWithin.1 hb'
  rcases Scales.mem_bondsMeeting.1 (mem_inter.1 hb).2 with h | h
  · exact mem_compl.1 (mem_inter.1 h).1 h₁
  · exact mem_compl.1 (mem_inter.1 h).1 h₂

variable {ℓ P X} in
/-- **The bonds of `𝐁₀ \ T^r_0`** (Core, `def:box-fluctuation`(i), (iii)), with their scales: the
bonds of the variable `B'` of the box of `X`. -/
def IsSmallOld.boxVariableBonds (hX : ℓ.IsSmallOld P X) (hL : 28 ≤ C.L) (R : SignedPerm (Fin 4)) :
    Finset (Σ i : Fin (C.k + 1), Fin 4 × Site (C.cellNum i)) :=
  univ.sigma fun i ↦ hX.boxBonds hL i (Nat.lt_succ_iff.1 i.2) \
    ℓ.boxTree P X R i (Nat.lt_succ_iff.1 i.2)

end Label

/-! ### The factors of the measure -/

namespace Label

variable (ℓ : Label C n)

section Box

variable [CompactSpace G.carrier] {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (hG : G.LieInput)
  (R : SignedPerm (Fin 4))

/-- **The measure of the fluctuation field of the box** (Core, `def:component-measure`):
`χ'(B') ∏_{b ∈ 𝐁₀ \ T^r_0} σ(B'(b)) dB'(b)`, with the characteristic function `χ'` of
`‖B'(b)‖ < δ'_n` (`def:box-fluctuation`(iv); `B' = 0` on `T^r_0`) and the density `σ` of the Haar
measure in exponential coordinates (`haarDensity`, zero off the ball `‖X‖ < log 2`). -/
def IsSmallOld.boxVariableMeasure : Measure (hX.boxVariableBonds hL R → LieSpace hG) :=
  (volume.withDensity fun B ↦ ∏ b, ENNReal.ofReal (haarDensity hG (B b))).restrict
    {B | ∀ b, ‖LieSpace.val (B b)‖ < P.δ' n}

/-- **The mass of the fluctuation field of the box is at most one.** -/
theorem IsSmallOld.boxVariableMeasure_univ_le_one :
    hX.boxVariableMeasure hL hG R Set.univ ≤ 1 := by
  rw [boxVariableMeasure, withDensity_prod_haarDensity]
  refine (Measure.restrict_apply_le _ _).trans ?_
  rw [Measure.pi_univ]
  exact prod_le_one₀ (fun _ _ ↦ zero_le) fun _ _ ↦ chartHaar_univ_le_one hG

instance : IsFiniteMeasure (hX.boxVariableMeasure hL hG R) :=
  ⟨(hX.boxVariableMeasure_univ_le_one hL hG R).trans_lt ENNReal.one_lt_top⟩

end Box

section Stage

variable (P : ROperationParams) (X : Finset (C.pi n ℓ.ord_le).Idx) (𝔫 : StageNumbers C G)
  (j : ℕ) (hj : j < n)

/-- **The measure of the coordinates of a stage** (Core, `def:component-measure`):
`χ'^{(j)}(B_j) g_j^{𝖽 #D*_j} dB_j`, with `𝖽 = dim 𝔤` and the characteristic function `χ'^{(j)}` of
`g_j ‖B_j(b)‖ < δ'_j` for all `b ∈ D*_j` (`def:preparatory-tests`(v)). -/
def stageVariableMeasure :
    Measure (ℓ.stageStarBonds P.toOperationParams X j hj → LieSpace 𝔫.cubeTest.hG) :=
  ENNReal.ofReal (𝔫.g j ^ (Module.finrank ℝ (LieSpace 𝔫.cubeTest.hG) *
      #(ℓ.stageStarBonds P.toOperationParams X j hj))) •
    volume.restrict {B | ∀ b, 𝔫.g j * ‖LieSpace.val (B b)‖ < P.δ' j}

/-- **The factors of the measure `ν^{(j)}_X`** (Core, `def:component-measure`,
`def:step-operation`): the factor of `Z_{j+1} ∩ X` in the indicator `𝟏_{Λ_{j+1}}`
(`AreSmallOld.regionIndicator_eq_mul_prod_extendByZero`) and the factors of `χ^{(j)}` of the
cubes of `𝗌_{j+1}` in `X`, in `Ω_{j+1}^{∼-1} \ Λ_{j+1}`, functions of the outer variable. -/
def outerVariableWeight (t : ℝ≥0∞) (A : ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG) :
    ℝ :=
  let hk := hj.trans_le ℓ.ord_le
  let a := fluctMagnitude (𝔫.g j) (extendByZero ℝ _ Subtype.val A)
  C.pieceIndicator hk ((C.r (j + 1) hk).inner (ℓ.Ω (j + 1))) ∅ t (ℓ.stepLargeCubes X j hj) a *
    fluctPassProduct hk (𝔫.ϑ j) a ((C.s (j + 1) hk).inner ((C.pi n ℓ.ord_le).unionSites X ∩
      ((C.r (j + 1) hk).shrinkSites (ℓ.Ω (j + 1)) 1 \ ℓ.Λ (j + 1))))

/-- **The measure `ν^{(j)}_X`** (Core, `def:component-measure`): the Lebesgue measure of the outer
variable `A'_j` on `𝖡^out_{Z_{j+1} ∩ X}` times the factors `outerVariableWeight`. -/
def outerVariableMeasure (t : ℝ≥0∞) :
    Measure (ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG) :=
  volume.withDensity fun A ↦ ENNReal.ofReal (ℓ.outerVariableWeight X 𝔫 j hj t A)

/-- `χ^{(j)}_cpl(A'_j) ν^{(j)}_X(dA'_j)`. -/
def cplVariableMeasure (t : ℝ≥0∞) :
    Measure (ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG) :=
  (ℓ.outerVariableMeasure X 𝔫 j hj t).withDensity fun A ↦ ENNReal.ofReal
    (ℓ.stageOuterTest X 𝔫 j hj fun μ y ↦ LieSpace.val (extendByZero ℝ _ Subtype.val A (μ, y)))

instance : SigmaFinite (ℓ.stageVariableMeasure P X 𝔫 j hj) := by
  unfold stageVariableMeasure
  exact inferInstanceAs (SigmaFinite ((_ : ℝ≥0) • _))

instance (t : ℝ≥0∞) : SigmaFinite (ℓ.outerVariableMeasure X 𝔫 j hj t) :=
  SigmaFinite.withDensity_ofReal _

instance (t : ℝ≥0∞) : SigmaFinite (ℓ.cplVariableMeasure X 𝔫 j hj t) :=
  SigmaFinite.withDensity_ofReal _

variable {ℓ P X 𝔫 j hj}

/-- The factors of `ν^{(j)}_X` are Borel functions of the outer variable. -/
theorem measurable_outerVariableWeight (t : ℝ≥0∞) :
    Measurable (ℓ.outerVariableWeight X 𝔫 j hj t) := by
  have ha (b) : Measurable fun A : ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG ↦
      fluctMagnitude (𝔫.g j) (extendByZero ℝ _ Subtype.val A) b :=
    ((continuous_fluctMagnitude_apply _ b).comp
      (extendByZero ℝ _ Subtype.val).continuous).measurable
  unfold outerVariableWeight
  exact (CubeSystem.measurable_pieceIndicator ha).mul (measurable_fluctPassProduct ha _ _)

/-- **The indicator `𝟏_{Λ_{j+1}}` in the measures of the treated components** (Core,
`def:component-measure`, `lem:region-components`): for a set `𝒳` of small and old components and a
step `j + 1`, `h ≤ j < n`, whose set `𝖱` has no cube in them, the indicator at a field `A` is the
product of the condition on the label, of the factor of the cubes of `Z_{j+1}` off `𝒳`, and for
every `X ∈ 𝒳` of the first factor of `outerVariableWeight` at the outer variable of `X`, the
restriction of `A` to `𝖡^out_{Z_{j+1} ∩ X}`. -/
theorem AreSmallOld.regionIndicator_eq_mul_prod_extendByZero
    {𝒳 : Finset (Finset (C.pi n ℓ.ord_le).Idx)} (h𝒳 : ℓ.AreSmallOld P.toOperationParams 𝒳)
    (hP : P.oldOrder n ≤ j) (hΩ : ℓ.RegionsOfCubes) (hℓ : ℓ.ConfinedRelics)
    {R : Finset (C.s (j + 1) (hj.trans_le ℓ.ord_le)).Idx}
    (hR : ∀ X ∈ 𝒳, ∀ c ∈ R, parent (C.s (j + 1) (hj.trans_le ℓ.ord_le))
      (C.r (j + 1) (hj.trans_le ℓ.ord_le)) c ∉ ℓ.stepLargeCubes X j hj)
    (t : ℝ≥0∞) (A : Fin 4 × Site (C.cellNum j) → LieSpace 𝔫.cubeTest.hG) :
    let hk := hj.trans_le ℓ.ord_le
    let Ω := (C.r (j + 1) hk).inner (ℓ.Ω (j + 1))
    let Z := (C.r (j + 1) hk).inner (ℓ.Z (j + 1))
    let a := fluctMagnitude (𝔫.g j) A
    C.regionIndicator hk Ω R t ((C.r (j + 1) hk).inner (ℓ.Λ (j + 1))) a =
      (if (C.cascadeStart hk Ω R)ᶜ ⊆ Z then 1 else 0) *
        (C.pieceIndicator hk Ω R t (Z \ 𝒳.biUnion fun X ↦ ℓ.stepLargeCubes X j hj) a *
          ∏ X ∈ 𝒳, C.pieceIndicator hk Ω ∅ t (ℓ.stepLargeCubes X j hj)
            (fluctMagnitude (𝔫.g j) (extendByZero ℝ _ Subtype.val
              fun b : ℓ.componentOuterBonds X j hj ↦ A b))) :=
  h𝒳.regionIndicator_eq_mul_prod hP hj hΩ hℓ hR fun X _ b hb hbX ↦ by
    rw [fluctMagnitude, fluctMagnitude, extendByZero_apply_apply Subtype.val_injective
      (fun b : ℓ.componentOuterBonds X j hj ↦ A b) ⟨b, mem_inter.2 ⟨hb, hbX⟩⟩]

/-- `χ^{(j)}_cpl` is a Borel function of the outer variable. -/
theorem measurable_stageOuterTest_extendByZero :
    Measurable fun A : ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG ↦
      ℓ.stageOuterTest X 𝔫 j hj fun μ y ↦ LieSpace.val (extendByZero ℝ _ Subtype.val A (μ, y)) :=
  (measurable_stageOuterTest j hj).comp <| Continuous.measurable <| continuous_pi fun μ ↦
    continuous_pi fun y ↦ LieSpace.continuous_val.comp
      ((continuous_apply (μ, y)).comp
        (extendByZero ℝ (LieSpace 𝔫.cubeTest.hG) Subtype.val).continuous)

/-- The factors of `ν^{(j)}_X` have values in `[0, 1]`. -/
theorem outerVariableWeight_mem_Icc (t : ℝ≥0∞)
    (A : ℓ.componentOuterBonds X j hj → LieSpace 𝔫.cubeTest.hG) :
    ℓ.outerVariableWeight X 𝔫 j hj t A ∈ Set.Icc 0 1 := by
  have h := fluctPassProduct_mem_Icc (hk := hj.trans_le ℓ.ord_le) (𝔫.ϑ j)
    (fluctMagnitude (𝔫.g j) (extendByZero ℝ _ Subtype.val A))
  unfold outerVariableWeight
  exact unitInterval.mul_mem CubeSystem.pieceIndicator_mem_Icc (h _)

/-- **`χ^{(j)}_cpl ν^{(j)}_X` is at most the Lebesgue measure**: its factors have values in
`[0, 1]`. -/
theorem cplVariableMeasure_le (t : ℝ≥0∞) : ℓ.cplVariableMeasure X 𝔫 j hj t ≤ volume :=
  ((withDensity_mono (ae_of_all _ fun _ ↦
      ENNReal.ofReal_le_one.2 (stageOuterTest_mem_Icc j hj _).2)).trans withDensity_one.le).trans <|
    (withDensity_mono (ae_of_all _ fun A ↦
      ENNReal.ofReal_le_one.2 (outerVariableWeight_mem_Icc t A).2)).trans withDensity_one.le

/-- **The mass of the coordinates of a stage** is the Lebesgue measure of the ball `‖Y‖ < δ'_j` of
`𝔤` to the power `#D*_j`: the factor `g_j^{𝖽 #D*_j}` is the Jacobian of `Y = g_j B_j`. -/
theorem stageVariableMeasure_univ (hg : 0 < 𝔫.g j) :
    ℓ.stageVariableMeasure P X 𝔫 j hj Set.univ =
      volume {Y : LieSpace 𝔫.cubeTest.hG | ‖LieSpace.val Y‖ < P.δ' j} ^
        #(ℓ.stageStarBonds P.toOperationParams X j hj) := by
  rw [stageVariableMeasure, smul_apply, Measure.restrict_apply_univ,
    volume_forall_mul_norm_val_lt hg, Fintype.card_coe, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

end Stage

/-! ### The measure of the component -/

namespace IsSmallOld

variable [CompactSpace G.carrier] {ℓ} {P : ROperationParams} {X : Finset (C.pi n ℓ.ord_le).Idx}
  (hX : ℓ.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
  (t : ℕ → ℝ≥0∞) (O : ℓ.OldRegionFields G P X) (R : SignedPerm (Fin 4))

/-- **The variables `(B', (B_j)_j, (A'_j)_j)`** of the integral of a component (Core,
`def:component-measure`), `j = h + m` for `m < N`. -/
abbrev FluctVariables : Type :=
  (hX.boxVariableBonds hL R → LieSpace 𝔫.cubeTest.hG) ×
    ((∀ m : Fin P.depth, ℓ.stageStarBonds P.toOperationParams X (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG) ×
      ∀ m : Fin P.depth, ℓ.componentOuterBonds X (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2) → LieSpace 𝔫.cubeTest.hG)

/-- **The variables `f = (B', (B_j)_j, (A'_j)_j, F)`** of the integral of a component (Core,
`def:component-measure`). -/
abbrev TreatedVariables : Type :=
  hX.FluctVariables hL 𝔫 R × ((ℓ.oldHaarBonds P.toOperationParams X → G.carrier) × O.Φ)

/-- The measure of the variables `(B', (B_j)_j, (A'_j)_j)` (Core, `def:component-measure`). -/
def fluctVariableMeasure : Measure (hX.FluctVariables hL 𝔫 R) :=
  (hX.boxVariableMeasure hL 𝔫.cubeTest.hG R).prod
    ((Measure.pi fun m : Fin P.depth ↦ ℓ.stageVariableMeasure P X 𝔫 (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2)).prod
      (Measure.pi fun m : Fin P.depth ↦ ℓ.cplVariableMeasure X 𝔫 (P.oldOrder n + m)
        (hX.isActive.oldOrder_add_lt m.2) (t (P.oldOrder n + m))))

instance : SigmaFinite (hX.fluctVariableMeasure hL 𝔫 t R) :=
  inferInstanceAs (SigmaFinite (Measure.prod _ (Measure.prod _ _)))

/-- **The measure `μ^r_X` of a treated component** (Core, `def:component-measure`). -/
def treatedMeasure : Measure (hX.TreatedVariables hL 𝔫 O R) :=
  (hX.fluctVariableMeasure hL 𝔫 t R).prod (O.measure 𝔫)

instance : SigmaFinite (hX.treatedMeasure hL 𝔫 t O R) :=
  inferInstanceAs (SigmaFinite (Measure.prod _ _))

/-- **The support of `μ^r_X`**: at almost every point `‖B'(b)‖ < δ'_n` on `𝐁₀ \ T^r_0` and
`g_j ‖B_j(b)‖ < δ'_j` on `D*_j`. -/
theorem ae_treatedMeasure : ∀ᵐ f ∂hX.treatedMeasure hL 𝔫 t O R,
    (∀ b, ‖LieSpace.val (f.1.1 b)‖ < P.δ' n) ∧
      ∀ (m : Fin P.depth) (b), 𝔫.g (P.oldOrder n + m) * ‖LieSpace.val (f.1.2.1 m b)‖ <
        P.δ' (P.oldOrder n + m) := by
  have h₁ := ae_restrict_mem (μ := volume.withDensity fun B : hX.boxVariableBonds hL R → _ ↦
    ∏ b, ENNReal.ofReal (haarDensity 𝔫.cubeTest.hG (B b)))
    (measurableSet_forall_norm_val_lt 𝔫.cubeTest.hG (hX.boxVariableBonds hL R) 1 (P.δ' n))
  have h₂ (m : Fin P.depth) : ∀ᵐ B ∂ℓ.stageVariableMeasure P X 𝔫 (P.oldOrder n + m)
      (hX.isActive.oldOrder_add_lt m.2), ∀ b, 𝔫.g (P.oldOrder n + m) * ‖LieSpace.val (B b)‖ <
        P.δ' (P.oldOrder n + m) :=
    Measure.ae_smul_measure (ae_restrict_mem (measurableSet_forall_norm_val_lt ..)) _
  simp only [one_mul] at h₁
  have h₃ := (Measure.quasiMeasurePreserving_fst (ν := Measure.pi fun m : Fin P.depth ↦
    ℓ.cplVariableMeasure X 𝔫 (P.oldOrder n + m) (hX.isActive.oldOrder_add_lt m.2)
      (t (P.oldOrder n + m)))).ae (ae_all_iff.2 fun m ↦ (Measure.quasiMeasurePreserving_eval
        (fun m : Fin P.depth ↦ ℓ.stageVariableMeasure P X 𝔫 (P.oldOrder n + m)
          (hX.isActive.oldOrder_add_lt m.2)) m).ae (h₂ m))
  exact Measure.quasiMeasurePreserving_fst.ae
    ((Measure.quasiMeasurePreserving_fst.ae h₁).and (Measure.quasiMeasurePreserving_snd.ae h₃))

/-! ### The disjoint union over the signed permutations -/

/-- **The measure of the integral over a component** (Core, `def:component-measure`): on the
disjoint union of the spaces for the signed permutations `r`, the measure `dμ^r_X/384` on each
(`card_signedPerm`). -/
def treatedMeasureMean : Measure (Σ R, hX.TreatedVariables hL 𝔫 O R) :=
  Measure.sigma fun R ↦
    (Fintype.card (SignedPerm (Fin 4)) : ℝ≥0)⁻¹ • hX.treatedMeasure hL 𝔫 t O R

/-- **The integral over the disjoint union is the mean over the signed permutations** `r` of the
integrals with respect to `μ^r_X`. -/
theorem lintegral_treatedMeasureMean (f : (Σ R, hX.TreatedVariables hL 𝔫 O R) → ℝ≥0∞) :
    ∫⁻ x, f x ∂hX.treatedMeasureMean hL 𝔫 t O =
      (Fintype.card (SignedPerm (Fin 4)) : ℝ≥0∞)⁻¹ *
        ∑ R, ∫⁻ x, f ⟨R, x⟩ ∂hX.treatedMeasure hL 𝔫 t O R := by
  rw [treatedMeasureMean, Measure.lintegral_sigma, tsum_fintype, mul_sum]
  refine sum_congr rfl fun R _ ↦ ?_
  rw [lintegral_smul_measure, ENNReal.smul_def, smul_eq_mul,
    ENNReal.coe_inv (Nat.cast_ne_zero.2 Fintype.card_ne_zero), ENNReal.coe_natCast]

instance : SigmaFinite (hX.treatedMeasureMean hL 𝔫 t O) := by
  unfold treatedMeasureMean
  infer_instance

end IsSmallOld

end Label

/-! ### The relation to the component forms of the terms -/

namespace Label

variable {ℓ : Label C n} {hk : n < C.k} (σ : ℓ.StepChoice hk) (hLR : 27 < 8 * C.L * C.R (n + 1))

/-- **The bonds `𝖡^out_X` of the last step of a label**: for a component `X` of `Z_{n+1}` of the
label which a step forms, a bond belongs to `componentOuterBonds` if and only if it is an outer bond
of the step and `X` is the component which it meets. -/
theorem mem_componentOuterBonds_step {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ (ℓ.step σ hLR).largeComponents) {b : Fin 4 × Site (C.cellNum n)} :
    b ∈ (ℓ.step σ hLR).componentOuterBonds X n n.lt_succ_self ↔
      C.unitBond n hk b ∈ σ.outerBonds σ.newΛ ∧ (ℓ.step σ hLR).bondComponent hk.le b = X := by
  have hZ : (ℓ.step σ hLR).Z (n + 1) ∩ (C.pi (n + 1) hk).unionSites X =
      (C.pi (n + 1) hk).unionSites X :=
    inter_eq_right.2 (unionSites_subset_Z_of_mem_largeComponents hX)
  have hΛ : b ∈ (ℓ.step σ hLR).componentOuterBonds X n n.lt_succ_self →
      b ∉ C.bondsWithin n hk.le ((C.r (n + 1) hk).unionSites σ.newΛ) := fun h ↦ by
    rw [← ℓ.step_Λ_succ σ hLR]
    exact disjoint_left.1 (disjoint_componentOuterBonds_bondsWithin ..) h
  have hb : b ∈ (ℓ.step σ hLR).componentOuterBonds X n n.lt_succ_self ↔
      b ∈ C.stepStarBonds n hk ((C.r (n + 1) hk).unionSites σ.region) ∧
        b ∈ C.bondsMeeting n hk.le ((C.pi (n + 1) hk).unionSites X) := by
    rw [componentOuterBonds, mem_inter, hZ, step_Ω_succ]
  rw [bondComponent_eq_iff n.le_succ hX, Scales.mem_unitStarBondsOut]
  exact ⟨fun h ↦ ⟨⟨(hb.1 h).1, hΛ h⟩, (hb.1 h).2⟩, fun h ↦ hb.2 ⟨h.1.1, h.2⟩⟩

end Label

namespace CoreTerm

open DensityTerm.ComponentForm

variable [CompactSpace G.carrier] [NeZero N] (t : CoreTerm C G n) (c : DensityConstants C G)
  {r : ℝ} {L : ℕ} {O : OldTestsConstants}
  {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {eMc : ℕ}
  {hk : n < C.k} (T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk)
  (Ω : t.label.newRegions hk) (R : Finset (C.s (n + 1) hk).Idx)
  (Λ : Finset (C.r (n + 1) hk).Idx)

/-- **The outer variables of a new term which belong to a component `X`** (`stepVarComponent`, the
fields of `X` in the component form of the new term) are those on the bonds `𝖡^out_X` of
`def:component-measure` for its label. -/
theorem stepVarComponent_outer_eq_iff_mem_componentOuterBonds
    (hΛ : (Label.StepChoice.ofCascade Ω R Λ).newΛ = Λ)
    {b : (Label.StepChoice.ofCascade Ω R Λ).outerBonds Λ} {X : Finset (C.pi (n + 1) hk).Idx}
    (hX : X ∈ (t.label.step (.ofCascade Ω R Λ) T.hLR).largeComponents) :
    t.stepVarComponent c T Ω R Λ (.inr (.inr b)) = X ↔ (C.unitBond n hk).symm b ∈
      (t.label.step (.ofCascade Ω R Λ) T.hLR).componentOuterBonds X n n.lt_succ_self := by
  rw [Label.mem_componentOuterBonds_step _ _ hX, Equiv.apply_symm_apply, hΛ]
  exact (and_iff_right b.2).symm

end CoreTerm

section Relation

variable [CompactSpace G.carrier] {ℓ : Label C n} {P : ROperationParams}
  {X : Finset (C.pi n ℓ.ord_le).Idx}

variable {t : DensityTerm C G n} {f : t.ComponentForm} {X : t.label.largeComponents}

/-- **An integral over the old fields of a treated component formed with the measure `μ_X`** (Core,
`def:component-measure`: "the integral `𝐓'_n(X)` of `thm:r-operation`(v) is formed with `μ_X`"): the
coordinates are the variables of `treatedMeasureMean`, for given old fields `point` and density
`dens` (the factors of the term in `X` which read the variables of the integral). -/
def DensityTerm.ComponentForm.ComponentIntegral.ofTreatedMeasure
    (hX : t.label.IsSmallOld P.toOperationParams X) (hL : 28 ≤ C.L) (𝔫 : StageNumbers C G)
    (T : ℕ → ℝ≥0∞) (O : t.label.OldRegionFields G P X)
    (point : (t.label.offBoxBonds P X → G.carrier) × (Σ R, hX.TreatedVariables hL 𝔫 O R) → f.Φ X)
    (measurable_point : Measurable point)
    (dens : (t.label.offBoxBonds P X → G.carrier) × (Σ R, hX.TreatedVariables hL 𝔫 O R) → ℝ≥0)
    (measurable_dens : Measurable dens) : f.ComponentIntegral P X where
  Coord := Σ R, hX.TreatedVariables hL 𝔫 O R
  ν := hX.treatedMeasureMean hL 𝔫 T O
  point := point
  measurable_point := measurable_point
  dens := dens
  measurable_dens := measurable_dens

/-- The mass of an integral formed with the measure `μ_X` is the mean over `r` of the integrals of
its density with respect to the measures `μ^r_X`. -/
theorem DensityTerm.ComponentForm.ComponentIntegral.mass_ofTreatedMeasure
    {hX : t.label.IsSmallOld P.toOperationParams X} {hL : 28 ≤ C.L} {𝔫 : StageNumbers C G}
    {T : ℕ → ℝ≥0∞} {O : t.label.OldRegionFields G P X}
    {point : (t.label.offBoxBonds P X → G.carrier) × (Σ R, hX.TreatedVariables hL 𝔫 O R) → f.Φ X}
    {measurable_point : Measurable point}
    {dens : (t.label.offBoxBonds P X → G.carrier) × (Σ R, hX.TreatedVariables hL 𝔫 O R) → ℝ≥0}
    {measurable_dens : Measurable dens} (W : t.label.offBoxBonds P X → G.carrier) :
    (ofTreatedMeasure hX hL 𝔫 T O point measurable_point dens measurable_dens).mass W =
      (Fintype.card (SignedPerm (Fin 4)) : ℝ≥0∞)⁻¹ *
        ∑ R, ∫⁻ x, dens (W, ⟨R, x⟩) ∂hX.treatedMeasure hL 𝔫 T O R :=
  hX.lintegral_treatedMeasureMean hL 𝔫 T O fun x ↦ (dens (W, x) : ℝ≥0∞)

end Relation

end WilsonLoop

end CoreLean
