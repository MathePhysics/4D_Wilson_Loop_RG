module

public import CoreLean.WilsonLoop.Core.ActionFluctuationField
public import CoreLean.WilsonLoop.Core.CurrentLocality
public import CoreLean.WilsonLoop.Core.DeviationBlockBounds
public import CoreLean.WilsonLoop.Core.FluctuationJacobianBound
public import CoreLean.WilsonLoop.Core.GridParentCentre
public import CoreLean.WilsonLoop.Core.StepCoordinateSetting
public import CoreLean.WilsonLoop.Core.StepOldData
public import CoreLean.WilsonLoop.Core.StepRemainder
public import CoreLean.WilsonLoop.GaugeGroup.TraceOpNorm

/-!
# The change of the action and the gauge fixing in a step

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`),
the part `𝐏_g` of the remainder of the fluctuation (`DomainSeq.stepActionRemainder`) is
`½ ⟨A, C^*Δ^{(n)}C A⟩ - g⁻² E(g; A)`, with the change of the action and the gauge fixing

`E(g; A) = A(U_n(e^{iB'(gA)}V^{(n)})) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})`

(`DomainSeq.stepActionChange`, `-g² E_g` in the proof of `lem:remainder-local`).  The step
`T₂E_g = -½ ⟨A, C^*Δ^{(n)}C A⟩` of the proof of `lem:remainder-local`(i), that is
`𝐏_g(1; A) = O(‖A‖³)` (`DomainSeq.isBigO_stepActionRemainder_one`,
`Core/StepActionChangeTaylor.lean`), rests on three facts on `E(1; ·)`:
* it vanishes at `A = 0` (here: from `B'(0) = 0`, the transports of `V^{(n)}` being trivial, and
  `A(U_n(V_o)) = A(U_{n+1})` for the data `V_o` of the old sequence, the remark after
  `def:step-setting`, `Core/StepOldData.lean`);
* it is real analytic at `0` (`Core/StepActionChangeAnalytic.lean`);
* its Taylor polynomial of degree two at `0` is `½ ⟨A, C^*Δ^{(n)}C A⟩`
  (`Core/StepActionChangeTaylor.lean`: the part of the first order vanishes, `0` being a local
  minimum; the part of the second order is the form of the unit lattice, by the chain rule).

## Main definitions

* `DomainSeq.stepFineMove`: a function on `𝖻(𝒪)` as a move of the field of the layer `n`, zero
  off `𝖻(𝒪)`.
* `DomainSeq.stepMove`: the move `B'(gA)` of the field of the layer `n`, on the bonds of
  `T^{(n)}`.
* `DomainSeq.stepActionChange`: `E(g; A)`.
* `DomainSeq.IsStepCoordinateSetting`: `V^{(n)}` is a setting of the coordinates of the step.
* `DomainSeq.IsSmallStepData`: a step with small data, the regime of `lem:remainder-local`(i).

## Main statements

* `DomainSeq.stepMovedField_eq_expChart_mul`, `DomainSeq.stepOldBackground_eq_orderBackground`: the
  moved field is `e^{iB'}V^{(n)}`, and `U_n(e^{iB'}V^{(n)})` is the minimal configuration of the
  old sequence for the moved data `oldMovedData` of `prop:action-fluctuation`.
* `DomainSeq.exists_isStepCoordinateSetting`: `V^{(n)}` is a setting of the coordinates of the
  step with small data (`prop:unit-linearising`(iv)).
* `DomainSeq.stepMove_zero`, `DomainSeq.IsStepSetting.stepGaugeFixing_zero`: `B'(0) = 0` and
  `𝐆(Γ_{n+1}, V^{(n)}) = 0` at a step.
* `DomainSeq.IsSmallStepData.stepActionChange_zero`: `E(g; 0) = 0` for a step with small data.
* `DomainSeq.exists_isSmallStepData`: for `ε₁` small the data of a step are small.
* `DomainSeq.exists_stepActionChange_regime`: for `ε₁` small the data of a step are small, and
  there is a field of the moves of `prop:action-fluctuation` (`exists_isStepMoveField`).
* `DomainSeq.exists_stepActionChange_one_zero`: `E(1; 0) = 0`.

## Implementation notes

* **The value at `0`.**  `A(U_n(V_o)) = A(U_{n+1})`, `V_o` the data of the old sequence with
  `M^n(U_{n+1})` on the layer `n`: `U_{n+1}` is critical for the old sequence and these data, which
  are regular (the remark after `def:step-setting`,
  `IsStepSetting.action_orderBackground_update_eq`).  The Core reads it from
  `prop:action-fluctuation` at `B' = 0`; the route here does not need the field of the moves.
* **The Taylor polynomial.**  In the Core, `T₂E_g = -½ ⟨A, C^*Δ^{(n)}C A⟩` follows from
  `eq:fluctuation-weight` and the explicit remainder `eq:fluctuation-remainder`, whose terms with
  the factor `g⁻²` vanish to the third order (`prop:action-fluctuation`,
  `prop:unit-linearising`, the expansion of the gauge-fixing function after `def:unit-form`).
  Here `𝐏_g` is defined by `eq:fluctuation-weight`, and the statement is that of the Taylor
  polynomial of `E(1; ·)`, in the first and the second derivative at `0`
  (`Core/StepActionChangeTaylor.lean`).

## References

* Core, `def:step-setting`, `def:fluctuation-remainder`, `eq:fluctuation-weight`,
  `prop:action-fluctuation`, `lem:remainder-local`, `thm:fluctuation-coordinates`,
  `prop:unit-linearising`, `def:unit-form`, `def:axial-gauge`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

/-! ### The moves carried by `𝖻(𝒪)` -/

section FineMove

variable {G : GaugeGroup N} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
  (D : DomainSeq S e he R) (hG : G.LieInput) (n : ℕ) (hn : n + 1 ≤ S.k)

/-- **A bond of `𝖻'` as a bond of `T^{(n)}`**: the bonds `𝖻'` of the coordinates of the step
(`fine`) are bonds of the unit lattice `T^{(n+1)}_{L^{-1}}`, of side `L · cellNum (n + 1)`, which
is `T^{(n)}` (`Scales.L_mul_cellNum_succ`). -/
def stepFineBond (b : (D.stepCoordinateSets n hn).fine) : Fin 4 × Site (S.cellNum n) :=
  ((b : Fin 4 × Site (S.L * S.cellNum (n + 1))).1,
    (b : Fin 4 × Site (S.L * S.cellNum (n + 1))).2.cast (S.L_mul_cellNum_succ (by omega)))

theorem stepFineBond_injective : Function.Injective (D.stepFineBond n hn) := by
  rintro ⟨⟨μ, x⟩, hx⟩ ⟨⟨ν, y⟩, hy⟩ h
  simp only [stepFineBond, Prod.mk.injEq, Site.cast_inj] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

/-- A bond of `T^{(n)}` is a bond of `𝖻'` exactly when its cast to `T^{(n+1)}_{L^{-1}}` is in
`𝖻'`. -/
theorem exists_stepFineBond_eq_iff (b : Fin 4 × Site (S.cellNum n)) :
    (∃ c, D.stepFineBond n hn c = b) ↔
      (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega)).symm) ∈
        (D.stepCoordinateSets n hn).fine := by
  constructor
  · rintro ⟨⟨⟨μ, x⟩, hx⟩, rfl⟩
    simpa [stepFineBond, Site.cast_cast] using hx
  · intro h
    exact ⟨⟨_, h⟩, by simp [stepFineBond, Site.cast_cast]⟩

/-- **A function on `𝖻(𝒪)` as a move of the field of the layer `n`** (Core,
`prop:action-fluctuation`: "`V_n = e^{iB'}V^{(n)}` on `𝖻(𝒪)` and `V_n = V^{(n)}` on the other bonds
of `T^{(n)}`"): the function `Y` on the bonds `𝖻'` of the coordinates of the step, extended by `0`
along `stepFineBond` (`Function.ExtendByZero.linearMap`). -/
def stepFineMove :
    ((D.stepCoordinateSets n hn).fine → LieSpace hG) →ₗ[ℝ]
      (Fin 4 × Site (S.cellNum n) → LieSpace hG) :=
  Function.ExtendByZero.linearMap ℝ (LieSpace hG) (D.stepFineBond n hn)

@[simp]
theorem stepFineMove_apply_stepFineBond (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG)
    (c : (D.stepCoordinateSets n hn).fine) :
    D.stepFineMove hG n hn Y (D.stepFineBond n hn c) = Y c :=
  (D.stepFineBond_injective n hn).extend_apply _ _ c

theorem stepFineMove_apply (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG)
    (b : Fin 4 × Site (S.cellNum n)) :
    D.stepFineMove hG n hn Y b =
      if h : (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega)).symm) ∈
        (D.stepCoordinateSets n hn).fine then Y ⟨_, h⟩ else 0 := by
  split_ifs with h
  · obtain ⟨c, rfl⟩ := (D.exists_stepFineBond_eq_iff n hn b).2 h
    rw [stepFineMove_apply_stepFineBond]
    congr 1
    ext : 1
    simp [stepFineBond, Site.cast_cast]
  · exact Function.extend_apply' _ _ _ (mt (D.exists_stepFineBond_eq_iff n hn b).1 h)

/-- **A function on `𝖻(𝒪)`, extended by `0`, is a move of the layer `n`** (`IsLevelMove`, Core
`prop:action-fluctuation`): it vanishes off the bonds meeting `Ω_{n+1}`, whose first ends lie in
`Ω_n`. -/
theorem isLevelMove_stepFineMove [NeZero R] (Y : (D.stepCoordinateSets n hn).fine → LieSpace hG) :
    D.IsLevelMove n (by omega) (D.stepFineMove hG n hn Y) :=
  D.isLevelMove_of_forall_notMem (by omega) fun b hb ↦ by
    have h : (b.1, b.2.cast (S.L_mul_cellNum_succ (by omega)).symm) ∉
        (D.stepCoordinateSets n hn).fine :=
      fun h ↦ hb ((D.unitBond_mem_fine_stepCoordinateSets_iff hn).1 h)
    rw [stepFineMove_apply, dite_eq_right h]

end FineMove

/-! ### The moves of the field of the layer `n` -/

section Moves

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
  (hG : G.LieInput) (𝔱 : TransportRule G S) (a₀v a₁v : ℝ) (n : ℕ) (hn : n + 1 ≤ S.k)
  (V : Data G S)

/-- **The move `B'(gA)` of the coordinates on the bonds of `T^{(n)}`** (Core,
`eq:fluctuation-coordinates`): the function `B'_W(gA)` of `thm:fluctuation-coordinates`
(`linearisedField`) on the bonds `𝖻'` of the step, moved to `T^{(n)}` (`stepFineMove`). -/
def stepMove (g : ℝ) (A : D.StepFluct hG n hn) : Fin 4 × Site (S.cellNum n) → LieSpace hG :=
  D.stepFineMove hG n hn (linearisedField hG r S.L (D.stepCoordinateSets n hn)
    (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig (g • A))

/-- **The move of the coordinates is a move of the layer `n`** (`IsLevelMove`, Core
`prop:action-fluctuation`: `B'` lives on `𝖻(𝒪)`). -/
theorem isLevelMove_stepMove [NeZero R] (g : ℝ) (A : D.StepFluct hG n hn) :
    D.IsLevelMove n (by omega) (D.stepMove hr hG 𝔱 a₀v a₁v n hn V g A) :=
  D.isLevelMove_stepFineMove hG n hn _

/-- **The moved field is `e^{iB'}V^{(n)}`** (Core, `eq:fluctuation-weight`): the field of the
coordinates (`stepMovedField`) is `e^{iB'(gA)}` (`GField.expChart`, `B'(gA)` the move
`stepMove`) times `V^{(n)}`. -/
theorem stepMovedField_eq_expChart_mul (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A =
      GField.expChart (D.stepMove hr hG 𝔱 a₀v a₁v n hn V g A) *
        evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V := by
  funext μ x
  rw [stepMovedField, GField.cast_apply_eq, Pi.mul_apply, Pi.mul_apply, GField.expChart_apply,
    stepMove, stepFineMove_apply]
  by_cases h : (μ, x.cast (S.L_mul_cellNum_succ (by omega)).symm) ∈
      (D.stepCoordinateSets n hn).fine
  · rw [GField.glue_of_mem h, dite_eq_left h, fluctCoord_apply, stepReference, GField.cast_apply_eq,
      Site.cast_cast, Site.cast_rfl]
  · rw [GField.glue_of_notMem h, dite_eq_right h, LieSpace.expChart_zero, one_mul, stepReference,
      GField.cast_apply_eq, Site.cast_cast, Site.cast_rfl]

/-- **`U_n(e^{iB'}V^{(n)})` is the minimal configuration of the old sequence for the moved data**
(`oldMovedData` at the base `U_{n+1}` and the move `B'(gA)`). -/
theorem stepOldBackground_eq_orderBackground (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V g A =
      D.orderBackground hr hG 𝔱 a₀v a₁v n (oldMovedData hr hG n (by omega) V
        (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V)
        (D.stepMove hr hG 𝔱 a₀v a₁v n hn V g A)) := by
  rw [stepOldBackground, stepMovedField_eq_expChart_mul]
  rfl

/-- **The change `E(g; A)` of the action and the gauge fixing** (Core, `eq:fluctuation-weight`;
`-g² E_g` in the proof of `lem:remainder-local`):
`A(U_n(e^{iB'(gA)}V^{(n)})) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})`. -/
def stepActionChange (g : ℝ) (A : D.StepFluct hG n hn) : ℝ :=
  (CoreLean.action (D.stepOldBackground hr hG 𝔱 a₀v a₁v n hn V g A).toConfig).re -
    (CoreLean.action (D.stepBackground hr hG 𝔱 a₀v a₁v V)).re +
    D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A

/-- **`E(g; A)` in the minimal configurations**: the action of the minimal configuration of the
old sequence for the data with the moved field on the layer `n` (`orderBackground`), less that of
`U_{n+1}` (`stepBackgroundField`), plus `𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})`. -/
theorem stepActionChange_eq_orderBackground (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V g A =
      (CoreLean.action (D.orderBackground hr hG 𝔱 a₀v a₁v n
          (Function.update V n (D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A))).toConfig).re -
        (CoreLean.action (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V).toConfig).re +
        D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A :=
  rfl

/-- **`𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)}) ≥ 0`** (`TransportRule.gaugeFixingFunction_nonneg`). -/
theorem stepGaugeFixing_nonneg (g : ℝ) (A : D.StepFluct hG n hn) :
    0 ≤ D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g A :=
  𝔱.gaugeFixingFunction_nonneg n hn _ _

variable [NeZero N] [NeZero R] in
/-- `𝐏_g(g; A) = ½ ⟨A, C^*Δ^{(n)}C A⟩ - g⁻² E(g; A)` (`stepActionRemainder`). -/
theorem stepActionRemainder_eq_sub_stepActionChange (g : ℝ) (A : D.StepFluct hG n hn) :
    D.stepActionRemainder hr hG 𝔱 a₀v a₁v n hn V g A =
      D.stepGaussForm hr hG 𝔱 a₀v a₁v n hn V A / 2 -
        (g ^ 2)⁻¹ * D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V g A :=
  rfl

/-- **`V^{(n)}` is a setting of the coordinates of the step** (Core, `prop:unit-linearising`(iv),
the case of a step of `thm:fluctuation-coordinates`): the field `V^{(n)} = M^n(U_{n+1})` on the
unit lattice of `T^{(n+1)}` (`stepReference`) forms a setting of the coordinates of `𝖻(Ω_{n+1})`,
`𝖼(Ω_{n+1})` (`stepCoordinateSets`), with itself as the fixed field.  It holds in the setting of a
step with small data (`exists_isStepCoordinateSetting`). -/
def IsStepCoordinateSetting : Prop :=
  IsCoordinateSetting G r (D.stepCoordinateSets n hn)
    (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig
    (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig

variable {hr D hG 𝔱 a₀v a₁v n hn V}

/-- A setting of the coordinates of the step is a setting of the coordinates. -/
theorem IsStepCoordinateSetting.isCoordinateSetting
    (hS : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V) :
    IsCoordinateSetting G r (D.stepCoordinateSets n hn)
      (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig
      (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig :=
  hS

/-- **`B'(0) = 0`** at a step whose field `V^{(n)}` is a setting of the coordinates
(`IsCoordinateSetting.linearisedForm_zero`). -/
theorem stepMove_zero
    (hS : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V) (g : ℝ) :
    D.stepMove hr hG 𝔱 a₀v a₁v n hn V g 0 = 0 := by
  have h0 := hS.isCoordinateSetting.linearisedForm_zero (hG := hG) hr S.odd_L
    (by have := S.three_le_cellNum_succ hn; omega)
  simp only [stepMove, smul_zero, linearisedField_eq_lieRestrict, h0, map_zero]

/-- **The moved field at `A = 0` is `V^{(n)}`** (`stepMove_zero`). -/
theorem stepMovedField_zero
    (hS : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V) (g : ℝ) :
    D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g 0 =
      evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V := by
  rw [stepMovedField_eq_expChart_mul, stepMove_zero hS]
  ext
  simp [LieSpace.expChart_zero]

end Moves

/-! ### The value at `A = 0` -/

section Zero

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R} {hG : G.LieInput}
  {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S}
  {ε₁ : ℝ}

omit [NeZero N] in
/-- **The transports of `V^{(n)}` in the blocks of `Ω_{n+1}` are `id`** (Core, the remark after
`def:step-setting`: "`V^{(n)}(y, x) = id` for `y ∈ Γ_{n+1}`"): in the setting of a step with
`L ≤ M_c` and `ε₁ ≤ a^v_1`, `U_{n+1}` is in the axial gauge of the rule
(`IsStepSetting.isAxialGauge_stepBackgroundField`), so the transport of `M^n(U_{n+1})` to a point
of `T^{(n)}` whose block of order one has its centre in `Ω_{n+1}` is `id`
(`IsAxialGauge.transport_fieldAverage_eq_one`). -/
theorem IsStepSetting.transport_evaluationField_eq_one [NeZero R]
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    {z : Site (S.cellNum n)}
    (hz : (S.cells (n + 1) hn).centre
      (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) z) ∈ D.Ω (n + 1)) :
    𝔱.transport n hn (evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V) z = 1 := by
  have hz' : (S.cells n (by omega)).centre z ∈ D.Ω (n + 1) :=
    ((D.isUnion_cells hn).centre_mem_iff_centre_parent_mem
      (S.cells_side_dvd_cells _ hn n.le_succ) z).2 hz
  rw [evaluationField_eq_fieldAverage,
    (hset.isAxialGauge_stepBackgroundField hLMc hε₁ 𝔱).transport_fieldAverage_eq_one hn hz']

/-- **The gauge-fixing function vanishes at `V^{(n)}`** (Core, the proof of `lem:remainder-local`,
"At the background `Σ_y G_y(A) = 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})`, the transports of `V^{(n)}` being
`id`"): in the setting of a step with `L ≤ M_c` and `ε₁ ≤ a^v_1`, the transports of
`M^n(U_{n+1})` to the points of the blocks of `Γ_{n+1}` are `id`
(`IsStepSetting.transport_evaluationField_eq_one`). -/
theorem IsStepSetting.gaugeFixingFunction_evaluationField [NeZero R]
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v) :
    𝔱.gaugeFixingFunction n hn ((S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)))
      (evaluationField hr D univ hG 𝔱 a₀v a₁v n hn V) = 0 := by
  refine sum_eq_zero fun z hz ↦ ?_
  rw [hset.transport_evaluationField_eq_one hLMc hε₁
    (CubeGrid.mem_pointsIn.1 (Scales.mem_offCentrePoints.1 hz).1)]
  simp [ntr_one]

/-- **`𝐆(Γ_{n+1}, V^{(n)}) = 0`**: the gauge-fixing function of a step at `A = 0`
(`stepMovedField_zero`, `IsStepSetting.gaugeFixingFunction_evaluationField`). -/
theorem IsStepSetting.stepGaugeFixing_zero [NeZero R]
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) (hLMc : S.L ≤ Mc) (hε₁ : ε₁ ≤ a₁v)
    (hS : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V) (g : ℝ) :
    D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g 0 = 0 := by
  rw [stepGaugeFixing, stepMovedField_zero hS, hset.gaugeFixingFunction_evaluationField hLMc hε₁]

end Zero

/-! ### The field `V^{(n)}` is a setting of the coordinates -/

section Setting

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

variable (G) in
/-- **`V^{(n)}` is a setting of the coordinates of the step** (Core, `prop:unit-linearising`(iv),
the case of a step of `thm:fluctuation-coordinates`): there is a number `β > 0`, depending on
`L`, `G` and `r` only, such that in the setting of a step with `L ≤ M_c` and
`max(B₃, 0) ε₁ ≤ β`, for every rule, the field `V^{(n)} = M^n(U_{n+1})` forms a setting of the
coordinates of `𝖻(Ω_{n+1})`, `𝖼(Ω_{n+1})` with itself as the fixed field.

`U_{n+1}` lies in `𝔘(max(B₃, 0) ε₁)` (`IsStepSetting.mem_regularFields_max_stepBackgroundField`)
and has the data `V`; so `V^{(n)}` forms a setting with the data `V_n` as the fixed field
(`exists_isCoordinateSetting_fieldAverage`), and `V^{(n)}` is `V_n` on the fixed bonds. -/
theorem exists_isStepCoordinateSetting (r : ℝ) (L : ℕ) :
    ∃ β > (0 : ℝ), ∀ (hr : G.IsLogRadius r) (hG : G.LieInput) {S : Scales}, S.L = L →
      ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
        {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc → ε₁ ≤ a₁v →
        max B₃ 0 * ε₁ ≤ β → ∀ 𝔱 : TransportRule G S,
        D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V := by
  obtain ⟨β, hβ, hcs⟩ := exists_isCoordinateSetting_fieldAverage G r L
  refine ⟨β, hβ, fun hr hG S hSL e he R _ D a₀v a₁v B₃ Mc n hn V ε₁ hset hLMc hε₁ hβ' 𝔱 ↦ ?_⟩
  have hmin := hset.isMinimal_stepBackgroundField hLMc hε₁ 𝔱
  have h := hcs hr hSL D (hset.two_mul_L_le hLMc) hn (fun _ _ ↦ subset_univ _) hG
    hset.max_mul_nonneg hβ' (hset.mem_regularFields_max_stepBackgroundField hLMc 𝔱) hmin.1.2
  rw [SupportField.extend_restrict_univ] at h
  exact h.mono subset_rfl subset_rfl fun b hb ↦ (h.eq_fixed b hb).symm

end Setting

/-! ### The regime of a step with small data -/

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

section Regime

variable {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ}
  {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S} {ε₁ : ℝ}

variable (hr D hG 𝔱 a₀v a₁v B₃ Mc n hn V ε₁) in
/-- **A step with small data** (Core, `def:step-setting` with `ε₁` small: the hypotheses of the
proof of `lem:remainder-local`(i)): the setting of a step of the order `n` (`IsStepSetting`), with
`L ≤ M_c` and `ε₁ ≤ a^v_1`, in which `thm:minimiser` holds for the old sequence (`D.truncate n`),
the field `V^{(n)}` is a setting of the coordinates for the rule `𝔱` (`IsStepCoordinateSetting`,
`prop:unit-linearising`(iv)), and `2 max(B₃, 0) ε₁ ≤ c₂` (`regAvgSmallConst`): the smallness of
`prop:regular-averages`(ii) at which the transports `V^{(n)}(y, x)`, `y ∈ Γ_{n+1}`, of
`def:unit-form` are defined at the background, and at which the data of the old sequence are
regular (the remark after `def:step-setting`).  It holds for `ε₁` small
(`exists_stepActionChange_regime`). -/
structure IsSmallStepData : Prop where
  /-- The setting of a step (`def:step-setting`). -/
  isStepSetting : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁
  /-- `L ≤ M_c`. -/
  L_le : S.L ≤ Mc
  /-- `ε₁ ≤ a^v_1`. -/
  le_a₁v : ε₁ ≤ a₁v
  /-- `thm:minimiser` holds for the old sequence. -/
  minimalOrbit_truncate : MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃
  /-- `V^{(n)}` is a setting of the coordinates (`prop:unit-linearising`(iv)). -/
  isStepCoordinateSetting : D.IsStepCoordinateSetting hr hG 𝔱 a₀v a₁v n hn V
  /-- `2 max(B₃, 0) ε₁ ≤ c₂` (`prop:regular-averages`(ii), `def:unit-form`). -/
  two_mul_le : 2 * (max B₃ 0 * ε₁) ≤ regAvgSmallConst G r S.L

/-- In a step with small data, `max(B₃, 0) ε₁ ≤ c₂`. -/
theorem IsSmallStepData.max_mul_le (h : D.IsSmallStepData hr hG 𝔱 a₀v a₁v B₃ Mc n hn V ε₁) :
    max B₃ 0 * ε₁ ≤ regAvgSmallConst G r S.L := by
  linarith [h.two_mul_le, h.isStepSetting.max_mul_nonneg]

/-- **`E(g; 0) = 0`** for a step with small data (Core, the proof of `lem:remainder-local`(i):
`T₂` removes no constant from `E_g`): at `A = 0` the moved field is `V^{(n)}`
(`stepMovedField_zero`), so that `U_n(e^{iB'}V^{(n)})` is the minimal configuration `U_n(V_o)` of
the old sequence for the data `V_o` with `M^n(U_{n+1})` on the layer `n`, which has the action of
`U_{n+1}` (`IsStepSetting.action_orderBackground_update_eq`, the remark after `def:step-setting`),
and the gauge-fixing function vanishes (`IsStepSetting.stepGaugeFixing_zero`). -/
theorem IsSmallStepData.stepActionChange_zero
    (h : D.IsSmallStepData hr hG 𝔱 a₀v a₁v B₃ Mc n hn V ε₁) (g : ℝ) :
    D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V g 0 = 0 := by
  rw [stepActionChange, stepOldBackground, stepMovedField_zero h.isStepCoordinateSetting,
    evaluationField_eq_fieldAverage,
    h.isStepSetting.action_orderBackground_update_eq h.L_le h.le_a₁v h.minimalOrbit_truncate
      h.max_mul_le (by omega) 𝔱 𝔱,
    h.isStepSetting.stepGaugeFixing_zero h.L_le h.le_a₁v h.isStepCoordinateSetting, stepBackground,
    sub_self, add_zero]

end Regime

/-- **The data of a step are small for `ε₁` small** (Core, `def:step-setting` with `ε₁` small:
the hypotheses of the proof of `lem:remainder-local`(i)): for every `L` and the logarithm radius
`r_G` and the numbers `a^v_0, a^v_1 > 0` and `B₃` of `thm:minimiser` there is a bound `ε₀ > 0` on
`ε₁` with the following property.  In the setting of a step of the order `n` with `L ≤ M_c` and
`ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, the data are small
(`IsSmallStepData`) for every rule: `ε₁ ≤ a^v_1`, `V^{(n)}` is a setting of the coordinates
(`exists_isStepCoordinateSetting`, `prop:unit-linearising`(iv)), and `2 max(B₃, 0) ε₁ ≤ c₂`. -/
theorem exists_isSmallStepData (hG : G.LieInput) (L : ℕ) :
    ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₁v → ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {Mc n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ → S.L ≤ Mc →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ → ∀ 𝔱 : TransportRule G S,
        D.IsSmallStepData hr hG 𝔱 a₀v a₁v B₃ Mc n hn V ε₁ := by
  intro r hr a₀v a₁v B₃ ha₁
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · exact ⟨1, one_pos, fun {S} hSL ↦ absurd hSL S.L_pos.ne'⟩
  obtain ⟨β, hβ, hcs⟩ := exists_isStepCoordinateSetting G r L
  have hc₂ := regAvgSmallConst_pos (G := G) hr.pos hL
  set β' := min β (regAvgSmallConst G r L / 2)
  have hβ'0 : 0 < β' := lt_min hβ (half_pos hc₂)
  refine ⟨min a₁v (β' / (max B₃ 0 + 1)), lt_min ha₁ (div_pos hβ'0 (by positivity)),
    fun {S} hSL {e he R} _ {D Mc n} hn {V ε₁} hset hLM hold hε 𝔱 ↦ ?_⟩
  have hε₁a : ε₁ ≤ a₁v := hε.trans (min_le_left _ _)
  have hβ'' : max B₃ 0 * ε₁ ≤ β' := by
    have h₀ := hset.nonneg
    have h₁ : ε₁ ≤ β' / (max B₃ 0 + 1) := hε.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h₁
    nlinarith [le_max_right B₃ 0]
  refine ⟨hset, hLM, hε₁a, hold,
    hcs hr hG hSL hn hset hLM hε₁a (hβ''.trans (min_le_left _ _)) 𝔱, ?_⟩
  have := hβ''.trans (min_le_right _ _)
  rw [hSL]
  linarith

/-- **The regime of a step with small data** (Core, `def:step-setting` with `ε₁` small: the
hypotheses of the proof of `lem:remainder-local`(i)): for a connected `G` and `L ≥ 28` there are a
block size `M_c` and numbers `B₆`, `δ`, depending on `L` and `G` only, such that for the logarithm
radius `r_G` and the numbers `a^v_0, a^v_1 > 0` and `B₃` of `thm:minimiser` there are a radius
`a₈ > 0` and a bound `ε₀ > 0` on `ε₁` with the following property.  In the setting of a step of
the order `n` with `ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, for every rule,
the data are small (`IsSmallStepData`; the coordinate setting from
`exists_isStepCoordinateSetting`), and there is a field `𝓗` of the moves of
`prop:action-fluctuation` at `U_{n+1}` on the polydisc of the radius `a₈`
(`exists_isStepMoveField`). -/
theorem exists_stepActionChange_regime [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∃ B₆ δ : ℝ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v →
      0 < a₁v → ∃ a₈ > (0 : ℝ), ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ → ∀ 𝔱 : TransportRule G S,
        D.IsSmallStepData hr hG 𝔱 a₀v a₁v B₃ Mc n hn V ε₁ ∧
          ∃ 𝓗, D.IsStepMoveField hr hG a₀v a₁v n (by omega) V
            (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V) a₈ B₆ δ 𝓗 := by
  obtain ⟨Mc, B₆, -, δ, -, hP⟩ := exists_isStepMoveField hG hL
  refine ⟨max Mc L, B₆, δ, fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨a₈, ha₈, ε₀P, hε₀P, hP⟩ := hP hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_isSmallStepData hG L hr a₀v a₁v B₃ ha₁
  refine ⟨a₈, ha₈, min ε₀P ε₀, lt_min hε₀P hε₀,
    fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε 𝔱 ↦ ?_⟩
  have hLM : S.L ≤ max Mc L := hSL ▸ le_max_right _ _
  have h := hsmall hSL hn hset hLM hold (hε.trans (min_le_right _ _)) 𝔱
  exact ⟨h, hP hSL hn (hset.mono_blockSize (le_max_left _ _)) hold (hε.trans (min_le_left _ _))
    (hset.isMinimal_stepBackgroundField hLM h.le_a₁v 𝔱)⟩

/-- **`E(1; 0) = 0`** (Core, the proof of `lem:remainder-local`(i): `T₂` removes no constant from
`E_g`): for every `L` there is a block size `M_c` such that for the logarithm radius `r_G` and the
numbers `a^v_0, a^v_1 > 0` and `B₃` of `thm:minimiser` there is a bound `ε₀ > 0` on `ε₁` with the
following property.  In the setting of a step of the order `n` with `ε₁ ≤ ε₀`, in which
`thm:minimiser` holds for the old sequence, `E(1; 0) = 0` for every rule
(`IsSmallStepData.stepActionChange_zero`, in the regime of `exists_isSmallStepData`). -/
theorem exists_stepActionChange_one_zero (hG : G.LieInput) (L : ℕ) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ 𝔱 : TransportRule G S, D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V 1 0 = 0 := by
  refine ⟨L, fun {r} hr a₀v a₁v B₃ ha₁ ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h⟩ := exists_isSmallStepData hG L hr a₀v a₁v B₃ ha₁
  exact ⟨ε₀, hε₀, fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε 𝔱 ↦
    (h hSL hn hset hSL.le hold hε 𝔱).stepActionChange_zero 1⟩

end DomainSeq

end CoreLean.WilsonLoop
