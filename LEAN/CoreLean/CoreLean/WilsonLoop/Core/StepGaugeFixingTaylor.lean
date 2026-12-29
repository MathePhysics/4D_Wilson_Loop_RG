module

public import CoreLean.ZoneRegular
public import CoreLean.WilsonLoop.Core.MeanTransportUnit
public import CoreLean.WilsonLoop.Core.StepActionChangeAnalytic
public import CoreLean.WilsonLoop.Core.UnitGaugeFixingExpansion
public import CoreLean.WilsonLoop.Core.UnitLinearisingSecondOrder
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Calculus.ContDiff.RestrictScalars

/-!
# The gauge fixing of a step to the second order

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`),
the gauge fixing `A ↦ 𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})` of the moved field
(`DomainSeq.stepGaugeFixing`) vanishes at `A = 0`, where the transports of `V^{(n)}` are `id`
(`U_{n+1}` being in the axial gauge), and is nonnegative: `A = 0` is a minimum, so that the
derivative vanishes there.  Its part of the second order is the gauge-fixing form `𝐆^{(2)}` of the
unit lattice at `C A` (the remark after `def:unit-form`): with
`Z = (1/i) log (e^{iB}V^{(n)})(y, x) = B̃(y, x) + O(B²)`, an element of `𝔤`,
`1 - Re tr e^{iZ} = ½ tr Z² + O(Z³)`, and `B = B'(A) = C A + O(A²)`.

## Main statements

* `DomainSeq.IsSmallStepData.contDiffAt_stepGaugeFixing`: the gauge fixing is of class `C²` at
  `0`, for the mean rule.
* `DomainSeq.IsSmallStepData.fderiv_stepGaugeFixing_zero`: its derivative at `0` vanishes.
* `DomainSeq.IsSmallStepData.stepGaugeFixing_eventuallyEq`: near `0` it is the real part of the
  gauge-fixing function of the unit lattice (`unitGaugeFixing`) at `V^{(n)}`, `Γ_{n+1}` and the
  move `B'(A)`.
* `DomainSeq.IsSmallStepData.fderiv_fderiv_stepGaugeFixing_zero`: its second derivative at `0` on
  the diagonal is `𝐆^{(2)}(C A)`.

## Implementation notes

* **Holomorphy.**  The transports of the blocks are holomorphic in the move at `V^{(n)}` because
  `V^{(n)}` lies in the domain of the mean of the radius `ϱ_m/2 < 2^{-10}`
  (`IsSmallStepData.meanDomainAt_stepReference`, `Config.HasC2BlockTransports.of_meanDomainAt`),
  not through `Config.HasBlockMeanTransports`, an open ball which `ϱ_m = 2^{-10}` does not give.

## References

* Core, `def:unit-form`(i) and the remark after it, `eq:unit-gauge-fixing`,
  `eq:gauge-fixing-function`, `def:group-mean`, `lem:group-mean`, `lem:remainder-local`(i).
-/

@[expose] public section

open Finset Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r}
  {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {D : DomainSeq S e he R}
  {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ} {Mc n : ℕ} {hn : n + 1 ≤ S.k}
  {V : Data G S} {ε₁ : ℝ}

/-- **`A = 0` is a minimum of the gauge fixing** of a step with small data, for every rule and
every `g`: `𝐆 ≥ 0` (`stepGaugeFixing_nonneg`) vanishes at `0` (`IsStepSetting.stepGaugeFixing_zero`,
the transports of `V^{(n)}` being `id`). -/
theorem IsSmallStepData.isMinOn_stepGaugeFixing
    (h : D.IsSmallStepData hr hG 𝔱 a₀v a₁v B₃ Mc n hn V ε₁) (g : ℝ) :
    IsMinOn (D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V g) Set.univ 0 := fun A _ ↦ by
  rw [Set.mem_ofPred_eq, h.isStepSetting.stepGaugeFixing_zero h.L_le h.le_a₁v
    h.isStepCoordinateSetting]
  exact stepGaugeFixing_nonneg _ _ _ _ _ _ _ _ _ _ _

/-- **The gauge fixing is of class `C²` at `0`**, for a step with small data and the mean rule
(`IsSmallStepData.analyticAt_stepGaugeFixing`). -/
theorem IsSmallStepData.contDiffAt_stepGaugeFixing
    (h : D.IsSmallStepData hr hG (TransportRule.mean S hr hG) a₀v a₁v B₃ Mc n hn V ε₁) (g : ℝ) :
    ContDiffAt ℝ 2 (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g) 0 :=
  (h.analyticAt_stepGaugeFixing g).contDiffAt

/-- **The derivative of the gauge fixing at `0` vanishes** (Core, the remark after
`def:unit-form`: "the term `-re tr iZ` of the first order vanishing"), for a step with small data
and the mean rule: `0` is a minimum (`IsSmallStepData.isMinOn_stepGaugeFixing`) of a
differentiable function. -/
theorem IsSmallStepData.fderiv_stepGaugeFixing_zero
    (h : D.IsSmallStepData hr hG (TransportRule.mean S hr hG) a₀v a₁v B₃ Mc n hn V ε₁) (g : ℝ) :
    fderiv ℝ (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V g) 0 = 0 :=
  ((h.isMinOn_stepGaugeFixing g).isLocalMin Filter.univ_mem).fderiv_eq_zero

/-! ### The gauge fixing as the gauge-fixing function of the unit lattice -/

omit [NeZero N] [NeZero R] in
/-- **The moved field is `V^{(n)}` moved by `B'(gA)`**, as a configuration of `T^{(n)}`
(`GField.glue_fluctCoord`): the configuration `e^{iB'(gA)}V^{(n)}` of the unit lattice
(`AverageHolo.moveC`), `B'(gA)` extended by zero, read on `T^{(n)}`. -/
theorem stepMovedField_toConfig (g : ℝ) (A : D.StepFluct hG n hn) :
    (D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A).toConfig =
      (AverageHolo.moveC (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig
        (lieForm hG (D.stepCoordinateSets n hn).fine (linearisedField hG r S.L
          (D.stepCoordinateSets n hn) (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig
          (g • A)))).cast (S.L_mul_cellNum_succ (by omega)) := by
  rw [stepMovedField, GField.toConfig_cast, GField.glue_fluctCoord, GField.toConfig_move]

omit [NeZero N] in
/-- **`Γ_{n+1}` is the set of the points of `Ω_{n+1}`** in a step: the layer `n + 1` is
`Ω_{n+1} \ Ω_{n+2}`, and `Ω_{n+2} = ∅` (`IsStepSetting.Ω_eq_empty`). -/
theorem IsStepSetting.layer_succ_eq_pointsIn (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) :
    D.layer (n + 1) hn = (S.cells (n + 1) hn).pointsIn (D.Ω (n + 1)) := by
  ext y
  simp [DomainSeq.layer, CubeGrid.pointsIn, hset.Ω_eq_empty]

omit [NeZero N] in
/-- **The centre of the block of a point of the block of `y ∈ Γ_{n+1}` lies in `Ω_{n+1}`**: it is
the centre of `y` (`Scales.parent_blockPoint`), a point of `Ω_{n+1}`
(`IsStepSetting.layer_succ_eq_pointsIn`). -/
theorem IsStepSetting.centre_parent_blockPoint_mem_Ω
    (hset : D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁) {y : (S.cells (n + 1) hn).Idx}
    (hy : y ∈ D.layer (n + 1) hn) (x : blockPts S.L) :
    (S.cells (n + 1) hn).centre
        (CubeGrid.parent (S.cells n (by omega)) (S.cells (n + 1) hn) (S.blockPoint hn y x)) ∈
      D.Ω (n + 1) := by
  rw [Scales.parent_blockPoint, ← CubeGrid.mem_pointsIn, ← hset.layer_succ_eq_pointsIn]
  exact hy

/-- **`V^{(n)}` lies in the domain of the mean at the blocks of `Γ_{n+1}`**, read on the unit
lattice: in a step with small data, for every rule, the configuration `V^{(n)}` of the unit lattice
lies in the domain of the mean of the radius `ϱ_m/2` at every point `x` of the block of `L y`,
`y ∈ Γ_{n+1}` (`IsStepSetting.meanDomain_evaluationField`,
`Scales.meanDomain_cast_blockPoint_iff`). -/
theorem IsSmallStepData.meanDomainAt_stepReference
    (h : D.IsSmallStepData hr hG 𝔱 a₀v a₁v B₃ Mc n hn V ε₁) {y : (S.cells (n + 1) hn).Idx}
    (hy : y ∈ D.layer (n + 1) hn) (x : blockPts S.L) :
    RelativeAverage.MeanDomainAt (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig
      (scaleSite S.L y) (S.L / 2) x (meanRadiusOf r / 2) := by
  rw [← Scales.meanDomain_cast_blockPoint_iff, stepReference, GField.toConfig_cast,
    Config.cast_cast, Config.cast_rfl]
  exact h.isStepSetting.meanDomain_evaluationField h.L_le h.two_mul_le 𝔱
    (h.isStepSetting.centre_parent_blockPoint_mem_Ω hy x)

/-- **The transports of `V^{(n)}` at the blocks of `Γ_{n+1}` are `id`**, read on the unit lattice
(Core, the remark after `def:step-setting`): in a step with small data, for the mean rule,
`V^{(n)}(L y, x) = id` for `y ∈ Γ_{n+1}`: the rule's transport is the mean transport
(`TransportRule.mean_transport_of_meanDomain`), which is `unitTransport`
(`Scales.meanTrans_cast_blockPoint`), and `id`
(`IsStepSetting.transport_evaluationField_eq_one`). -/
theorem IsSmallStepData.unitTransport_stepReference_eq_one
    (h : D.IsSmallStepData hr hG (TransportRule.mean S hr hG) a₀v a₁v B₃ Mc n hn V ε₁)
    {y : (S.cells (n + 1) hn).Idx} (hy : y ∈ D.layer (n + 1) hn) (x : blockPts S.L) :
    unitTransport S.L (D.stepReference hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).toConfig
      y x = 1 := by
  have hz := h.isStepSetting.centre_parent_blockPoint_mem_Ω hy x
  have hD := (Scales.meanDomain_cast_blockPoint_iff _ _ y x).2 (h.meanDomainAt_stepReference hy x)
  rw [stepReference, GField.toConfig_cast, Config.cast_cast, Config.cast_rfl] at hD
  have h1 := h.isStepSetting.transport_evaluationField_eq_one h.L_le h.le_a₁v hz
    (𝔱 := TransportRule.mean S hr hG)
  rw [← Scales.meanTrans_cast_blockPoint, stepReference, GField.toConfig_cast, Config.cast_cast,
    Config.cast_rfl, ← TransportRule.mean_transport_of_meanDomain hr hG hn
      (hD.mono (half_le_self (meanRadiusOf_pos hr.pos).le)), h1]
  rfl

/-- **The gauge fixing of a step is the gauge-fixing function of the unit lattice** near `0`
(Core, the proof of `lem:remainder-local`: "`Σ_y G_y(A) = 𝐆(Γ_{n+1}, e^{iB'}V^{(n)})`, the
transports of `V^{(n)}` being `id`"): in a step with small data, for the mean rule and near `A = 0`,
`𝐆(Γ_{n+1}, e^{iB'(A)}V^{(n)})` is the real part of `unitGaugeFixing` at `V^{(n)}`, the sites
`Γ_{n+1}` and the move `B'(A)`.  The points of the blocks are the pairs `(y, x)`
(`Scales.sum_offCentrePoints_blockPoint`, `IsStepSetting.layer_succ_eq_pointsIn`), the transports of the rule
are the mean transports near `0` (`TransportRule.eventually_mean_transport_eq_meanTrans`), those of
the unit lattice (`Scales.meanTrans_cast_blockPoint`), and `1 - re tr W = re a(W)` for a unitary
`W` (`RetainedSmallField.re_ntr_reW`). -/
theorem IsSmallStepData.stepGaugeFixing_eventuallyEq
    (h : D.IsSmallStepData hr hG (TransportRule.mean S hr hG) a₀v a₁v B₃ Mc n hn V ε₁) :
    D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 =ᶠ[𝓝 0] fun A ↦
      (unitGaugeFixing S.L
        (D.stepReference hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).toConfig
        (D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).gaugeSites
        (lieForm hG (D.stepCoordinateSets n hn).fine (linearisedField hG r S.L
          (D.stepCoordinateSets n hn)
          (D.stepReference hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).toConfig A))).re := by
  set 𝔱 := TransportRule.mean S hr hG
  set F := D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V 1
  set V' := (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig
  have hS := h.isStepCoordinateSetting
  have hP := h.isStepSetting.layer_succ_eq_pointsIn (hn := hn)
  have hc : ‖lieForm hG (D.stepCoordinateSets n hn).starBonds
      ((1 : ℝ) • (0 : D.StepFluct hG n hn))‖ < coordinateRadius r S.L := by
    simpa using coordinateRadius_pos hr.pos S.L_pos
  have hF : ContinuousAt (fun A ↦ Config.toForm (F A).toConfig) 0 :=
    (Config.analyticAt_toForm_comp (hS.analyticFamilyAt_stepMovedField
      (mul_coordinateRadius_le hr.pos S.L_pos) 1 hc)).continuousAt
  -- near `0` the transports of the rule at the points of the blocks are the mean transports
  have hall : ∀ᶠ A in 𝓝 (0 : D.StepFluct hG n hn), ∀ y ∈ D.layer (n + 1) hn,
      ∀ x ∈ blockPtsNonCentre S.L, ((𝔱.transport n hn (F A) (S.blockPoint hn y x) : G.carrier) :
        GLN) = S.meanTrans hn (F A).toConfig (S.blockPoint hn y x) := by
    refine (eventually_all_finset _).2 fun y hy ↦ (eventually_all_finset _).2 fun x _ ↦ ?_
    refine TransportRule.eventually_mean_transport_eq_meanTrans hr hG hn hF
      (half_lt_self (meanRadiusOf_pos hr.pos)) ?_
    rw [show F 0 = D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V 1 0 from rfl, stepMovedField_zero hS]
    exact h.isStepSetting.meanDomain_evaluationField h.L_le h.two_mul_le 𝔱
      (h.isStepSetting.centre_parent_blockPoint_mem_Ω hy x)
  filter_upwards [hall] with A hA
  have hFA : (F A).toConfig = (AverageHolo.moveC V' (lieForm hG (D.stepCoordinateSets n hn).fine
      (linearisedField hG r S.L (D.stepCoordinateSets n hn) V' A))).cast
        (S.L_mul_cellNum_succ (by omega)) := by
    rw [stepMovedField_toConfig, one_smul]
  refine Eq.trans ?_
    (congrArg Complex.re
      (unitGaugeFixing_apply (ys := (D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V).gaugeSites)
        _)).symm
  rw [stepGaugeFixing, TransportRule.gaugeFixingFunction, Scales.sum_offCentrePoints_blockPoint, ← hP]
  refine Eq.trans ?_ (Complex.re_sum _ _).symm
  refine sum_congr rfl fun y hy ↦ Eq.trans ?_ (Complex.re_sum _ _).symm
  refine sum_congr rfl fun x hx ↦ ?_
  have hT := hA y hy x hx
  rw [hFA, Scales.meanTrans_cast_blockPoint] at hT
  have hU : ((unitTransport S.L (AverageHolo.moveC V' (lieForm hG (D.stepCoordinateSets n hn).fine
      (linearisedField hG r S.L (D.stepCoordinateSets n hn) V' A))) y x : GLN) : Mat) ∈
        Matrix.unitaryGroup (Fin N) ℂ := by
    rw [← hT]
    exact G.unitary _ (Subtype.prop _)
  rw [h.unitTransport_stepReference_eq_one hy x, inv_one, mul_one, RelativeAverage.aTerm,
    Complex.sub_re, Complex.one_re, RetainedSmallField.re_ntr_reW hU, ← hT]

/-- **The part of the second order of the gauge fixing is `𝐆^{(2)}(C A)`** (Core, the remark
after `def:unit-form`: `𝐆(Γ_{n+1}, e^{iB}V^{(n)}) = ½ 𝐆^{(2)}(B) + O(B³)` for real `B`, with
`B = B'(A) = C A + O(A²)`, `eq:fluctuation-coordinates`): for a step with small data and the mean
rule, `D²𝐆(Γ_{n+1}, e^{iB'(A)}V^{(n)})(0)(A, A) = Re 𝐆^{(2)}(C A)` for every real `A`, the form
`𝐆^{(2)}` (`unitGaugeForm`) and the projection `C` being those of the data of the step at the
background (`stepBackgroundData`).

The Core's computation: at the background the transports `V^{(n)}(y, x)`, `y ∈ Γ_{n+1}`, are `id`;
`Z = (1/i) log (e^{iB}V^{(n)})(y, x) = B̃(y, x) + O(B²)` lies in `𝔤`, so that `tr Z` is real and
`1 - Re tr e^{iZ} = ½ tr Z² + O(Z³)`.  Here the transports of the mean rule are the means
`unitTransport` of `def:group-mean`(ii) near the background
(`eventually_mean_transport_eq_meanTrans`), and the points `z ≠ y` of the blocks `B¹(y)`,
`y ∈ Γ_{n+1}` (`Scales.offCentrePoints`), are the pairs `(y, x)` of `eq:unit-gauge-fixing`.

The conventions of `stepGaugeFixing` and of `unitGaugeForm` agree, for three reasons:
* the sites: `stepGaugeFixing` sums over the points of `Ω_{n+1}`, `unitGaugeForm` over the layer
  `n + 1` (`gaugeSites`, `D.layer (n + 1)`), and `Ω_{n+2} = ∅` in a step
  (`IsStepSetting.Ω_eq_empty`);
* the centres: the centre of the block of order one of a point `z` is the point `L y`, `y` its
  parent, cast to `T^{(n)}` (`Scales.blockCentre_eq_cast_scaleSite`), the centre of
  `unitTransport`;
* the blocks: the mean transports run over the offsets `Pts((L - 1)/2)`, `unitTransport` over
  `Pts(L/2)`, equal for odd `L` (`Scales.odd_L`).
The holomorphy of the transports at the background comes from the margin of the mean domain of the
step (the exponents at most `ϱ_m/2`), not from the open ball of `HasBlockMeanTransports`.

The proof: near `0` the gauge fixing is `re 𝐆_V(B'(A))` (`stepGaugeFixing_eventuallyEq`), and
`D²(re ∘ 𝐆_V ∘ B')(0)(A, A) = re (D²𝐆_V(0)(C A, C A) + D𝐆_V(0)(D²B'(0)(A, A)))`
(`ContDiffAt.fderiv_fderiv_re_comp_apply`), with `D𝐆_V(0) = 0` and `D²𝐆_V(0) = 𝐆^{(2)}`
(`fderiv_unitGaugeFixing_zero`, `fderiv_fderiv_unitGaugeFixing_zero`). -/
theorem IsSmallStepData.fderiv_fderiv_stepGaugeFixing_zero
    (h : D.IsSmallStepData hr hG (TransportRule.mean S hr hG) a₀v a₁v B₃ Mc n hn V ε₁)
    (A : D.StepFluct hG n hn) :
    fderiv ℝ (fderiv ℝ
        (D.stepGaugeFixing hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1)) 0 A A =
      (unitGaugeForm S.L
        (D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).config
        (D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).gaugeSites
        ((D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).proj
          (lieForm hG _ A))
        ((D.stepBackgroundData hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V).proj
          (lieForm hG _ A))).re := by
  have hS := h.isStepCoordinateSetting.isCoordinateSetting
  have hSr := IsRealCoordinateSetting.of_gField hS
  have hm := S.three_le_cellNum_succ hn
  set 𝔱 := TransportRule.mean S hr hG
  set d := D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V
  set V' := (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig
  set cs := D.stepCoordinateSets n hn
  -- `β(A) = B'(A)` extended by zero, real of class `C²`, `β(0) = 0`, `Dβ(0) = C`
  set β : D.StepFluct hG n hn → Form1 N (S.L * S.cellNum (n + 1)) :=
    fun A ↦ lieForm hG cs.fine (linearisedField hG r S.L cs V' A)
  have hlam := hS.contDiffAt_linearisedField_zero (hG := hG) hr S.odd_L hm
  have hβ : ContDiffAt ℝ 2 β 0 :=
    (LinearMap.toContinuousLinearMap (lieForm hG cs.fine)).contDiff.contDiffAt.comp _ hlam
  have hβ₀ : β 0 = 0 := by
    simp only [β, linearisedField_eq_lieRestrict,
      hS.linearisedForm_zero (hG := hG) hr S.odd_L (by omega), map_zero]
  have hDβ : fderiv ℝ β 0 A = unitProj r S.L V' cs.coarse (lieForm hG cs.starBonds A) := by
    rw [← hSr.lieForm_fderiv_linearisedField_zero hr S.odd_L hm]
    exact (LinearMap.toContinuousLinearMap (lieForm hG cs.fine)).fderiv_comp_left_apply
      (hlam.differentiableAt (by norm_num)) A
  -- the transports of the blocks of `Γ_{n+1}` are of class `C²` in the move
  have hT : V'.HasC2BlockTransports S.L d.gaugeSites :=
    .of_meanDomainAt
      ((half_lt_self (meanRadiusOf_pos hr.pos)).trans_le (meanRadiusOf_le_inv_1024 r))
      fun y hy x _ ↦ h.meanDomainAt_stepReference hy x
  have hF : ContDiffAt ℂ 2 (unitGaugeFixing S.L V' d.gaugeSites) (β 0) := by
    rw [hβ₀]
    exact contDiffAt_unitGaugeFixing hT
  have h₁ := fderiv_unitGaugeFixing_zero hT
  have h₂ := fderiv_fderiv_unitGaugeFixing_zero hT (fderiv ℝ β 0 A) (fderiv ℝ β 0 A)
  rw [h.stepGaugeFixing_eventuallyEq.fderiv.fderiv_eq, hF.fderiv_fderiv_re_comp_apply hβ, hβ₀]
  have hconf : d.config = V' := D.config_stepData_stepBackground hr hG 𝔱 a₀v a₁v n hn V _
  rw [h₁, h₂, zero_apply, add_zero, hDβ, UnitFormData.proj_apply, hconf]
  rfl

end DomainSeq

end CoreLean.WilsonLoop
