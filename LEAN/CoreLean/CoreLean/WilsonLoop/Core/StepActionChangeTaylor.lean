module

public import CoreLean.WilsonLoop.Core.ActionFluctuationExpansion
public import CoreLean.WilsonLoop.Core.StepActionChangeAnalytic
public import CoreLean.WilsonLoop.Core.StepGaugeFixingTaylor
public import CoreLean.WilsonLoop.Core.StepOldCompetitor
public import CoreLean.WilsonLoop.Core.UnitLinearisingSecondOrder
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.TaylorBigO

/-!
# The Taylor polynomial of the change of the action of a step at `0`

In the setting of a step (Core, `Continuum Limit Drafts/BALABAN_CORE.tex`, `def:step-setting`), the
change of the action and the gauge fixing

`E(g; A) = A(U_n(e^{iB'(gA)}V^{(n)})) - A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'(gA)}V^{(n)})`

(`DomainSeq.stepActionChange`) has a local minimum at `A = 0`: the minimal configuration of the old
sequence for the moved field has the data of the new sequence, so that it competes with `U_{n+1}`
(the proof of the last statement of `prop:action-fluctuation`, `Core/StepOldCompetitor.lean`), and
`𝐆 ≥ 0` vanishes at `A = 0`.  Hence `DE(g; 0) = 0`, the part of the first order of the Taylor
polynomial `T₂E_g` of the proof of `lem:remainder-local`(i).  Its part of the second order is the
form of the unit lattice at `C A`, by the chain rule of the second order from the expansion of the
action in the move (`eq:action-fluctuation`, `Core/ActionFluctuationExpansion.lean`), the move to
the second order (`prop:unit-linearising`, `Core/UnitLinearisingSecondOrder.lean`) and the gauge
fixing to the second order (`Core/StepGaugeFixingTaylor.lean`).  With the analyticity of `E(1; ·)`
(`Core/StepActionChangeAnalytic.lean`) this gives `𝐏_g(1; A) = O(‖A‖³)`.

## Main statements

* `DomainSeq.IsSmallStepData.stepAverage_stepMovedField`: the averages of the moved field on the
  bonds meeting `Ω_{n+1}` are `V_{n+1}` (`thm:fluctuation-coordinates`(i), the case of a step).
* `DomainSeq.IsSmallStepData.isLocalMin_stepActionChange`: `A = 0` is a local minimum of `E(g; ·)`,
  for every rule and every `g`.
* `DomainSeq.IsSmallStepData.fderiv_stepActionChange_zero`,
  `DomainSeq.exists_fderiv_stepActionChange_one_zero`: `DE(g; 0) = 0`.
* `DomainSeq.exists_fderiv_fderiv_stepActionChange_one_zero`:
  `D²E(1; 0)(A, A) = ⟨A, C^*Δ^{(n)}C A⟩`.
* `DomainSeq.exists_taylor_two_stepActionChange`: `T₂E(1; ·)` at `0` is `½ ⟨A, C^*Δ^{(n)}C A⟩`.
* `DomainSeq.isBigO_stepActionRemainder_one`: `𝐏_g(1; A) = O(‖A‖³)`.

## Implementation notes

* **The first order.**  The Core reads `DE(1; 0) = 0` from `⟨H_1 B, J⟩ = 0` for `Q̃B = 0` (the last
  statement of `prop:action-fluctuation`, itself proved from the minimum of
  `A(U_n(V_n)) - A(U_{n+1})` at `B = 0`) and the expansion `a(e^{iZ}) = ½ tr Z² + O(Z⁴)` of the
  gauge-fixing function.  Here the minimum is drawn directly for `E(g; ·)`, whose two parts are
  each at least their value at `0`; no derivative of the minimiser is needed.
* **The second order.**  `E(1; A) = Ψ(B'(A)) - A(U_{n+1}) + 𝐆(A)`, with the moved action `Ψ` of
  the moves `B'` on `𝖻(𝒪)` (`stepMovedAction`) and the move `B'(A)` of the coordinates
  (`linearisedField`).  By the chain rule `D²(Ψ ∘ B')(0)(A, A) = D²Ψ(0)(C A, C A) +
  DΨ(0)(-2 h C̃^{(2)}(C A))`: the first term of `eq:unit-form` and the second, the part of the
  first order of the action at the part of the second order of the move.  The third term is the
  part of the second order of the gauge fixing.

## References

* Core, `lem:remainder-local`(i) (proof), `prop:action-fluctuation`,
  `thm:fluctuation-coordinates`(i), `eq:fluctuation-weight`, `def:gauge-fixing`, `def:unit-form`,
  `thm:minimiser`(i).
-/

@[expose] public section

open Finset Asymptotics Filter

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

namespace DomainSeq

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]

/-! ### The minimum of `E(g; ·)` at `0` -/

section Minimum

variable {r : ℝ} {hr : G.IsLogRadius r} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq S e he R} {hG : G.LieInput} {𝔱 : TransportRule G S} {a₀v a₁v B₃ : ℝ}
  {Mc n : ℕ} {hn : n + 1 ≤ S.k} {V : Data G S} {ε₁ : ℝ}

/-- **The averages of the moved field are `V_{n+1}`** (Core, `thm:fluctuation-coordinates`(i), the
case of a step): in a step with small data, for `‖gA‖_∞ ≤ a₈` (the radius `coordinateRadius` of the
coordinates), the averages `M(e^{iB'(gA)}V^{(n)})` on the bonds meeting `Ω_{n+1}` are those of
`V^{(n)} = M^n(U_{n+1})` (`coarseAverage_glue_fluctCoord`, at the constant family `V^{(n)}`), which
are `M^{n+1}(U_{n+1}) = V_{n+1}`, the bonds being bonds of `Γ_{n+1}` (`Ω_{n+2} = ∅`). -/
theorem IsSmallStepData.stepAverage_stepMovedField
    (h : D.IsSmallStepData hr hG 𝔱 a₀v a₁v B₃ Mc n hn V ε₁) (g : ℝ) {A : D.StepFluct hG n hn}
    (hgA : ‖lieForm hG (D.stepCoordinateSets n hn).starBonds (g • A)‖ ≤ coordinateRadius r S.L)
    {b : Fin 4 × Site (S.cellNum (n + 1))} (hb : b ∈ S.bondsMeeting (n + 1) hn (D.Ω (n + 1))) :
    stepAverage S hr n hn (D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g A) b.1 b.2 =
      V (n + 1) b.1 b.2 := by
  set ref := D.stepReference hr hG 𝔱 a₀v a₁v n hn V
  have hfam : IsReferenceFamily hr (D.stepCoordinateSets n hn) ref
      {coarseAverage hr (D.stepCoordinateSets n hn) ref} fun _ ↦ ref :=
    ⟨measurableSet_singleton _, continuousOn_const, fun _ _ ↦ h.isStepCoordinateSetting,
      fun _ hW ↦ (Set.mem_singleton_iff.1 hW).symm⟩
  have hc := congrFun (coarseAverage_glue_fluctCoord S.odd_L (S.three_le_cellNum_succ hn) hfam
    (mul_coordinateRadius_le hr.pos S.L_pos) (Set.mem_singleton _) hgA) ⟨b, hb⟩
  have hbΓ : b ∈ D.layerBonds (n + 1) hn := by
    rw [D.layerBonds_eq_sdiff, show D.Ω (n + 1 + 1) = ∅ from h.isStepSetting.Ω_eq_empty,
      Scales.bondsMeeting_empty, Finset.sdiff_empty]
    exact hb
  rw [← h.isStepSetting.fieldAverage_stepBackgroundField h.L_le h.le_a₁v 𝔱 hn hbΓ,
    fieldAverage_succ_eq_stepAverage, ← evaluationField_eq_fieldAverage]
  simpa only [coarseAverage, stepAverage, stepMovedField, stepReference, GField.cast_cast,
    GField.cast_rfl, ref] using hc

/-- **`A = 0` is a local minimum of `E(g; ·)`** (Core, the proof of the last statement of
`prop:action-fluctuation`: "the function `f(B) = A(U_n(V_n)) - A(U_{n+1})` … has a minimum at
`B = 0`, where it vanishes"; the gauge-fixing function is nonnegative and vanishes at the
background): in a step with small data, if `X = max(ε₁, 2 max(B₃, 0) ε₁)` satisfies `X < a^v_1`
and `L³ max(B₃, 0) X < a^v_0` (a margin for the regularity of the moved data), then
`E(g; A) ≥ E(g; 0) = 0` for `A` near `0`, for every rule and every `g`.

Near `0` the moved field `e^{iB'(gA)}V^{(n)}` is close to `V^{(n)}`
(`analyticFamilyAt_stepMovedField`), so that the data of the old sequence with it on the layer `n`
are regular with a constant `t` with `X < t ≤ a^v_1` and `L³ max(B₃, 0) t ≤ a^v_0`
(`eventually_isRegularData_truncate_update`, from `isRegularData_truncate_update` at `0`); it has
the data of the new sequence (`stepMovedField_apply_of_mem_layerBonds`,
`IsSmallStepData.stepAverage_stepMovedField`), so `A(U_{n+1}) ≤ A(U_n(e^{iB'}V^{(n)}))`
(`IsStepSetting.action_le_action_orderBackground_update`); and `𝐆 ≥ 0`
(`TransportRule.gaugeFixingFunction_nonneg`). -/
theorem IsSmallStepData.isLocalMin_stepActionChange
    (h : D.IsSmallStepData hr hG 𝔱 a₀v a₁v B₃ Mc n hn V ε₁)
    (hX₁ : max ε₁ (2 * (max B₃ 0 * ε₁)) < a₁v)
    (hX₀ : S.L ^ 3 * (max B₃ 0 * max ε₁ (2 * (max B₃ 0 * ε₁))) < a₀v) (g : ℝ) :
    IsLocalMin (D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V g) 0 := by
  -- the constant `t = min(a^v_1, X + δ)` of the moved data, `(c + 1) δ = a^v_0 - c X`
  set X := max ε₁ (2 * (max B₃ 0 * ε₁))
  set c := (S.L : ℝ) ^ 3 * max B₃ 0
  have hc : 0 ≤ c := by positivity
  set δ := (a₀v - c * X) / (c + 1)
  have hδ : (c + 1) * δ = a₀v - c * X := mul_div_cancel₀ _ (by positivity)
  have hδ₀ : 0 < δ := div_pos (by rw [← mul_assoc] at hX₀; linarith) (by positivity)
  set t := min a₁v (X + δ)
  have ht : X < t := lt_min hX₁ (by linarith)
  have hta : t ≤ a₁v := min_le_left _ _
  have htb : S.L ^ 3 * (max B₃ 0 * t) ≤ a₀v := by
    rw [← mul_assoc]
    nlinarith [mul_le_mul_of_nonneg_left (min_le_right a₁v (X + δ)) hc]
  have hset := h.isStepSetting
  have hS := h.isStepCoordinateSetting
  have hRM := hset.two_mul_L_le h.L_le
  have hc0 : ‖lieForm hG (D.stepCoordinateSets n hn).starBonds
      (g • (0 : D.StepFluct hG n hn))‖ < coordinateRadius r S.L := by
    simpa using coordinateRadius_pos hr.pos S.L_pos
  -- the moved field is continuous at `0`
  have hF : ContinuousAt (D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g) 0 :=
    (hS.analyticFamilyAt_stepMovedField (mul_coordinateRadius_le hr.pos S.L_pos) g
      hc0).continuousFamilyAt.continuousAt
  -- the data of the old sequence at `0` are regular
  have hmin := hset.isMinimal_stepBackgroundField h.L_le h.le_a₁v 𝔱
  have hα := hset.max_mul_nonneg
  have hreg₀ : IsRegularData hr (D.truncate n) univ
      (Function.update V n (D.stepMovedField hr hG 𝔱 a₀v a₁v n hn V g 0))
      (max ε₁ (2 * (max B₃ 0 * ε₁))) := by
    rw [stepMovedField_zero hS, evaluationField_eq_fieldAverage]
    exact D.isRegularData_truncate_update (by omega) hRM hset.isRegularData hmin.1.2 hα
      h.max_mul_le (HasSmallPlaquettes.of_restrict_mem_regularFields_univ hG hα
        (hset.mem_regularFields_max_stepBackgroundField h.L_le 𝔱) (by omega))
  have ht0 : 0 ≤ t := (le_max_left _ _ |>.trans ht.le).trans' hset.nonneg
  -- near `0`: small coordinates and regular data
  have hsmall : ∀ᶠ A in 𝓝 (0 : D.StepFluct hG n hn),
      ‖lieForm hG (D.stepCoordinateSets n hn).starBonds (g • A)‖ < coordinateRadius r S.L :=
    ((((lieForm hG _).continuous_of_finiteDimensional.comp
      (continuous_const_smul g)).norm.continuousAt).eventually_lt continuousAt_const hc0)
  filter_upwards [hsmall, D.eventually_isRegularData_truncate_update hF hreg₀ ht] with A hA hregA
  rw [h.stepActionChange_zero g]
  have hact := hset.action_le_action_orderBackground_update h.L_le h.le_a₁v
    h.minimalOrbit_truncate hn
    (fun _ hb ↦ hset.stepMovedField_apply_of_mem_layerBonds h.L_le h.le_a₁v 𝔱 g A hb)
    (fun b hb ↦ h.stepAverage_stepMovedField g hA.le hb) ht0 hta hregA htb 𝔱 𝔱
  have hGF := D.stepGaugeFixing_nonneg hr hG 𝔱 a₀v a₁v n hn V g A
  rw [stepActionChange_eq_orderBackground]
  linarith

/-- **`DE(g; 0) = 0`** (Core, the proof of `lem:remainder-local`(i)): at a local minimum the
derivative vanishes (`IsSmallStepData.isLocalMin_stepActionChange`, `IsLocalMin.fderiv_eq_zero`). -/
theorem IsSmallStepData.fderiv_stepActionChange_zero
    (h : D.IsSmallStepData hr hG 𝔱 a₀v a₁v B₃ Mc n hn V ε₁)
    (hX₁ : max ε₁ (2 * (max B₃ 0 * ε₁)) < a₁v)
    (hX₀ : S.L ^ 3 * (max B₃ 0 * max ε₁ (2 * (max B₃ 0 * ε₁))) < a₀v) (g : ℝ) :
    fderiv ℝ (D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V g) 0 = 0 :=
  (h.isLocalMin_stepActionChange hX₁ hX₀ g).fderiv_eq_zero

end Minimum

/-- **The part of the first order of `E(1; ·)` at `0` vanishes** (Core, the proof of
`lem:remainder-local`(i): the last statement of `prop:action-fluctuation`, `⟨H_1 B, J⟩ = 0` for
`Q̃B = 0`, and the gauge-fixing function, `a(e^{iZ}) = ½ tr Z² + O(Z⁴)`, is of the second order):
for every `L` there is a block size `M_c` such that for the logarithm radius `r_G` and the numbers
`a^v_0, a^v_1 > 0` and `B₃` of `thm:minimiser` there is a bound `ε₀ > 0` on `ε₁` with the following
property.  In the setting of a step of the order `n` with `ε₁ ≤ ε₀`, in which `thm:minimiser` holds
for the old sequence, `DE(1; 0) = 0` for every rule.

`A = 0` is a local minimum of `E(1; ·)` (`IsSmallStepData.isLocalMin_stepActionChange`): this is the
Core's argument for the last statement of `prop:action-fluctuation` (the action of the moved
minimiser is at least `A(U_{n+1})`), with `𝐆 ≥ 0` for the gauge fixing, which replaces the
expansion `a(e^{iZ}) = ½ tr Z² + O(Z⁴)`.  The thresholds are those of `exists_isSmallStepData`, and
`ε₁` is taken small enough that the data of the old sequence are regular with a constant
`t ≤ a^v_1`, `L³ max(B₃, 0) t ≤ a^v_0`, with a margin. -/
theorem exists_fderiv_stepActionChange_one_zero (hG : G.LieInput) (L : ℕ) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ 𝔱 : TransportRule G S, fderiv ℝ (D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V 1) 0 = 0 := by
  refine ⟨L, fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨ε₀, hε₀, hsmall⟩ := exists_isSmallStepData hG L hr a₀v a₁v B₃ ha₁
  -- the constant `t` of the regularity of the moved data, and the bound `ε₀'` with `3 b ε₀' < t`
  set b := max B₃ 0 + 1
  have hb : 0 < b := by positivity
  set t := min a₁v (a₀v / (((L : ℝ) ^ 3 + 1) * b))
  have hL3 : 0 ≤ (L : ℝ) ^ 3 := by positivity
  have ht : 0 < t := lt_min ha₁ (div_pos ha₀ (by positivity))
  refine ⟨min ε₀ (t / (3 * b)), lt_min hε₀ (by positivity),
    fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε 𝔱 ↦ ?_⟩
  have h := hsmall hSL hn hset hSL.le hold (hε.trans (min_le_left _ _)) 𝔱
  have hε₁ : ε₁ ≤ t / (3 * b) := hε.trans (min_le_right _ _)
  have h₀ := hset.nonneg
  have hB : 0 ≤ max B₃ 0 := le_max_right _ _
  -- `X = max(ε₁, 2 max(B₃, 0) ε₁) ≤ 2b ε₁ < 3b ε₁ ≤ t`, or `0 < t` at `ε₁ = 0`
  have hX : max ε₁ (2 * (max B₃ 0 * ε₁)) < t := by
    rw [le_div_iff₀ (by positivity)] at hε₁
    exact max_lt (by nlinarith) (by nlinarith)
  refine h.fderiv_stepActionChange_zero (hX.trans_le (min_le_left _ _)) ?_ 1
  -- `L³ max(B₃, 0) X ≤ L³ b t < (L³ + 1) b t ≤ a^v_0`
  rw [hSL]
  have hta : t ≤ a₀v / (((L : ℝ) ^ 3 + 1) * b) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at hta
  have hX₀ : 0 ≤ max ε₁ (2 * (max B₃ 0 * ε₁)) := h₀.trans (le_max_left _ _)
  nlinarith [mul_le_mul hX.le (le_add_of_nonneg_right zero_le_one : max B₃ 0 ≤ b) hB ht.le,
    mul_pos hb ht]

/-- **The part of the second order of `E(1; ·)` at `0` is `⟨A, C^*Δ^{(n)}C A⟩`** (Core, the proof of
`lem:remainder-local`(i): `eq:action-fluctuation`, `eq:unit-first-term` with `RD^*H_1 = 0`, the
expansion of the gauge-fixing function after `def:unit-form`, `def:unit-form`,
`thm:small-field-step`(iii)): for a connected `G` and `L ≥ 28` there is a block size `M_c` such that
for the logarithm radius `r_G` and the numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` there is a
bound `ε₀ > 0` on `ε₁` with the following property.  In the setting of a step of the order `n` with
`ε₁ ≤ ε₀`, in which `thm:minimiser` holds for the old sequence, and for the mean rule,
`D²E(1; 0)(A, A) = ⟨A, C^*Δ^{(n)}C A⟩` for every real `A`.

`E(1; A) = Ψ(B'(A)) - A(U_{n+1}) + 𝐆(A)` (`stepActionChange_eq_stepMovedAction`).  The moved
action `Ψ` has the derivative `Re ⟨H₁ ·, J⟩` and the second derivative
`Re ⟨·, ((QG₁Q^*)⁻¹ - 𝖺) ·⟩` at `0` (`exists_stepMovedAction_taylor`, from
`eq:action-fluctuation`); the move `B'` has the derivative `C` and the second derivative
`-2 h C̃^{(2)}(C ·, C ·)` (`IsRealCoordinateSetting.lieForm_fderiv_linearisedField_zero`,
`IsRealCoordinateSetting.lieForm_fderiv_fderiv_linearisedField_zero`); the gauge fixing has the
second derivative `Re 𝐆^{(2)}(C ·)` (`IsSmallStepData.fderiv_fderiv_stepGaugeFixing_zero`).  The
chain rule of the second order (`fderiv_fderiv_comp_apply`) assembles them to the three terms of
`eq:unit-form` at `C A` (`unitForm_self`). -/
theorem exists_fderiv_fderiv_stepActionChange_one_zero [ConnectedSpace G.carrier]
    (hG : G.LieInput) {L : ℕ} (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ A : D.StepFluct hG n hn,
          fderiv ℝ (fderiv ℝ
              (D.stepActionChange hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1)) 0 A A =
            D.stepGaussForm hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V A := by
  obtain ⟨M₁, h₁⟩ := exists_stepMovedAction_taylor hG hL
  refine ⟨max M₁ L, fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨ε₁', hε₁', h₁⟩ := h₁ hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨ε₂, hε₂, hsmall⟩ := exists_isSmallStepData hG L hr a₀v a₁v B₃ ha₁
  refine ⟨min ε₁' ε₂, lt_min hε₁' hε₂, fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε A ↦ ?_⟩
  set 𝔱 := TransportRule.mean S hr hG
  obtain ⟨hΨ, hΨ₁, hΨ₂⟩ := h₁ hSL hn (hset.mono_blockSize (le_max_left _ _)) hold
    (hε.trans (min_le_left _ _))
  have h := hsmall hSL hn hset (hSL.trans_le (le_max_right _ _)) hold
    (hε.trans (min_le_right _ _)) 𝔱
  -- `E(1; A) = A(U_n(e^{iB'(A)}V^{(n)})) - A(U_{n+1}) + 𝐆`, with the move `B'(A) = λ A` on `𝖻(𝒪)`
  set lam := linearisedField hG r S.L (D.stepCoordinateSets n hn)
    (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig
  set Ψ := D.stepMovedAction hr hG 𝔱 a₀v a₁v n hn V
  set c := (CoreLean.action (stepBackgroundField hr D univ hG 𝔱 a₀v a₁v V).toConfig).re
  have hE : D.stepActionChange hr hG 𝔱 a₀v a₁v n hn V 1 =
      fun A ↦ (Ψ (lam A) - c) + D.stepGaugeFixing hr hG 𝔱 a₀v a₁v n hn V 1 A := by
    funext A
    rw [stepActionChange_eq_stepMovedAction, one_smul]
  have hS := h.isStepCoordinateSetting.isCoordinateSetting
  have hSr := IsRealCoordinateSetting.of_gField hS
  have hm := S.three_le_cellNum_succ hn
  have hlam₀ : lam 0 = 0 := by
    simp only [lam, linearisedField_eq_lieRestrict, hS.linearisedForm_zero hr S.odd_L (by omega),
      map_zero]
  have hlam : ContDiffAt ℝ 2 lam 0 := hS.contDiffAt_linearisedField_zero hr S.odd_L hm
  have hΨlam : ContDiffAt ℝ 2 Ψ (lam 0) := hlam₀ ▸ hΨ
  have hF : ContDiffAt ℝ 2 (fun A ↦ Ψ (lam A) - c) 0 := (hΨlam.comp 0 hlam).sub contDiffAt_const
  have hsub : fderiv ℝ (fun A ↦ Ψ (lam A) - c) = fderiv ℝ (Ψ ∘ lam) :=
    funext fun _ ↦ fderiv_sub_const c
  -- `D²E(1; 0)(A, A) = D²Ψ(0)(Dλ A, Dλ A) + DΨ(0)(D²λ(A, A)) + D²𝐆(0)(A, A)`
  rw [hE, fderiv_fderiv_add hF (h.contDiffAt_stepGaugeFixing 1), add_apply,
    add_apply, h.fderiv_fderiv_stepGaugeFixing_zero A, hsub,
    fderiv_fderiv_comp_apply hΨlam hlam, hlam₀, hΨ₂, hΨ₁,
    hSr.lieForm_fderiv_linearisedField_zero hr S.odd_L hm,
    hSr.lieForm_fderiv_fderiv_linearisedField_zero hr S.odd_L hm]
  -- the three terms of `eq:unit-form` at `C A`, the data being those of the background
  set d := D.stepBackgroundData hr hG 𝔱 a₀v a₁v n hn V
  have hconf : d.config = (D.stepReference hr hG 𝔱 a₀v a₁v n hn V).toConfig :=
    D.config_stepData_stepBackground hr hG 𝔱 a₀v a₁v n hn V _
  have key (x : Form1 N (S.L * S.cellNum (n + 1))) :
      unitForm hG d x x = unitFormBlock hG d x x +
        d.currentPairing hG (-((2 : ℂ) • unitH d.r S.L d.config d.sets.coarse
          (unitC2Bilin d.r S.L d.config x x))) + unitGaugeForm S.L d.config d.gaugeSites x x := by
    rw [UnitFormData.unitForm_self_eq_currentPairing, map_neg, map_smul, unitC2Bilin_self,
      smul_eq_mul, sub_eq_add_neg]
  rw [stepGaussForm, unitRealForm, lieQuadForm_apply]
  rw [UnitFormData.forms_form, UnitFormData.forms_proj, key, Complex.add_re, Complex.add_re,
      UnitFormData.proj_apply, hconf]
  rfl

/-- **The Taylor polynomial of degree two of `E(1; ·)` at `0` is `½ ⟨A, C^*Δ^{(n)}C A⟩`** (Core, the
proof of `lem:remainder-local`(i): `T₂E_g = -½ ⟨A, C^*Δ^{(n)}C A⟩`, with `E_g = -g⁻² E(g; ·)`): for
a connected `G` and `L ≥ 28` there is a block size `M_c` such that for the logarithm radius `r_G`
and the numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` there is a bound `ε₀ > 0` on `ε₁` with the
following property.  In the setting of a step of the order `n` with `ε₁ ≤ ε₀`, in which
`thm:minimiser` holds for the old sequence, and for the mean rule,
`DE(1; 0) A + ½ D²E(1; 0)(A, A) = ½ ⟨A, C^*Δ^{(n)}C A⟩` for every real `A`.

The part of the first order vanishes (`exists_fderiv_stepActionChange_one_zero`), and the part of
the second order is the form of the unit lattice
(`exists_fderiv_fderiv_stepActionChange_one_zero`). -/
theorem exists_taylor_two_stepActionChange [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        ∀ A : D.StepFluct hG n hn,
          fderiv ℝ (D.stepActionChange hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1) 0 A +
              (2 : ℝ)⁻¹ * fderiv ℝ (fderiv ℝ
                (D.stepActionChange hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1)) 0 A A =
            D.stepGaussForm hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V A / 2 := by
  obtain ⟨M₁, h₁⟩ := exists_fderiv_stepActionChange_one_zero hG L
  obtain ⟨M₂, h₂⟩ := exists_fderiv_fderiv_stepActionChange_one_zero hG hL
  refine ⟨max M₁ M₂, fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨ε₁', hε₁', h₁⟩ := h₁ hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨ε₂, hε₂, h₂⟩ := h₂ hr a₀v a₁v B₃ ha₀ ha₁
  refine ⟨min ε₁' ε₂, lt_min hε₁' hε₂, fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε A ↦ ?_⟩
  rw [h₁ hSL hn (hset.mono_blockSize (le_max_left _ _)) hold (hε.trans (min_le_left _ _)) _,
    h₂ hSL hn (hset.mono_blockSize (le_max_right _ _)) hold (hε.trans (min_le_right _ _)) A,
    zero_apply, zero_add, inv_mul_eq_div]

/-- **The remainder of the action vanishes to the third order** (Core, the proof of
`lem:remainder-local`(i): `T₂E_g = -½ ⟨A, C^*Δ^{(n)}C A⟩`, so that `𝐏_g = E_g - T₂E_g`): for a
connected `G` and `L ≥ 28` there is a block size `M_c` such that for the logarithm radius `r_G`
and the numbers `a^v_0, a^v_1, B₃` of `thm:minimiser` there is a bound `ε₀ > 0` on `ε₁` with the
following property.  In the setting of a step of the order `n` with `ε₁ ≤ ε₀`, in which
`thm:minimiser` holds for the old sequence, and for the mean rule,
`𝐏_g(1; A) = O(‖A‖_∞³)` as `A → 0`.

`𝐏_g(1; A) = ½ ⟨A, C^*Δ^{(n)}C A⟩ - E(1; A)` (`stepActionRemainder_eq_sub_stepActionChange`), and
`E(1; ·)` is analytic at `0` (`exists_analyticAt_stepActionChange`), vanishes there
(`exists_stepActionChange_one_zero`) and has the Taylor polynomial `½ ⟨A, C^*Δ^{(n)}C A⟩` of
degree two (`exists_taylor_two_stepActionChange`): the remainder is that of the Taylor polynomial
(`AnalyticAt.isBigO_sub_taylor_two`). -/
theorem isBigO_stepActionRemainder_one [ConnectedSpace G.carrier] (hG : G.LieInput) {L : ℕ}
    (hL : 28 ≤ L) :
    ∃ Mc : ℕ, ∀ {r : ℝ} (hr : G.IsLogRadius r) (a₀v a₁v B₃ : ℝ), 0 < a₀v → 0 < a₁v →
      ∃ ε₀ > (0 : ℝ),
      ∀ {S : Scales}, S.L = L → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R]
        {D : DomainSeq S e he R} {n : ℕ} (hn : n + 1 ≤ S.k) {V : Data G S} {ε₁ : ℝ},
        D.IsStepSetting hr hG a₀v a₁v B₃ Mc n V ε₁ →
        MinimalOrbit hr (D.truncate n) univ hG a₀v a₁v B₃ → ε₁ ≤ ε₀ →
        (fun A : D.StepFluct hG n hn ↦
            D.stepActionRemainder hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1 A) =O[𝓝 0]
          fun A ↦ ‖A‖ ^ 3 := by
  obtain ⟨M₀, h₀⟩ := exists_stepActionChange_one_zero hG L
  obtain ⟨M₁, h₁⟩ := exists_analyticAt_stepActionChange hG hL
  obtain ⟨M₂, h₂⟩ := exists_taylor_two_stepActionChange hG hL
  refine ⟨max M₀ (max M₁ M₂), fun {r} hr a₀v a₁v B₃ ha₀ ha₁ ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h₀⟩ := h₀ hr a₀v a₁v B₃ ha₁
  obtain ⟨ε₁', hε₁', h₁⟩ := h₁ hr a₀v a₁v B₃ ha₀ ha₁
  obtain ⟨ε₂, hε₂, h₂⟩ := h₂ hr a₀v a₁v B₃ ha₀ ha₁
  refine ⟨min ε₀ (min ε₁' ε₂), lt_min hε₀ (lt_min hε₁' hε₂),
    fun {S} hSL {e he R} _ {D n} hn {V ε₁} hset hold hε ↦ ?_⟩
  set E := D.stepActionChange hr hG (TransportRule.mean S hr hG) a₀v a₁v n hn V 1
  have hE₀ : E 0 = 0 := h₀ hSL hn (hset.mono_blockSize (le_max_left _ _)) hold
    (hε.trans (min_le_left _ _)) _
  have hEa : AnalyticAt ℝ E 0 := h₁ hSL hn
    (hset.mono_blockSize ((le_max_left _ _).trans (le_max_right _ _))) hold
    (hε.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hT := h₂ hSL hn (hset.mono_blockSize ((le_max_right _ _).trans (le_max_right _ _))) hold
    (hε.trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine hEa.isBigO_sub_taylor_two.neg_left.congr_left fun A ↦ ?_
  rw [stepActionRemainder_eq_sub_stepActionChange, zero_add, hE₀, smul_eq_mul, one_pow, inv_one,
    one_mul, ← hT A]
  ring

end DomainSeq

end CoreLean.WilsonLoop
