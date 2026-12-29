module

public import CoreLean.WilsonLoop.Core.GaussianNormalisationDilation
public import CoreLean.WilsonLoop.Core.MeanTransportDilation
public import CoreLean.WilsonLoop.Core.TorusOldActionBound
public import CoreLean.WilsonLoop.Core.UnitFluctDilation

/-!
# The step functional of a torus under a change of units

Two readings `S`, `S'` of the same lattices (`Scales.IsDilation`: the same blocking factor and the
same fine lattice, every length multiplied by `λ`) carry the same step functionals (Core,
`thm:small-field-step`(iii), `eq:step-torus-identity`; `torusStepFunctional`), with the old action
of the earlier steps (Core, `def:old-terms`, `eq:localised-action`; `torusOldAction`).  [WL] uses
this in the proof of `lem:infinite-volume` ("The core's units at the top order `n` are those of the
step `n`"): the families of a step `j < n` and their coefficients `β_j` are read there on the tori
of the step `n`, while `β_j` is defined in the units of the step `j` (`eq:beta-definition`).

## The degrees

Everything the step functional reads is of degree `0` in the units:

* the coupling `g_n`, the coefficients `β_j` and the thresholds of the cut-offs are numbers, the
  same in the two readings: in dimension four the Wilson action `A(U) = Σ_p (1 - re tr U(∂p))` has
  no power of the spacing (`action_cast`), so neither have `g⁻² A(U)` and `β_j A(U)`;
* the averages `M^j`, the gauge-fixing function `𝐆`, the coordinates of the fluctuation and their
  Jacobian read the group elements at the bonds only;
* the fluctuation field `A` is a field of the unit lattice of the step, `a_n⁻¹ A` being the field on
  the bonds of `T^{(n)}` (Core `def:unit-form`), so that `χ(g ‖A(b)‖)` and the Lebesgue measure `dA`
  are the same;
* the form `Γ = C^* Δ^{(n)} C` is of degree `0` (`UnitFormData.IsDilation.unitRealForm_eq`), the
  current `J`, of degree `-3`, being compensated there;
* the minimal configurations `U_p` are the same fields (`stepBackgroundField_cast`) by
  uniqueness in the axial gauge in one of the two readings.

## Main definitions

* `CoreLean.WilsonLoop.Scales.TorusMinimiserHyp` bundles the hypotheses for uniqueness and
  covariance (`DomainSeq.MinimiserUniquenessHyp`, Core `thm:minimiser`(i), (ii)) for the torus
  sequences of positive orders up to that of a step.

## Main statements

* `Scales.IsDilation.torusBackground_cast`, `torusReference_cast`, `gaugeFixingFunction_cast`: the
  minimal configurations, the reference field and the gauge-fixing function in the two readings.
* `Scales.IsDilation.isDilation_torusUnitFluctData` identifies the two readings of the torus
  data, so `UnitFluctData.IsDilation.integral_eq` applies to the integral.
* `Scales.IsDilation.torusFluctFunctional_cast`, `torusStepFunctional_cast`,
  `torusOldAction_cast`: **the fluctuation part, the step functional and the old action are the same
  in the two readings**; the functional of a level (`torusLevelFunctional`) is the step functional
  with the old action.

## Implementation notes

The fluctuation fields of the two readings are functions on bonds of lattices whose sizes agree
only propositionally.  The integral of the torus is by definition the one of the unit lattice
(`UnitFluctData.integral`, `Core/UnitFluctIntegral.lean`), where the sizes are variables and the
transport is a substitution (`UnitFluctData.integral_cast`).

## References

* Core `thm:small-field-step`, `eq:step-torus-identity`, `eq:localised-action`, `def:old-terms`,
  `def:fluctuation-remainder`, `eq:fluctuation-weight`, `def:unit-form`, `thm:minimiser`.
* [WL] `eq:beta-definition`, the proof of `lem:infinite-volume` (the change of units).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

variable {N : ℕ}

open _root_.CoreLean.GaugeGroup

section Torus

variable [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r)
  (hG : G.LieInput) (S : Scales) (e : ℕ) (he : e ≤ S.mT) (R : ℕ) [NeZero R] (a₀v a₁v : ℝ)

variable {e} in
/-- **Hypotheses for uniqueness and covariance on the torus** (Core, `thm:minimiser`(i), (ii)).
For each order `1 ≤ p ≤ q` the sequence `𝕋 = Ω_1 = ⋯ = Ω_p` with support `𝕋` satisfies
`DomainSeq.MinimiserUniquenessHyp`. At order `0` the minimal configuration is the field itself
(`torusBackground_zero`), and nothing is asked. -/
def Scales.TorusMinimiserHyp (B₃ : ℝ) (q : ℕ) : Prop :=
  ∀ p (hp : p ≤ S.k), 1 ≤ p → p ≤ q →
    (DomainSeq.torus S e he R p hp).MinimiserUniquenessHyp hr univ hG a₀v a₁v B₃

variable {hr hG S e he R a₀v a₁v} in
/-- The hypotheses up to the order `q` contain those up to an earlier order. -/
theorem Scales.TorusMinimiserHyp.mono {B₃ : ℝ} {q q' : ℕ}
    (H : S.TorusMinimiserHyp hr hG he R a₀v a₁v B₃ q) (hq : q' ≤ q) :
    S.TorusMinimiserHyp hr hG he R a₀v a₁v B₃ q' :=
  fun p hp h1 hpq ↦ H p hp h1 (hpq.trans hq)

end Torus

/-! ### The objects of a step in two readings -/

namespace Scales.IsDilation

variable {G : GaugeGroup N} {S S' : Scales} (h : S.IsDilation S')

/-- **The gauge-fixing function is the same in the two readings** (Core,
`eq:gauge-fixing-function`), at all the points of `T^{(n+1)}`, for related rules of transports. -/
theorem gaugeFixingFunction_cast {𝔱 : TransportRule G S} {𝔱' : TransportRule G S'}
    (h𝔱 : 𝔱.IsDilation h 𝔱') {n : ℕ} (hn : n + 1 ≤ S.k) (hn' : n + 1 ≤ S'.k)
    (V : GField G (S.cellNum n)) :
    𝔱'.gaugeFixingFunction n hn' univ (V.cast (h.cellNum_eq n)) =
      𝔱.gaugeFixingFunction n hn univ V := by
  refine (sum_equiv (Site.castEquiv (h.cellNum_eq n)) (fun z ↦ ?_) fun z _ ↦ ?_).symm
  · simp only [mem_offCentrePoints, mem_univ, true_and, Site.castEquiv_apply,
      h.blockCentre_cast hn hn', ne_eq, Site.cast_inj]
  · rw [Site.castEquiv_apply, h𝔱.transport_cast n hn hn']

variable [NeZero N] [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput)
  {e : ℕ} (he : e ≤ S.mT) (he' : e ≤ S'.mT) (R : ℕ) [NeZero R] {a₀v a₁v B₃ : ℝ}

include h in
/-- **The minimal configuration `U_p(W)` of the torus is the same field in the two readings**
(`stepBackgroundField_cast`) under `Scales.TorusMinimiserHyp` in the second reading. At `p = 0`
it is the field itself. -/
theorem torusBackground_cast {p q : ℕ} (hp : p ≤ S.k) (hp' : p ≤ S'.k) (hpq : p ≤ q)
    (H : S'.TorusMinimiserHyp hr hG he' R a₀v a₁v B₃ q) (W : GField G (S.cellNum p)) :
    torusBackground hr hG S' e he' R a₀v a₁v p hp' (W.cast (h.cellNum_eq p)) =
      (torusBackground hr hG S e he R a₀v a₁v p hp W).cast h.size_eq := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · rw [torusBackground_zero, torusBackground_zero, GField.cast_cast, GField.cast_cast]
  · rw [torusBackground_of_ne_zero _ _ _ _ _ _ _ _ _ hp0.ne',
      torusBackground_of_ne_zero _ _ _ _ _ _ _ _ _ hp0.ne', Data.ofLayer_cast h,
      (H p hp' hp0 hpq).stepBackgroundField_cast hr
        (DomainSeq.isDilation_torus h he he' R R hp hp') (TransportRule.isDilation_mean h hr hG)
        (Site.map_castEquiv_univ h.size_eq).symm]

variable {n : ℕ} (hn : n + 1 ≤ S.k) (hn' : n + 1 ≤ S'.k)

/-- **The reference field `V^{(n)} = M^n(U_{n+1})` is the same in the two readings** (Core,
`eq:evaluation-field`). -/
theorem torusReference_cast (H : S'.TorusMinimiserHyp hr hG he' R a₀v a₁v B₃ (n + 1))
    (W : GField G (S.cellNum (n + 1))) :
    torusReference hr hG S' e he' R a₀v a₁v n hn' (W.cast (h.cellNum_eq (n + 1))) =
      (torusReference hr hG S e he R a₀v a₁v n hn W).cast (h.L_mul_cellNum_eq (n + 1)) := by
  simp only [torusReference_eq_fieldAverage, h.torusBackground_cast hr hG he he' R hn hn' le_rfl H,
    h.fieldAverage_cast hr (n.le_succ.trans hn) (n.le_succ.trans hn'), GField.cast_cast]

/-! ### The step functional in two readings -/

variable (g₀ : ℝ) (χ₀ : ℝ → ℝ) {E : GField G S.size → ℝ} {E' : GField G S'.size → ℝ}

/-- **The terms of the exponent which read the field of `T^{(n)}` are the same in the two
readings**, for old actions which are: the Wilson action has no power of the spacing
(`action_cast`), and the minimal configuration and the gauge-fixing function are the same. -/
theorem torusFieldExponent_cast (hE : ∀ U, E' (U.cast h.size_eq) = E U)
    (H : S'.TorusMinimiserHyp hr hG he' R a₀v a₁v B₃ (n + 1)) (V : GField G (S.cellNum n)) :
    torusFieldExponent hr hG S' e he' R a₀v a₁v n hn' g₀ E' (V.cast (h.cellNum_eq n)) =
      torusFieldExponent hr hG S e he R a₀v a₁v n hn g₀ E V := by
  rw [torusFieldExponent, torusFieldExponent,
    h.torusBackground_cast hr hG he he' R (by omega) (by omega) n.le_succ H,
    h.gaugeFixingFunction_cast (TransportRule.isDilation_mean h hr hG) hn hn', hE,
    GField.toConfig_cast, action_cast]

/-- **The terms of the exponent at the background `U_{n+1}` are the same in the two readings**, for
old actions which are. -/
theorem torusBackgroundExponent_cast (hE : ∀ U, E' (U.cast h.size_eq) = E U)
    (H : S'.TorusMinimiserHyp hr hG he' R a₀v a₁v B₃ (n + 1))
    (W : GField G (S.cellNum (n + 1))) :
    torusBackgroundExponent hr hG S' e he' R a₀v a₁v n hn' g₀ E' (W.cast (h.cellNum_eq (n + 1))) =
      torusBackgroundExponent hr hG S e he R a₀v a₁v n hn g₀ E W := by
  rw [torusBackgroundExponent, torusBackgroundExponent,
    h.torusBackground_cast hr hG he he' R hn hn' le_rfl H, hE, GField.toConfig_cast, action_cast]

/-- The unit fluctuation data of a torus are related by dilation (Core,
`eq:step-torus-identity`; [WL], `lem:infinite-volume`). The old actions agree under transport
and the minimal configurations are unique in the second reading. -/
theorem isDilation_torusUnitFluctData (hE : ∀ U, E' (U.cast h.size_eq) = E U)
    (H : S'.TorusMinimiserHyp hr hG he' R a₀v a₁v B₃ (n + 1))
    (W : GField G (S.cellNum (n + 1))) :
    ((torusUnitFluctData hr hG S e he R a₀v a₁v n hn g₀ E W).cast h.L_eq.symm
      (h.cellNum_eq (n + 1))).IsDilation
      (torusUnitFluctData hr hG S' e he' R a₀v a₁v n hn' g₀ E'
        (W.cast (h.cellNum_eq (n + 1)))) where
  form := by
    rw [UnitFluctData.cast_d, torusUnitFluctData_d, torusUnitFluctData_d,
      h.torusBackground_cast hr hG he he' R hn hn' le_rfl H, GField.toConfig_cast]
    exact h.isDilation_torusUnitData hG he he' R r hn hn' _
  V_eq := h.torusReference_cast hr hG he he' R hn hn' H W
  g_eq := rfl
  K_eq := by
    funext Y
    rw [UnitFluctData.cast_K, torusUnitFluctData_K, torusUnitFluctData_K, GField.cast_cast,
      ← h.torusFieldExponent_cast hr hG he he' R hn hn' g₀ hE H, GField.cast_cast]
  c_eq := h.torusBackgroundExponent_cast hr hG he he' R hn hn' g₀ hE H W

/-- **The fluctuation integral of a step is the same in the two readings** (Core,
`eq:step-torus-identity`; [WL], the proof of `lem:infinite-volume`: the change of units), with the
same coupling and cut-off and with old actions which are the same. -/
theorem torusFluctIntegral_cast (hE : ∀ U, E' (U.cast h.size_eq) = E U)
    (H : S'.TorusMinimiserHyp hr hG he' R a₀v a₁v B₃ (n + 1))
    (W : GField G (S.cellNum (n + 1))) :
    torusFluctIntegral hr hG S' e he' R a₀v a₁v n hn' g₀ χ₀ E' (W.cast (h.cellNum_eq (n + 1))) =
      torusFluctIntegral hr hG S e he R a₀v a₁v n hn g₀ χ₀ E W := by
  rw [torusFluctIntegral_eq_unitFluctData, torusFluctIntegral_eq_unitFluctData,
    (h.isDilation_torusUnitFluctData hr hG he he' R hn hn' g₀ hE H W).integral_eq hG,
    UnitFluctData.integral_cast]

/-- **The fluctuation part of the step functional is the same in the two readings**
(`torusFluctIntegral_cast`). -/
theorem torusFluctFunctional_cast (hE : ∀ U, E' (U.cast h.size_eq) = E U)
    (H : S'.TorusMinimiserHyp hr hG he' R a₀v a₁v B₃ (n + 1))
    (W : GField G (S.cellNum (n + 1))) :
    torusFluctFunctional hr hG S' e he' R a₀v a₁v n hn' g₀ χ₀ E' (W.cast (h.cellNum_eq (n + 1))) =
      torusFluctFunctional hr hG S e he R a₀v a₁v n hn g₀ χ₀ E W :=
  congrArg Real.log (h.torusFluctIntegral_cast hr hG he he' R hn hn' g₀ χ₀ hE H W)

/-- **The step functional is the same in the two readings** (Core, `eq:step-torus-identity`; [WL],
the proof of `lem:infinite-volume`: the change of units): the normalisation `Z^{(n)}(U_{n+1})`
(`gaussianNormalisation_cast`) and the fluctuation part are. -/
theorem torusStepFunctional_cast (hE : ∀ U, E' (U.cast h.size_eq) = E U)
    (H : S'.TorusMinimiserHyp hr hG he' R a₀v a₁v B₃ (n + 1))
    (W : GField G (S.cellNum (n + 1))) :
    torusStepFunctional hr hG S' e he' R a₀v a₁v n hn' g₀ χ₀ E' (W.cast (h.cellNum_eq (n + 1))) =
      torusStepFunctional hr hG S e he R a₀v a₁v n hn g₀ χ₀ E W := by
  rw [torusStepFunctional, torusStepFunctional,
    h.torusFluctFunctional_cast hr hG he he' R hn hn' g₀ χ₀ hE H,
    h.torusBackground_cast hr hG he he' R hn hn' le_rfl H, GField.toConfig_cast,
    h.gaussianNormalisation_cast hG he he' R r hn hn']

variable (g β : ℕ → ℝ) (χ : ℕ → ℝ → ℝ)

/-- **The old action of the steps `1, …, j` is the same in the two readings** (Core,
`def:old-terms`, `eq:localised-action`; [WL], the proof of `lem:infinite-volume`(i), (ii): the
steps `j < n` on the tori of the step `n`), with the same couplings, coefficients `β` and cut-offs,
for a step `j` which both readings have: by induction on the steps, the averages `M^{i+1} U` being
the same (`fieldAverage_cast`) and `β_{i+1} A(U)` having no power of the spacing. -/
theorem torusOldAction_cast {j : ℕ} (hj : j ≤ S.k) (hj' : j ≤ S'.k)
    (H : S'.TorusMinimiserHyp hr hG he' R a₀v a₁v B₃ j)
    (U : GField G S.size) :
    torusOldAction hr hG S' e he' R a₀v a₁v g β χ j (U.cast h.size_eq) =
      torusOldAction hr hG S e he R a₀v a₁v g β χ j U := by
  induction j generalizing U with
  | zero => rfl
  | succ i ih =>
    have ih' := ih (by omega) (by omega) (H.mono i.le_succ)
    rw [torusOldAction_succ _ _ _ _ _ _ _ _ _ _ _ hj', torusOldAction_succ _ _ _ _ _ _ _ _ _ _ _ hj,
      ih', h.fieldAverage_cast hr hj hj', GField.toConfig_cast, action_cast,
      torusLevelFunctional, torusLevelFunctional,
      h.torusStepFunctional_cast hr hG he he' R hj hj' (g i) (χ i) ih' H]

end Scales.IsDilation

end CoreLean.WilsonLoop
