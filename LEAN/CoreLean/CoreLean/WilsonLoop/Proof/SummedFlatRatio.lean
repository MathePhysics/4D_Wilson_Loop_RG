module

public import CoreLean.WilsonLoop.Proof.SummedEndpointContinuity
public import CoreLean.WilsonLoop.Proof.RecoveryFlatRatio
public import CoreLean.WilsonLoop.Proof.SingleLoopFlatValue
import CoreLean.WilsonLoop.Proof.FlatFieldBackground
import CoreLean.WilsonLoop.Proof.RunOuterVariables

/-!
# Consecutive flat words from the constants of summed endpoint forms

At the trivial block field the conditional word is a quotient of two sums over the flat
label. A summed family identifies this quotient with the value of a dressed form on a
supported term. For a single loop we can then evaluate the form at the reference data.

## Main statements

* `IsSummedEndpointFamily.conditionalWord_eq_mul_exp_constant` evaluates the word using
  the constant of a specified supported form, assuming its wrapping insertions vanish
  at the reference data.
* `IsSummedEndpointFamily.exists_conditionalWord_eq_mul_exp_constant` obtains a flat
  index for the evaluation when wrapping insertions vanish on all flat forms.
* `wordRatio_eq_exp_of_summedEndpoints` evaluates the quotient at orders `j + 1` and `j`
  on the same refined loop. The exponent includes the difference of the two constants.

## Implementation notes

The identity between a form and the summed loop holds on the support of the term.
`exists_eventually_integrand_ne_zero_flatField` supplies an index with support near the
trivial block field at every order. Both the wrapping condition and the choice of constant
must concern that same index.

On a single loop there are no cross groups. A group with one interval admits the flat
subtraction of `eq:exact-factorisation` under the hypotheses of
`exists_flatSubtraction_on_productionSpace`. The construction must still identify the
wrapping insertion in the selected form with the subtracted insertion. The strong class
already gives vanishing for the deviation species.

At order zero `isSummedEndpointFamily_zero` gives the leading forms with no groups and
constant zero. At positive orders the summed families are needed before recovery of the
step factors. The proof uses only the families at the two orders being compared.

## References

* [WL] `eq:dressed-loop`, `eq:exact-factorisation`, `eq:step-factor`, `lem:flat-values`,
  `eq:flat-value`, `eq:flat-value-ratio` and the argument before `eq:recover-step`.
* Supplement `prop:ensemble-operation`(ii), `prop:flat-values`.
-/

public section

open CoreLean Filter
open scoped Topology

namespace CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting

variable {N L : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N]
  [ConnectedSpace G.carrier] {PC : ParameterConstants L} {P : ZeroCouplingSetting G L}
  {eMc : ℕ} {O : OldTestsConstants} {Hc : HistoryPlaquetteConstants}
  {Z : PC.ChainRunSetting G P eMc O Hc}
  {Λ : ℝ} {c : DressedRunConstants Λ PC.A₁ PC.p₀} {q : ℕ} {hG : G.LieInput}

section

variable {n : ℕ} {hn : n ≤ Z.k} {hq : Z.setting.K - q ≤ Z.setting.mT + Z.k}
  {E : Ensemble (Z.setting.cubeSystem.cellNum (Z.setting.K - q)) G}
  {κ₀ : ℂ}
  {F : ∀ i, BoundLoopForm (Z.readingTerm n hn i) (Z.setting.loopPath hq E)
    (d := fun j ↦ (E.loops.get j).2.dim) (PendingValue G Z.setting.cubeSystem)}
  {W' : ∀ i, ((Z.density n hn).term i).Field → ℂ}

/-- The conditional word of a single loop at order `n` is the normalisation times the
exponential of the constant of a supported flat form ([WL] `lem:flat-values`,
`eq:flat-value`, `eq:flat-value-ratio`). This includes order zero and arbitrary `κ₀`.

The summed family is assumed here (expected from Supplement `prop:ensemble-operation`(ii)),
as is vanishing of the selected form's wrapping insertions at the reference data (expected
from [WL] `eq:exact-factorisation`). The density of the flat part is assumed to have a
representative continuous at the trivial field (`TubeSetting.HasContinuousFlatSum`), which follows
from a run of the Core with the same joint laws whose spaces of pairs agree with those of each step
(`StepFrame.SeqAgree`; `TubeSetting.HasJointLaws.hasContinuousFlatSum`).

The outer variables vanish on the flat term `i` (`RunData.outerVariables_run_eq_zero`). -/
theorem IsSummedEndpointFamily.conditionalWord_eq_mul_exp_constant
    [Subsingleton (Fin E.loops.length)]
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W')
    (hc : Z.setting.HasContinuousFlatSum Z.runData Z.run.β Z.run.x n hn)
    (i : (Z.density n hn).FlatIndex hn)
    (hs : ∀ᶠ V in 𝓝 (1 : GField G (Z.setting.cubeSystem.cellNum n)),
      ((Z.density n hn).term i).integrand ((Z.density n hn).flatField hn
        (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) ≠ 0)
    (hw : (F i).WrappingVanishesAtReference) :
    Z.setting.conditionalWord Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
      (Z.setting.measurable_ensembleObservable hq E) n hn =
        κ₀ * Complex.exp (F i).constant := by
  have : ∀ j : Fin E.loops.length, NeZero (E.loops.get j).2.dim :=
    fun j ↦ Irrep.instNeZeroDim (E.loops.get j).2
  refine (h.conditionalWord_eq_value hc i hs (h.continuousAt_value_flatField i)).trans ?_
  refine (value_onTerm_readingTerm _ hG κ₀ _ _ _).symm.trans ?_
  refine (h.isEndpointFormOf_onTerm_of_flat i).isFullyDressed.value_eq_mul_exp_constant
    (Label.noLargeFields_iff_eq_top.2 i.2) _ (backgroundField_flatField_one i) ?_ hw κ₀
  exact Z.runData.outerVariables_run_eq_zero
    (Density.initialForm (Z.setting.parameterSystem Z.run.x).coupling)
    (fun _ ↦ Density.outerVariables_initialTerm _)
    (TubeSetting.historyCoeff Z.run.β Z.run.x) n hn i.1 (Label.noLargeFields_iff_eq_top.2 i.2) _

/-- A single loop has the value in [WL] `eq:flat-value` for some flat index, without a
support hypothesis. Vanishing of wrapping insertions is assumed here on every flat form
(expected from `eq:exact-factorisation`). As in `conditionalWord_eq_mul_exp_constant`, the
summed family (expected from Supplement `prop:ensemble-operation`(ii)) and the continuity of the
density of the flat part are assumed. -/
theorem IsSummedEndpointFamily.exists_conditionalWord_eq_mul_exp_constant
    [Subsingleton (Fin E.loops.length)]
    (h : Z.IsSummedEndpointFamily c hq E hG κ₀ n hn F W')
    (hc : Z.setting.HasContinuousFlatSum Z.runData Z.run.β Z.run.x n hn)
    (hw : ∀ i : (Z.density n hn).FlatIndex hn, (F i).WrappingVanishesAtReference) :
    ∃ i : (Z.density n hn).FlatIndex hn,
      Z.setting.conditionalWord Z.runData Z.run.β Z.run.x (Z.setting.ensembleObservable hq E)
        (Z.setting.measurable_ensembleObservable hq E) n hn =
          κ₀ * Complex.exp (F i).constant := by
  obtain ⟨i, hs⟩ := Z.exists_eventually_integrand_ne_zero_flatField hn
  exact ⟨i, h.conditionalWord_eq_mul_exp_constant hc i hs (hw i)⟩

end

/-- The quotient before [WL] `eq:recover-step` for step `j + 1` on a loop refined from
level `q`. With the running normalisation of `eq:dressed-loop`, the quotient retains the
line and corner exponent of `eq:step-factor` and the full complex increment of the two
constants in `eq:flat-value`. The values of `z` outside these orders are arbitrary.

At both orders we assume a summed family with a supported form whose wrapping insertions
vanish at the reference data (expected from Supplement `prop:ensemble-operation`(ii) and
[WL] `eq:exact-factorisation`). We also assume at both orders that the density of the flat part is
continuous at the trivial field, as in `conditionalWord_eq_mul_exp_constant`. Identifying the
increment with the ordinary and operation remainders and estimating it are separate steps. -/
theorem wordRatio_eq_exp_of_summedEndpoints [NeZero L]
    (rg : RGConstruction G L) {j : ℕ} (hk : Z.k = j + 1) (hj : j ≤ Z.setting.K - q)
    (hq : Z.setting.K - q ≤ Z.setting.mT + Z.k)
    (C : Loop (Z.setting.cubeSystem.cellNum (Z.setting.K - q))) (π : Irrep G)
    (e : L ^ (Z.setting.K - q - j) * Z.setting.cubeSystem.cellNum (Z.setting.K - q) =
      Z.setting.cubeSystem.cellNum j)
    (hc : ∀ n, j ≤ n → ∀ hn : n ≤ Z.k,
      Z.setting.HasContinuousFlatSum Z.runData Z.run.β Z.run.x n hn)
    (z : ℕ → ℂ)
    (h : ∀ n, j ≤ n → ∀ hn : n ≤ Z.k,
      ∃ (F : ∀ i, BoundLoopForm (Z.readingTerm n hn i)
          (Z.setting.loopPath hq (Ensemble.singleLoop C π))
          (d := fun a ↦ ((Ensemble.singleLoop C π).loops.get a).2.dim)
          (PendingValue G Z.setting.cubeSystem))
        (W' : ∀ i, ((Z.density n hn).term i).Field → ℂ)
        (i : (Z.density n hn).FlatIndex hn),
        Z.IsSummedEndpointFamily c hq (Ensemble.singleLoop C π) hG
          (rg.ensembleStepFactor Z.setting.K q Z.gbar (Ensemble.singleLoop C π) n) n hn F W' ∧
        (∀ᶠ V in 𝓝 (1 : GField G (Z.setting.cubeSystem.cellNum n)),
          ((Z.density n hn).term i).integrand ((Z.density n hn).flatField hn
            (Z.setting.historyForm Z.runData Z.run.β Z.run.x n hn) i V) ≠ 0) ∧
        (F i).WrappingVanishesAtReference ∧
        (F i).constant = z n) :
    Z.run.wordRatio π j (Z.setting.cubeSystem.cellNum j)
      ((C.refine (L ^ (Z.setting.K - q - j))
        (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _)).cast e) =
      Complex.exp (LoopFunctional.flatExponent
        (rg.stepMass Z.setting.K Z.gbar (j + 1) π.character)
        (rg.stepCorner Z.setting.K Z.gbar (j + 1) π.character)
        ((C.refine (L ^ (Z.setting.K - q - j))
          (pow_pos (Nat.pos_of_ne_zero (NeZero.ne L)) _)).cast e) + (z (j + 1) - z j)) := by
  refine Z.wordRatio_eq_exp_of_flat_values rg hk hj hq C π e z ?_
  intro n hjn hn
  obtain ⟨F, W', i, hF, hs, hw, hz⟩ := h n hjn hn
  have : Subsingleton (Fin (Ensemble.singleLoop C π).loops.length) := by
    rw [Ensemble.loops_singleLoop]
    exact inferInstanceAs (Subsingleton (Fin 1))
  rw [hF.conditionalWord_eq_mul_exp_constant (hc n hjn hn) i hs hw, hz]

end CoreLean.WilsonLoop.ParameterConstants.ChainRunSetting
