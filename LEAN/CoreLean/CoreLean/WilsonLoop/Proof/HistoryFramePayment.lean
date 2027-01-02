module

public import CoreLean.WilsonLoop.Proof.HistoryConstantDifference
public import CoreLean.WilsonLoop.Proof.HistoryRunMajorants

/-!
# The payment of the histories at the stopping step on a selected run

[WL] forms the credits in the proof of `prop:large-field-weight` with `C_𝖲 + 2` in the place of
`C_𝖲`, and sums over the regions with the full credit `μ_{K'} ≥ 2 · 52⁴ C_𝖲 ℓ^𝖾` of a box.  This
file composes the comparison with the term of small fields (`eq:constant-difference`,
`eq:term-majorant`) and the payment of the histories (`eq:history-payment`) on one run.  In the
conclusion the credit of a box is lowered to `2 · 52⁴ ℓ^𝖾`, our choice in
`ParameterConstants.TubeSetting.HasHistoryMajorants`.  The conclusion with the factor `CS` is
`ParameterConstants.TubeSetting.HistoryRun.IsWL.hasHistoryMajorants_of_isSummedSystem`.

## Main statements

* `ParameterConstants.TubeSetting.HistoryRun.IsWL.exists_historyMajorants_of_pointwise`: the
  majorants and the payment on the last density of the run, with the numbers `V^ω` formed with the
  full factor `CS`.
* `ParameterConstants.TubeSetting.HistoryRun.IsWL.exists_forall_exists_hasHistoryMajorants`: the
  same with `V` existential, as in `ParameterConstants.TubeSetting.HasHistoryMajorants`.

## Implementation notes

The constant `C_V` depends on the gauge group and the two frame bounds only, and the cutoff of the
coupling on `L`, `m`, `B_h` in addition. Both are chosen before the run and its term of small
fields. The numbers form, the summed system, the values at the trivial pair and the estimate on the
support are hypotheses on the frame and the last density of the same run.

To apply these theorems to `exists_eventually_hasHistoryMassBound_of_hasDensities`:

* One still needs `Density.HasNumbersForm` and `StepFrame.HasTrivialPairData` jointly with the
  other hypotheses on one summed run.
* A term with label `Label.top` on that run must supply both the normalisation and the lower
  bound of [WL] `eq:trivial-term-lower`.
* The bounds transfer to `ParameterConstants.TubeSetting.historyDensity`, which keeps the
  first-class choices separate, by `DensityExpansion.HasHistoryMassBound.of_sameHistoryMasses`.
  This uses the volumes by descent of `eq:history-quantities`. Agreement of the masses at each
  label with its history remains open. For volumes read from the labels alone,
  `DensityExpansion.HasLargeFieldMassBound.of_sameLabelMasses` needs only equal label masses.

## References

* [WL] `prop:large-field-weight`, `eq:constant-difference`, `eq:term-majorant`,
  `eq:final-scale-constant`, `eq:history-payment`; Core `prop:large-field-factors`,
  `prop:summed-factors`.
-/

@[expose] public section

noncomputable section

open Finset

namespace CoreLean.WilsonLoop.ParameterConstants.TubeSetting.HistoryRun.IsWL

open Cubes CubeGrid

variable {N : ℕ} [NeZero N]

/-- **The majorants of the terms and the payment of their histories on a selected run, with the
stated credit of a box** ([WL] `prop:large-field-weight`, `eq:constant-difference`,
`eq:term-majorant`, `eq:history-payment`). The normalisation is the factor `e^{-E}` of the given
term of small fields. The numbers `V^ω` are formed with the full factor `CS ≥ 1` in the credits
(`C_𝖲 + 2` in [WL]). [WL] uses the full credit `μ_{K'} ≥ 2 · 52⁴ C_𝖲 ℓ^𝖾` of a box. In the
conclusion it is lowered to `2 · 52⁴ ℓ^𝖾`, the form of
`ParameterConstants.TubeSetting.HasHistoryMajorants`. -/
theorem exists_historyMajorants_of_pointwise (G : GaugeGroup N) [CompactSpace G.carrier]
    (E B : ℝ) : ∃ CV : ℝ, 0 ≤ CV ∧ ∀ (L m : ℕ) (Bh : ℝ), 0 ≤ Bh →
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (PC : ParameterConstants L), PC.m = m → PC.γ ≤ γ₀ →
      ∀ (S : PC.TubeSetting) (x : ℕ → ℝ) (R : S.HistoryRun G)
        (K : DensityConstructionConstants) (Oop : ROperationConstants),
        R.IsWL x K Oop → S.tube.IsHistory S.K S.k x →
        ∀ (heM₁ : R.Φ.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k)
          (E₁ β' cstar CS Cf : ℝ) (i₀ : R.run.last.density.Index),
          1 ≤ CS → R.Φ.HasTrivialPairData S.k le_rfl E B →
          (R.run.last.density.term i₀).label = Label.top S.cubeSystem S.k le_rfl →
          R.run.last.density.HasNumbersForm R.Φ.c R.Φ.s.g R.op R.K.𝔫.F.γr →
          R.Φ.IsSummedSystem R.op R.hL R.s₀ R.K heM₁ E₁ β' (PC.wlCreditData cstar CS) →
          (∀ i : R.run.last.density.Index, (R.run.last.density.term i).label.Z S.k ≠ ∅ →
            R.Φ.HasPointwiseMajorant R.op heM₁ E₁ β' (Cf * (S.cubeSystem.cellNum S.k : ℝ) ^ 4)
              (R.run.last.density.term i) (R.run.last.form i)) →
          R.run.last.density.toDensityExpansion.HasHistoryMajorants le_rfl Bh
            (Cf * (S.cubeSystem.cellNum S.k : ℝ) ^ 4)
            (cstar / 4 * Real.log (S.ref S.k ^ (-2 : ℤ)) ^ (2 * PC.p₁ - 14 * PC.r))
            (2 * 52 ^ 4 * Real.log (S.ref S.k ^ (-2 : ℤ)) ^ (4 * PC.r + 1))
            (R.run.last.density.term i₀).expNegConst fun i Y ↦
              R.run.weightedFactor heM₁ E₁ β' (PC.wlCreditData cstar CS)
                (CV + Bh) i
                (refine (S.cubeSystem.pi S.k le_rfl) (S.cubeSystem.r S.k le_rfl) Y) := by
  obtain ⟨CV, hCV, hterm⟩ := StepFrame.Run.exists_hasTermMajorants_of_hasNumbersForm G E B
  refine ⟨CV, hCV, fun L m Bh hBh ↦ ?_⟩
  obtain ⟨γ₀, hγ₀, hpay⟩ := hasHistoryMajorants_of_isSummedSystem L m hCV hBh
  refine ⟨γ₀, hγ₀, ?_⟩
  intro PC hm hγ S x R K Oop h hx heM₁ E₁ β' cstar CS Cf i₀ hCS hdata htop hform hΦ hpoint
  have ht := hterm R.run hdata i₀ htop hform heM₁ E₁ β' _ hpoint
  have hlog : 0 ≤ Real.log (S.ref S.k ^ (-2 : ℤ)) := by
    have := hΦ.logInv_nonneg S.k le_rfl
    rwa [h.isFor.s_eq, ParameterSystem.stepNumbers_ĝ, logInv_eq_log_zpow] at this
  refine (hpay PC hm hγ S x R K Oop h hx heM₁ E₁ β' cstar CS Cf _ rfl hΦ ht).1.anti_credit
    le_rfl (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hCS)
      (pow_nonneg hlog _))

/-- **The majorants and the payment on a selected run with existential numbers `V`** ([WL]
`eq:term-majorant`, `eq:history-payment`): the conclusion has the form of
`ParameterConstants.TubeSetting.HasHistoryMajorants` at the last step, on the last density of the
run. -/
theorem exists_forall_exists_hasHistoryMajorants (G : GaugeGroup N) [CompactSpace G.carrier]
    (E B : ℝ) (L m : ℕ) {Bh : ℝ} (hBh : 0 ≤ Bh) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (PC : ParameterConstants L), PC.m = m → PC.γ ≤ γ₀ →
      ∀ (S : PC.TubeSetting) (x : ℕ → ℝ) (R : S.HistoryRun G)
        (K : DensityConstructionConstants) (Oop : ROperationConstants),
        R.IsWL x K Oop → S.tube.IsHistory S.K S.k x →
        ∀ (heM₁ : R.Φ.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k)
          (E₁ β' cstar CS Cf : ℝ) (i₀ : R.run.last.density.Index),
          1 ≤ CS → R.Φ.HasTrivialPairData S.k le_rfl E B →
          (R.run.last.density.term i₀).label = Label.top S.cubeSystem S.k le_rfl →
          R.run.last.density.HasNumbersForm R.Φ.c R.Φ.s.g R.op R.K.𝔫.F.γr →
          R.Φ.IsSummedSystem R.op R.hL R.s₀ R.K heM₁ E₁ β' (PC.wlCreditData cstar CS) →
          (∀ i : R.run.last.density.Index, (R.run.last.density.term i).label.Z S.k ≠ ∅ →
            R.Φ.HasPointwiseMajorant R.op heM₁ E₁ β' (Cf * (S.cubeSystem.cellNum S.k : ℝ) ^ 4)
              (R.run.last.density.term i) (R.run.last.form i)) →
          ∃ V, R.run.last.density.toDensityExpansion.HasHistoryMajorants le_rfl Bh
            (Cf * (S.cubeSystem.cellNum S.k : ℝ) ^ 4)
            (cstar / 4 * Real.log (S.ref S.k ^ (-2 : ℤ)) ^ (2 * PC.p₁ - 14 * PC.r))
            (2 * 52 ^ 4 * Real.log (S.ref S.k ^ (-2 : ℤ)) ^ (4 * PC.r + 1))
            (R.run.last.density.term i₀).expNegConst V := by
  obtain ⟨CV, -, h⟩ := exists_historyMajorants_of_pointwise G E B
  obtain ⟨γ₀, hγ₀, h⟩ := h L m Bh hBh
  exact ⟨γ₀, hγ₀, fun PC hm hγ S x R K Oop hR hx heM₁ E₁ β' cstar CS Cf i₀ hCS hdata htop hform
    hΦ hpoint ↦ ⟨_, h PC hm hγ S x R K Oop hR hx heM₁ E₁ β' cstar CS Cf i₀ hCS hdata htop hform
      hΦ hpoint⟩⟩

end CoreLean.WilsonLoop.ParameterConstants.TubeSetting.HistoryRun.IsWL
