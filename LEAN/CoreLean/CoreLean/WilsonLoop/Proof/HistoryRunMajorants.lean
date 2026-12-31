module

public import CoreLean.WilsonLoop.Proof.HistoryChainWeight
public import CoreLean.WilsonLoop.Proof.CoreRun
public import CoreLean.WilsonLoop.Core.SmallCouplings
public import CoreLean.WilsonLoop.Core.StepRelativeRate
public import CoreLean.WilsonLoop.Core.CreditStep

/-!
# History majorants on a selected run — [WL] `prop:large-field-weight`

## Main definitions

* `historyCountThreshold` is the lower bound on the logarithm that pays for volume and counting.
* `ParameterConstants.wlCreditData` gives the credits of [WL] on a selected run.

## Main statements

* `CubeSystem.PaysHistoryCount.of_logInv_ge` pays for the continued volume and for counting
  with the single unit of the exponent in Core `eq:summed-step`.
* `StepFrame.Run.HasTermMajorants.hasHistoryMajorants_of_isSummedSystem` fixes the witness
  to the credited relative factor with the full exponential of the history.
* `StepFrame.Run.HasTermMajorants.tsum_mass_mul_exp_historyVolume_le` sums over the indices
  of the last density using the continued volume, before grouping terms by label.
* `ParameterConstants.TubeSetting.HistoryRun.IsWL.hasHistoryMajorants_of_isSummedSystem`
  gives both conclusions at the parameters of [WL] with a uniform coupling cutoff.

## Implementation notes

A retained component of the second class can lose earlier orders from its label. The continued
volume is read by descent through the operation. Both estimates are conditional on the term
majorants and the summed system for the same frame. Existence of such runs is separate.

## References

[WL] `eq:history-quantities`, `eq:term-majorant`, `eq:history-payment`, and the sum over the
terms in `prop:large-field-weight`. Core `def:relative-factor`, `prop:summed-factors`.
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped ENNReal NNReal

namespace CoreLean.WilsonLoop

open Cubes CubeGrid

/-! ### The count after the payment for the volume -/

/-- A lower bound on `logInv γ` sufficient for [WL] `eq:history-payment`. Each of the
new volume and the count may use half the exponent per cube of Core `eq:summed-step`. -/
def historyCountThreshold (L M : ℕ) (B : ℝ) : ℝ :=
  max 1 (max (2 * B * ((L : ℝ) ^ 4 * (M * L : ℝ) ^ 4))
    (2 * ((L ^ 4 + 3 * M ^ 4 : ℕ) : ℝ)))

/-- The smallness in [WL] `eq:history-payment` depends only on the block sizes and the
coefficient of the history, uniformly in the torus and the number of steps. -/
theorem exists_gamma_historyCountThreshold (L M : ℕ) (B : ℝ) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ < 1 ∧ ∀ γ, 0 < γ → γ ≤ γ₀ →
      historyCountThreshold L M B ≤ logInv γ :=
  exists_gamma_of_eventually (eventually_ge_atTop (historyCountThreshold L M B))

/-- **Paying the count** in [WL] `eq:history-payment`. At the upper bound for `R_{j+1}`
the volume still costs at most half the exponent, leaving at least `L⁴ + 3 M⁴`. -/
theorem CubeSystem.PaysHistoryCount.of_logInv_ge {C : CubeSystem} {s : StepNumbers}
    {D : ThresholdData} {n : ℕ} {e B : ℝ} (hn : n ≤ C.k) (hs : s.IsAdmissible D C)
    (he : e = 4 * D.r + 1) (hB : 0 ≤ B)
    (hγ : historyCountThreshold C.L C.M B ≤ logInv D.γ) :
    C.PaysHistoryCount s e B n := by
  subst e
  rw [historyCountThreshold, max_le_iff, max_le_iff] at hγ
  obtain ⟨h₁, hcost, hmarks⟩ := hγ
  have hℓ (j : ℕ) (hj : j ≤ C.k) : 1 ≤ logInv (s.ĝ j) := h₁.trans (hs.logInv_ge hj)
  have hr : 0 ≤ D.r := by linarith only [D.two_le_r]
  have hR (j : ℕ) (hj : j < C.k) : (C.R (j + 1) : ℝ) ≤ C.L * logInv (s.ĝ j) ^ D.r := by
    have hsucc := hℓ (j + 1) hj
    exact (hs.R_le hj hsucc).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (zero_le_one.trans hsucc) (hs.logInv_le j.le_succ hj) hr)
      (Nat.cast_nonneg _))
  have hpay := CubeSystem.paysHistoryVolume_of_R_le (C := C) (ℓ := fun j ↦ logInv (s.ĝ j))
    (mul_nonneg zero_le_two hB) (fun j hj ↦ hℓ j hj.le) hR
    (fun _ hj ↦ hcost.trans (hs.logInv_ge hj.le))
  have hx (j : ℕ) (hj : j < n) :
      ((C.L ^ 4 + 3 * C.M ^ 4 : ℕ) : ℝ) ≤ C.historyStepExponent s (4 * D.r + 1) B j := by
    have hjk := hj.le.trans hn
    have hc := Real.self_le_rpow_of_one_le (hℓ j hjk) (show 1 ≤ 4 * D.r + 1 by linarith only [hr])
    have hhalf := hpay.historyStepExponent_nonneg hn j hj
    unfold CubeSystem.historyStepExponent at hhalf ⊢
    linarith only [hhalf, hmarks.trans ((hs.logInv_ge hjk).trans hc)]
  refine ⟨fun j hj ↦ (Nat.cast_nonneg _).trans (hx j hj), fun j hj ↦ ?_⟩
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _),
    ← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
    (by linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])).trans (hx j hj)

/-! ### The last density of an arbitrary run -/

namespace StepFrame.Run.HasTermMajorants

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem}
  {Φ : StepFrame C G} {n : ℕ} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers}
  {K : StepConsts G} {hn : n ≤ C.k} (𝓡 : Φ.Run op hL s₀ K n hn)
  {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' : ℝ} {𝔠 : CreditData}
  {A CV ι μ : ℝ} {s : ℝ≥0}

/-- **The fixed witness** of [WL] `prop:large-field-weight` from the summed system of
Core `prop:summed-factors`. The history coefficient is nonnegative since the label can
record less volume than descent through the operations. -/
theorem hasHistoryMajorants_of_isSummedSystem {Bh : ℝ≥0}
    (hm : 𝓡.HasTermMajorants heM₁ E₁ β' A CV s)
    (hΦ : Φ.IsSummedSystem op hL s₀ K heM₁ E₁ β' 𝔠)
    (hcount : C.PaysHistoryCount Φ.s 𝔠.e (CV + Bh) n)
    (hι : ι ≤ 𝔠.reserve Φ.s n) (hμ : μ ≤ 𝔠.boxCredit C Φ.s n) :
    𝓡.last.density.toDensityExpansion.HasHistoryMajorants hn Bh A ι μ s fun i Y ↦
      𝓡.weightedFactor heM₁ E₁ β' 𝔠 (CV + Bh) i (refine (C.pi n hn) (C.r n hn) Y) :=
  hm.hasHistoryMajorants_of_payment 𝓡 hι hμ (hΦ.toIsCreditSystem.stepCredit_nonneg hn) Bh.coe_nonneg
    (𝓡.tsum_prod_weightedFactor_le_one hΦ hcount)

/-- **The sum over the terms** of [WL] `prop:large-field-weight` for a nonempty region.
The sum is over indices of the last density after the operation. Its weights use descent
through all retained components and need not be constant on the fibres of the label. -/
theorem tsum_mass_mul_exp_historyVolume_le {Bh : ℝ}
    (hm : 𝓡.HasTermMajorants heM₁ E₁ β' A CV s)
    (hΦ : Φ.IsSummedSystem op hL s₀ K heM₁ E₁ β' 𝔠)
    (hcount : C.PaysHistoryCount Φ.s 𝔠.e (CV + Bh) n)
    (hι : ι ≤ 𝔠.reserve Φ.s n) (hμ : μ ≤ 𝔠.boxCredit C Φ.s n)
    (U : Finset (C.r n hn).Idx) (hU : U.Nonempty) :
    ∑' i : {i : 𝓡.last.density.Index //
        (𝓡.last.density.term i).label.Z n = (C.r n hn).unionSites U},
      (𝓡.last.density.toDensityExpansion.term i.1).mass *
        ∏ X : (𝓡.last.density.term i.1).label.largeComponents,
          ENNReal.ofReal (Real.exp (Bh * 𝓡.historyVolume i.1 X)) ≤
      s * ENNReal.ofReal (Real.exp A) *
        ∏ Y ∈ touchComponents U, ENNReal.ofReal (Real.exp (-C.componentCredit hn ι μ Y)) := by
  have hpaid := 𝓡.tsum_prod_weightedFactor_le_one hΦ hcount ((C.r n hn).unionSites U)
  refine (tsum_le_tsum fun i ↦ ?_).trans
    (ENNReal.tsum_mul_left.trans_le ((mul_le_mul' le_rfl hpaid).trans_eq (mul_one _)))
  have hi : (𝓡.last.density.term i.1).label.Z n ≠ ∅ := by
    rw [i.2]
    exact (unionSites_nonempty.2 hU).ne_empty
  have hmass := hm.mass_mul_exp_historyVolume_le 𝓡 hι hμ
    (hΦ.toIsCreditSystem.stepCredit_nonneg hn) (Bh := Bh) i.1 hi
  rw [Label.prod_largeComponents_eq i.2 (fun Y ↦ Real.exp (-C.componentCredit hn ι μ Y)),
    ENNReal.ofReal_mul (Real.exp_pos _).le,
    ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le, ← mul_assoc (s : ℝ≥0∞)] at hmass
  exact hmass

end StepFrame.Run.HasTermMajorants

/-! ### The reference couplings and credits of a tube -/

/-- Core `prop:summed-factors` pays the full box credit of [WL] `prop:large-field-weight`,
including the factor `CS`. Only the extra rare-step factor is discarded. -/
theorem CreditData.mul_rpow_le_boxCredit {C : CubeSystem} {𝔠 : CreditData} {s : StepNumbers}
    {j : ℕ} (hCS : 0 ≤ 𝔠.CS) (hℓ : 0 ≤ logInv (s.ĝ j)) :
    2 * 52 ^ 4 * 𝔠.CS * logInv (s.ĝ j) ^ 𝔠.e ≤ 𝔠.boxCredit C s j := by
  rw [boxCredit, cubeCost, mul_assoc (2 : ℝ) (52 ^ 4) 𝔠.CS, mul_assoc (2 : ℝ) (52 ^ 4 * 𝔠.CS)]
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right zero_le_two (one_le_rareFactor j))
    (mul_nonneg (mul_nonneg (by positivity) hCS) (Real.rpow_nonneg hℓ _))

/-- The credits in [WL] `prop:large-field-weight`, with the exponents of Core
`prop:large-field-factors`. -/
@[simps] def ParameterConstants.wlCreditData {L : ℕ} (PC : ParameterConstants L)
    (cstar CS : ℝ) : CreditData :=
  ⟨cstar, 2 * PC.p₁ - 14 * PC.r, CS, 4 * PC.r + 1⟩

/-- The real power in Core's cube cost is the natural power of the logarithm in
[WL] `prop:large-field-weight`. -/
theorem ParameterConstants.rpow_wlCreditData_e {L : ℕ} (PC : ParameterConstants L)
    (cstar CS y : ℝ) : y ^ (PC.wlCreditData cstar CS).e = y ^ (4 * PC.r + 1) := by
  rw [← Real.rpow_natCast y]
  simp

namespace ParameterConstants.TubeSetting.HistoryRun.IsWL

/-- **Both history estimates for a selected run** ([WL] `prop:large-field-weight`,
`eq:term-majorant`, `eq:history-payment`). The cutoff is chosen before the tube, the history
and the run. The witness on components of the region is fixed, and the sum retains the full
volume on the original indices. Both use the full factor `CS` in the box credit. The
normalisation can in particular be `t₀.expNegConst` for the selected term of small fields. -/
theorem hasHistoryMajorants_of_isSummedSystem (L m : ℕ) {CV Bh : ℝ}
    (hCV : 0 ≤ CV) (hBh : 0 ≤ Bh) :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ (PC : ParameterConstants L), PC.m = m → PC.γ ≤ γ₀ →
      ∀ {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
        (S : PC.TubeSetting) (x : ℕ → ℝ) (R : S.HistoryRun G)
        (K : DensityConstructionConstants) (Oop : ROperationConstants),
        R.IsWL x K Oop → S.tube.IsHistory S.K S.k x →
        ∀ (heM₁ : R.Φ.c.minimiser.eM₁ ≤ S.cubeSystem.mT + S.cubeSystem.k)
          (E₁ β' cstar CS Cf : ℝ) (s : ℝ≥0) {y : ℝ},
          Real.log (S.ref S.k ^ (-2 : ℤ)) = y →
          R.Φ.IsSummedSystem R.op R.hL R.s₀ R.K heM₁ E₁ β'
            (PC.wlCreditData cstar CS) →
          R.run.HasTermMajorants heM₁ E₁ β' (Cf * (S.cubeSystem.cellNum S.k : ℝ) ^ 4) CV s →
          (R.run.last.density.toDensityExpansion.HasHistoryMajorants le_rfl Bh
            (Cf * (S.cubeSystem.cellNum S.k : ℝ) ^ 4)
            (cstar / 4 * y ^ (2 * PC.p₁ - 14 * PC.r))
            (2 * 52 ^ 4 * CS * y ^ (4 * PC.r + 1)) s fun i Y ↦
              R.run.weightedFactor heM₁ E₁ β' (PC.wlCreditData cstar CS)
                (CV + Bh) i (refine (S.cubeSystem.pi S.k le_rfl) (S.cubeSystem.r S.k le_rfl) Y)) ∧
          ∀ U : Finset (S.cubeSystem.r S.k le_rfl).Idx, U.Nonempty →
            ∑' i : {i : R.run.last.density.Index // (R.run.last.density.term i).label.Z S.k =
                (S.cubeSystem.r S.k le_rfl).unionSites U},
              (R.run.last.density.toDensityExpansion.term i.1).mass *
                ∏ X : (R.run.last.density.term i.1).label.largeComponents,
                  ENNReal.ofReal (Real.exp (Bh * R.run.historyVolume i.1 X)) ≤
              s * ENNReal.ofReal (Real.exp (Cf * (S.cubeSystem.cellNum S.k : ℝ) ^ 4)) *
                ∏ Y ∈ touchComponents U, ENNReal.ofReal (Real.exp
                  (-S.cubeSystem.componentCredit (j := S.k) le_rfl
                    (cstar / 4 * y ^ (2 * PC.p₁ - 14 * PC.r))
                    (2 * 52 ^ 4 * CS * y ^ (4 * PC.r + 1)) Y)) := by
  obtain ⟨γ₀, h₀, _, hcut⟩ := exists_gamma_historyCountThreshold L (L ^ m) (CV + Bh)
  refine ⟨γ₀, h₀, ?_⟩
  intro PC hm hγ N _ G _ S x R K Oop h hx heM₁ E₁ β' cstar CS Cf s y hy hΦ ht
  have hpos := PC.isSmallCoupling.γ_pos
  have hs := h.isAdmissible hx hpos fun j _ ↦ S.tube.ref_le_gamma (S.K - j)
  have hsmall : historyCountThreshold S.cubeSystem.L S.cubeSystem.M (CV + Bh) ≤
      logInv PC.γ := by
    rw [CubeSystem.M, S.cubeSystem_L, S.cubeSystem_eM, hm]
    exact hcut _ hpos hγ
  have hcount : S.cubeSystem.PaysHistoryCount R.Φ.s (PC.wlCreditData cstar CS).e
      (CV + Bh) S.k := .of_logInv_ge le_rfl hs rfl (add_nonneg hCV hBh) hsmall
  have hlog : logInv (R.Φ.s.ĝ S.k) = y := by
    rw [h.isFor.s_eq, ParameterSystem.stepNumbers_ĝ, logInv_eq_log_zpow, hy]
  have hι : cstar / 4 * y ^ (2 * PC.p₁ - 14 * PC.r) =
      (PC.wlCreditData cstar CS).reserve R.Φ.s S.k := by
    simp [CreditData.reserve, CreditData.gain, hlog, div_mul_eq_mul_div]
  have hμ : 2 * 52 ^ 4 * CS * y ^ (4 * PC.r + 1) ≤
      (PC.wlCreditData cstar CS).boxCredit S.cubeSystem R.Φ.s S.k := by
    refine le_of_eq_of_le ?_ (CreditData.mul_rpow_le_boxCredit hΦ.CS_nonneg
      (hΦ.logInv_nonneg S.k le_rfl))
    rw [hlog, ParameterConstants.rpow_wlCreditData_e, ParameterConstants.wlCreditData_CS]
  exact ⟨ht.hasHistoryMajorants_of_isSummedSystem (Bh := ⟨Bh, hBh⟩) R.run hΦ hcount hι.le hμ,
    ht.tsum_mass_mul_exp_historyVolume_le R.run hΦ hcount hι.le hμ⟩

end ParameterConstants.TubeSetting.HistoryRun.IsWL

end CoreLean.WilsonLoop
