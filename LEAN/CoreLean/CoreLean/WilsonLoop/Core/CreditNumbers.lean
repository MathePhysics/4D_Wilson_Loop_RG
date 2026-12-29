module

public import CoreLean.WilsonLoop.Core.AdmissibleSystemOfNumbers
public import CoreLean.WilsonLoop.Core.ClockBound
public import CoreLean.WilsonLoop.Core.RareStepsDepth
public import CoreLean.WilsonLoop.Core.RunWidths
public import CoreLean.WilsonLoop.Core.UntreatedRegular

/-!
# The numbers of the credits for small couplings

Core (`BALABAN_CORE.tex`), the proof of `prop:large-field-factors`, step (1): for a small `γ` the conditions on the numbers in the count of the steps and of the operations hold for every admissible system of parameters.

* `CreditData.maxClock_le`: `N*_j ≤ 3 + C_N (3 + log ℓ_j)`.
* `CreditData.HasCreditCondition`: the second inequality of `eq:credit-condition` at every order.
* `forSmall_creditNumbers`: the conditions on the numbers.
* `StepFrame.IsFor.isClockSystem`: the conditions in the bound of the clocks.
-/

@[expose] public section

open Filter Topology Finset

noncomputable section

namespace CoreLean.WilsonLoop

namespace CreditData

/-- **The number `N*_j` is at most logarithmic in `ℓ_j`** (Core, the proof of `prop:large-field-factors`, step (1)). -/
theorem maxClock_le {C : CubeSystem} {op : ℕ → ROperationParams} {ℓ : ℕ → ℝ} {j : ℕ} {cN : ℝ} (hcN : 0 ≤ cN) (hj : 1 ≤ ℓ j) (hν : ∀ i ≤ C.k, (stepsToTreatment C op i : ℝ) ≤ cN * (1 + Real.log (ℓ i))) (h0 : ∀ i ≤ C.k, 1 ≤ ℓ i)
    (hℓ : ∀ i ≤ C.k, j ≤ i + 2 → ℓ i ≤ 3 * ℓ j) : (maxClock C op j : ℝ) ≤ 3 + cN * (3 + Real.log (ℓ j)) := by
  have hlog : 0 ≤ Real.log (ℓ j) := Real.log_nonneg hj
  have h3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h1 : (Icc (max (j - 2) 1) C.k).sup (stepsToTreatment C op) ≤ ⌊cN * (3 + Real.log (ℓ j))⌋₊ := Finset.sup_le fun i hi ↦ by
    obtain ⟨hi1, hi2⟩ := mem_Icc.1 hi
    refine Nat.le_floor ((hν i hi2).trans (mul_le_mul_of_nonneg_left ?_ hcN))
    have h4 := Real.log_le_log (one_pos.trans_le (h0 i hi2)) (hℓ i hi2 (by omega))
    rw [Real.log_mul (by norm_num) (one_pos.trans_le hj).ne'] at h4
    linarith only [h3, h4]
  have h2 : (((Icc (max (j - 2) 1) C.k).sup (stepsToTreatment C op) : ℕ) : ℝ) ≤ cN * (3 + Real.log (ℓ j)) := (Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))
  unfold maxClock
  push_cast
  linarith only [h2]

/-- **The credit condition** (Core, `eq:credit-condition`) at every order: `c_j ≥ 8 (49 (C_𝖥 + 272) κ_j + ω_j (N*_j + 1))`. -/
def HasCreditCondition (𝔠 : CreditData) (C : CubeSystem) (s : StepNumbers) (op : ℕ → ROperationParams) : Prop :=
  ∀ j ≤ C.k, 8 * (49 * (13889 + 272) * 𝔠.cubeCost s j + 𝔠.stepCredit s j * (maxClock C op j + 1)) ≤ 𝔠.gain s j

/-- The power `ℓ^{p_⋆}` beats `ℓ^𝖾 log ℓ`. -/
theorem eventually_credit {cstar pstar CS e : ℝ} (hc : 0 < cstar) (hCS : 0 ≤ CS) (hpe : e < pstar) (cN : ℝ) :
    ∀ᶠ x in atTop, 8 * (49 * (13889 + 272) * (52 ^ 4 * CS * x ^ e) + 100 ^ 4 * CS * x ^ e * (3 + cN * (3 + Real.log x) + 1)) ≤ cstar * x ^ pstar := by
  have hd : 0 < pstar - e := sub_pos.2 hpe
  have h1 : (fun x : ℝ ↦ 8 * (49 * (13889 + 272) * (52 ^ 4 * CS) + 100 ^ 4 * CS * (4 + 3 * cN)) + 8 * (100 ^ 4 * CS) * cN * Real.log x) =o[atTop] fun x ↦ x ^ (pstar - e) :=
    (Asymptotics.isLittleO_const_left.2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop hd)))).add ((isLittleO_log_rpow_atTop hd).const_mul_left _)
  filter_upwards [h1.bound hc, eventually_gt_atTop 0] with x hx hx0
  have hp : 0 < x ^ (pstar - e) := Real.rpow_pos_of_pos hx0 _
  rw [Real.norm_of_nonneg hp.le] at hx
  have h2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hx) (Real.rpow_nonneg hx0.le e)
  have h3 : x ^ (pstar - e) * x ^ e = x ^ pstar := by rw [← Real.rpow_add hx0, sub_add_cancel]
  rw [mul_assoc cstar, h3] at h2
  linarith only [h2]

end CreditData

/-- **The numbers of the credits for small couplings** (Core, the proof of `prop:large-field-factors`, step (1)). -/
theorem forSmall_creditNumbers (D : ThresholdData) {L : ℕ} (hL : 1 < L) (𝔠 : CreditData) (hc : 0 < 𝔠.cstar) (hCS : 0 ≤ 𝔠.CS) (he : 0 ≤ 𝔠.e) (hpe : 𝔠.e < 𝔠.pstar) : ForSmall D fun s C => C.L = L →
    ∀ op : ℕ → ROperationParams, (∀ j ≤ C.k, ∀ N₀ N, s.IsDepth D C j N₀ N → (op j).depth = N) → 𝔠.HasCreditCondition C s op ∧ (∀ n < C.k, 𝔠.IsStepBounded C s op n) ∧ (∀ i j, i ≤ j → j ≤ C.k → 𝔠.reserve s j ≤ 𝔠.reserve s i) ∧
      C.NoConsecutiveRareFrom 0 C.k ∧ (∀ j ≤ C.k, (∃ N₀, C.IsDepthStart j N₀) → C.depthStart j < (op j).depth) ∧ ∀ j ≤ C.k, Nat.log C.L (C.R (j - 1)) + 1 ≤ j → ∃ N₀, C.IsDepthStart j N₀ := by
  obtain ⟨a, ha⟩ : ∃ a, a = { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants := ⟨_, rfl⟩
  refine forSmall_of_eventually D ?_
  rw [← ha]
  filter_upwards [a.eventually_ten_le_sub_of_rare hL, a.eventually_noConsecutiveRareFrom hL, a.eventually_depth_le_log hL, a.eventually_exists_isDepthStart_le hL,
    a.eventually_forall_log_ref (eventually_ge_atTop 1), a.eventually_forall_log_ref (CreditData.eventually_credit hc hCS hpe (a.depthLogCoeff L))] with γ hten hrare hdepth hstart hone hcredit S ĝ h hg hSL op hop
  have hℓ1 : ∀ j ≤ S.k, 1 ≤ logInv (ĝ j) := fun j hj ↦ logInv_eq_log_zpow (ĝ j) ▸ hone h hg j hj
  have hanti : ∀ i j, i ≤ j → j ≤ S.k → logInv (ĝ j) ≤ logInv (ĝ i) := fun i j hij hj ↦ logInv_anti (h.ref_pos (hij.trans hj)) (h.ref_mono hij hj)
  have heR : ∀ j, Nat.log S.L (S.R j) = S.eR j := fun j ↦ Nat.log_pow S.one_lt_L _
  have hiso : ∀ {j N₀ N}, (S.stepNumbers ĝ).IsDepth a.thresholdData S.toCubeSystem j N₀ N → (S.stepNumbers ĝ).IsDepth D S.toCubeSystem j N₀ N := fun {j N₀ N} h1 ↦ by
    rw [ha] at h1
    exact h1
  have hdep : ∀ j ≤ S.k, (∃ N₀, S.IsDepthStart j N₀) → (op j).depth = S.depth a ĝ j := fun j hj ⟨N₀, hN₀⟩ ↦
    hop j hj _ _ (hiso (ParameterSystem.isDepth_stepNumbers (a := a) hN₀ (one_pos.trans_le (hone h hg j hj))))
  have hν : ∀ i ≤ S.k, (CreditData.stepsToTreatment S.toCubeSystem op i : ℝ) ≤ a.depthLogCoeff L * (1 + Real.log (logInv (ĝ i))) := fun i hi ↦ by
    rw [logInv_eq_log_zpow]
    refine (Nat.cast_le.2 ?_).trans (hdepth h hg hSL i hi)
    unfold CreditData.stepsToTreatment
    split_ifs with hs
    · rw [hdep i hi hs]
      exact le_max_left _ _
    · rw [heR]
      exact (Nat.le_succ _).trans (le_max_right _ _)
  have hℓ3 : ∀ j ≤ S.k, ∀ i ≤ S.k, j ≤ i + 2 → logInv (ĝ i) ≤ 3 * logInv (ĝ j) := fun j hj i hi hij ↦ by
    have h1 := hℓ1 j hj
    rcases le_or_gt j i with hji | hji
    · linarith only [hanti j i hji hi, h1]
    · have h2 := h.isCouplingSequence_ref.le_mul_sqrt_mul i j hji hj
      have hpos := h.ref_pos hi
      have h3 : √((j : ℝ) - i) ≤ √2 := Real.sqrt_le_sqrt (by
        have h4 : (j : ℝ) ≤ i + 2 := by exact_mod_cast hij
        linarith only [h4])
      have h5 : 1 + a.β₀ ≤ √2 := by linarith only [a.β₀_le]
      have h6 : (1 + a.β₀) * √((j : ℝ) - i) ≤ 2 := (mul_le_mul h5 h3 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (Real.mul_self_sqrt (by norm_num))
      have h7 := Real.log_le_log (h.ref_pos hj) (h2.trans (mul_le_mul_of_nonneg_right h6 hpos.le))
      rw [Real.log_mul (by norm_num) hpos.ne'] at h7
      have h8 : Real.log 2 ≤ 1 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
      rw [logInv_eq, logInv_eq] at *
      linarith only [h1, h7, h8]
  have hgain : ∀ i j, i ≤ j → j ≤ S.k → 𝔠.reserve (S.stepNumbers ĝ) j ≤ 𝔠.reserve (S.stepNumbers ĝ) i := fun i j hij hj ↦
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans (hℓ1 j hj)) (hanti i j hij hj) (he.trans hpe.le)) hc.le) (by norm_num)
  have hcond : 𝔠.HasCreditCondition S.toCubeSystem (S.stepNumbers ĝ) op := fun j hj ↦ by
    have h1 := CreditData.maxClock_le (ℓ := fun i ↦ logInv (ĝ i)) (a.depthLogCoeff_pos hL).le (hℓ1 j hj) hν hℓ1 (hℓ3 j hj)
    have h2 := hcredit h hg j hj
    rw [← logInv_eq_log_zpow] at h2
    refine le_trans ?_ h2
    have h3 : 0 ≤ 100 ^ 4 * 𝔠.CS * logInv (ĝ j) ^ 𝔠.e := mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans (hℓ1 j hj)) _)
    have h4 := mul_le_mul_of_nonneg_left h1 h3
    unfold CreditData.cubeCost CreditData.stepCredit
    rw [ParameterSystem.stepNumbers_ĝ]
    linarith only [h4]
  refine ⟨hcond, fun n hn ↦ ⟨?_, ?_, hgain n (n + 1) (Nat.le_succ n) hn, hcond n hn.le, fun hr i hni hi hri ↦ ?_⟩, hgain, hrare h hg hSL 0 S.k le_rfl, fun j hj hs ↦ ?_, fun j hj hle ↦ ?_⟩
  · exact mul_nonneg (by positivity) (Real.rpow_nonneg (zero_le_one.trans (hℓ1 (n + 1) hn)) _)
  · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (zero_le_one.trans (hℓ1 (n + 1) hn)) (hanti n (n + 1) (Nat.le_succ n) hn) he) (by positivity)
  · exact hten h hg hSL hni hi ((S.toCubeSystem.isRareStep_iff (j := n) (by omega)).1 hr) ((S.toCubeSystem.isRareStep_iff (j := i) (by omega)).1 hri)
  · rw [hdep j hj hs]
    exact Nat.lt_of_succ_le CubeSystem.depthStart_succ_le_depth
  · rw [heR] at hle
    obtain ⟨m, -, hm⟩ := hstart h hg hSL j hj hle
    exact ⟨m, hm⟩

namespace StepFrame

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {C : CubeSystem} {Φ : StepFrame C G}

/-- **The widths of the operations are at most `103`** (Core, the remark after `lem:local-density-seeds`). -/
theorem IsOperationNumbers.width_le {op : ℕ → ROperationParams} {D : ThresholdData} {β M₀ aStar : ℝ} (h : Φ.IsOperationNumbers op D β M₀ aStar) (hL : 11 ≤ C.L) (hrare : C.NoConsecutiveRareFrom 0 C.k) {j : ℕ} (hj1 : 1 ≤ j) (hj : j ≤ C.k) :
    (op j).width ≤ 103 := by
  have hceil : ∀ q : ℚ, ⌈(q : ℝ)⌉₊ = ⌈q⌉₊ := fun q ↦ eq_of_forall_ge_iff fun m ↦ by
    rw [Nat.ceil_le, Nat.ceil_le]
    exact_mod_cast Iff.rfl
  have hw : ∀ n < C.k, (op (n + 1)).width = C.stepWidth n (StepFrame.operationWidth op n) := fun n hn ↦ by
    rw [h.width_eq n hn, CubeSystem.stepWidth, CubeSystem.sideRatio, ← hceil]
    push_cast
    rw [mul_div_assoc]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hj1
  rw [hw n hj]
  exact (C.width_le (w := StepFrame.operationWidth op) hL rfl (fun n hn ↦ by rw [← hw n hn]; rfl) hrare).2.1 n hj

/-- **The conditions in the bound of the clocks** (Core, the proof of `prop:large-field-factors`, step (2)), from the numbers of the system. -/
theorem IsFor.isClockSystem {s : StepNumbers} {κ κ₀ E₀c cθ ch : ℝ} (hΦ : Φ.IsFor s κ κ₀ E₀c cθ ch) {D : ThresholdData} (hs : s.IsAdmissible D C) (hγ : D.γ < 1) (hK : 0 < Φ.K₁) (hK1 : Φ.K₁ ≤ 1) {op : ℕ → ROperationParams} {β M₀ aStar : ℝ}
    (hop : Φ.IsOperationNumbers op D β M₀ aStar) (hL : 11 ≤ C.L) (hsize : ∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) (hrare : C.NoConsecutiveRareFrom 0 C.k) (hdepth : ∀ j ≤ C.k, (∃ N₀, C.IsDepthStart j N₀) → C.depthStart j < (op j).depth)
    (hstart : ∀ j ≤ C.k, Nat.log C.L (C.R (j - 1)) + 1 ≤ j → ∃ N₀, C.IsDepthStart j N₀) {n : ℕ} (hn : n ≤ C.k) : Φ.IsClockSystem op n where
  K₁_pos := hK
  K₁_le := hK1
  ϑ_pos j hj := hΦ.s_eq ▸ (hs.parameterSystem hγ).ϑ_pos j (hj.le.trans hn)
  toReal_ϑ j hj := by
    rw [hΦ.ϑ_eq j (hj.le.trans hn), ENNReal.toReal_ofReal (show 0 ≤ s.ϑ j from ((hs.parameterSystem hγ).ϑ_pos j (hj.le.trans hn)).le), hΦ.s_eq]
  lt_size j hj := by
    have h1 := hsize j (hj.trans hn)
    have h2 : 0 < C.M * C.R j * C.L ^ j := by
      rw [← CubeSystem.r_side (hj.trans hn)]
      exact (C.r j (hj.trans hn)).side_pos
    calc 100 * (C.M * C.R j * C.L ^ j) < 516 * (C.M * C.R j * C.L ^ j) := by omega
      _ = 516 * C.M * C.R j * C.L ^ j := by ring
      _ ≤ C.size := h1
  noConsecutive := hrare
  width_le _ hj1 hj := hop.width_le hL hrare hj1 hj
  depth := hdepth
  exists_start := hstart

end StepFrame

end CoreLean.WilsonLoop

end
