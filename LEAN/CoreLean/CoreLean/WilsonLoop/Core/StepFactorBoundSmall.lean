module

public import CoreLean.WilsonLoop.Core.AdmissibleSystemOfNumbers
public import CoreLean.WilsonLoop.Core.ComponentFactorStages
public import CoreLean.WilsonLoop.Core.CreditRunStep
public import CoreLean.WilsonLoop.Core.StepFailedNumbers
public import CoreLean.WilsonLoop.Core.StepRelativeRate

/-!
# The relative factor after a step for small couplings

Core (`BALABAN_CORE.tex`), `lem:step-relative-factor` with the first inequality of `eq:credit-condition`: for a small `γ` a failure gains at least `c_n = c_⋆ ℓ_n^{p_⋆}`, and a cube of the component costs at most `C_𝖲 ℓ_n^𝖾`.

* `forSmall_coupling_le`: `g_j ≤ ε_j`.
* `forSmall_hasStepFactorBound`: the bound `StepFrame.HasStepFactorBound` of the steps of the construction.
-/

@[expose] public section

open Filter Topology Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open CoreTerm

/-- The couplings are below the thresholds `ε_j`, and `ℓ_j ≥ 1`, for small couplings. -/
theorem forSmall_coupling_le (D : ThresholdData) (hp₀ : 0 < D.p₀) : ForSmall D fun s C => ∀ j ≤ C.k, s.g j ≤ s.ε j ∧ 1 ≤ logInv (s.ĝ j) := by
  obtain ⟨γ₅, hγ₅, hγ1, H⟩ := exists_gamma_of_eventually (((tendsto_rpow_atTop hp₀).eventually_ge_atTop (2 / D.A₀)).and (eventually_ge_atTop (1 : ℝ)))
  refine ⟨γ₅, hγ₅, hγ1, fun γ hγ hγ5 {s C} hs j hj ↦ ?_⟩
  have hĝ := hs.ĝ_pos j hj
  obtain ⟨h1, h2⟩ := H _ hĝ ((hs.ĝ_le j hj).trans hγ5)
  refine ⟨?_, h2⟩
  have h3 : Real.sqrt (3 / 2) ≤ 2 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have h4 : 2 ≤ D.A₀ * logInv (s.ĝ j) ^ D.p₀ := (div_le_iff₀' D.A₀_pos).1 h1
  calc s.g j ≤ Real.sqrt (3 / 2) * s.ĝ j := hs.g_le_ĝ j hj
    _ ≤ D.A₀ * logInv (s.ĝ j) ^ D.p₀ * s.ĝ j := mul_le_mul_of_nonneg_right (h3.trans h4) hĝ.le
    _ = D.A₀ * s.ĝ j * logInv (s.ĝ j) ^ D.p₀ := by ring
    _ = s.ε j := (hs.ε_eq j hj).symm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- **The bound of the relative factor after a step for small couplings** (Core, `lem:step-relative-factor`, `eq:credit-condition`), for the frames with the numbers `K` of `thm:minimiser` whose bounds `δ_n` of the data are at most those of the data
with a history (`prop:history-regular`). The numbers `c_⋆` and `C_𝖲` do not depend on `γ`. -/
theorem forSmall_hasStepFactorBound {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} (hL : 28 ≤ L) (hK : K.IsMinimalOrbit hr hG) {eMc eM M : ℕ} (hM : 1 ≤ M) {Q : LocalisedBackgroundConstants} {c₀ Cα δ γ₀ C₄ aStar : ℝ} (hcomp : K.IsLayerComparisonConstants hr hG eMc c₀ Cα δ)
    (hdev : K.IsDeviationActionBound hr hG Q γ₀ C₄ aStar eM) (hQ : K.IsLocalisedBackgroundConstants hr hG eMc Q) (hCα : 0 ≤ Cα) (hδ : 0 < δ) (hγ₀ : 0 < γ₀) (hC₄ : 0 ≤ C₄) (ha : 0 < aStar) (hac : 2 * aStar ≤ c₀) (ha₁ : 0 < K.a₁v)
    (hsum : summationR1 L (1 / 2) Q.δ₂ ≤ 27 * (M : ℝ)) (D : ThresholdData) (hp₀ : 2 * D.r < D.p₀) (hq₀ : 0 ≤ D.q₀) (hq₁ : D.q₁ = D.q₀) (Kc : StepConsts G) {E₁ β' B₀ κ₀ E₀c K₁ : ℝ} (hE₁ : 0 ≤ E₁) (hβ' : 0 < β') (hB₀ : 0 ≤ B₀)
    (hκ₀ : 8 < κ₀) (hE₀c : 0 ≤ E₀c) (hK₁ : 0 < K₁) (κ cθ ch : ℝ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ CS₀ : ℝ, 0 ≤ CS₀ ∧ ∀ 𝔠 : CreditData, 0 ≤ 𝔠.cstar → 𝔠.cstar ≤ c₁ → 𝔠.pstar ≤ 2 * D.p₀ → CS₀ ≤ 𝔠.CS → 𝔠.e = 4 * D.r + 1 → ForSmall D fun s C => ∀ hCL : C.L = L, C.M = M → C.eM = eM →
      ∀ Φ : StepFrame C G, (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨r, hCL ▸ K⟩ → Φ.c.eMc = eMc → Φ.c.eMc ≤ C.eM₂ → Φ.c.historyTests.UsesMeanTransports → Φ.IsFor s κ κ₀ E₀c cθ ch → Φ.c.B₀ = B₀ → Φ.K₁ = K₁ →
        (∀ j ≤ C.k, Φ.δd j ≤ Φ.c.historyTests.newDataConstant (max (s.ε j) (D.admissibleConstants.cascadeThreshold C.L s.ĝ j))) →
        ∀ op : ℕ → ROperationParams, (∀ j, (op j).aStar = aStar) → ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (n : ℕ) (hk : n < C.k), Φ.HasStepFactorBound op Kc heM₁ E₁ β' 𝔠 hk := by
  have hr2 := D.two_le_r
  have hp₀' : 0 < D.p₀ := by linarith only [hr2, hp₀]
  have hL1 : 1 ≤ L := by omega
  have hB₃ := K.B₃_pos
  have hgap := WalkFamilies.gammaGap_pos Kc.hG Kc.R₀ Kc.𝔫.rM
  have hN : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have hA₀ := D.A₀_pos
  have hA₁ := D.A₁_pos
  obtain ⟨rσ, hrσ⟩ := exists_isHaarDensityRadius hG
  obtain ⟨Cε, hCε, Hε⟩ := StepFrame.StepTermData.exists_abs_stepNumber_sub_le hr hG hrσ L Kc.𝔫.F.γr
  obtain ⟨cf, hcf⟩ : ∃ x, x = stepFactorConst N D.A₀ D.A₁ K.B₃ γ₀ (WalkFamilies.gammaGap Kc.hG Kc.R₀ Kc.𝔫.rM) K₁ := ⟨_, rfl⟩
  have hcf0 : 0 < cf := by
    rw [hcf]
    unfold stepFactorConst
    positivity
  obtain ⟨CR, hCR⟩ : ∃ x, x = stepRateConst L M Cε B₀ E₁ (cellConst L β' D.cg E₀c κ₀) (WalkFamilies.gammaGap Kc.hG Kc.R₀ Kc.𝔫.rM) (Module.finrank ℝ (GaugeGroup.LieSpace hG)) := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ : ∃ x, x = D.admissibleConstants.cascadeCoeff L := ⟨_, rfl⟩
  have hF1 : 1 ≤ F := hF ▸ D.admissibleConstants.one_le_cascadeCoeff hL1
  have hν := D.admissibleConstants.cascadeExponent_nonneg L
  have hcη : 0 < (4 * (L : ℝ) ^ 2 + 1 / K.B₃) * F := mul_pos (add_pos_of_nonneg_of_pos (by positivity) (one_div_pos.2 hB₃)) (one_pos.trans_le hF1)
  refine ⟨1 / 3 * cf * D.A₁ ^ 2, by positivity, max 0 CR, le_max_left _ _, fun 𝔠 hc0 hc1 hp hCS he ↦ ?_⟩
  obtain ⟨γ₁, h0, h1, H⟩ := ((forSmall_failedTestNumbers G D hp₀' hq₀ hq₁ hL1 hM Q hr.pos hB₃ ha₁ hCα hδ hγ₀ hC₄ ha hcη hν).and ((forSmall_gain hG D (by linarith only [hp₀]) hL1 hM hcf0).and
    ((forSmall_coupling_le D hp₀').and (forSmall_basic D hp₀' hq₀ hq₁ (lt_min hr.pos (div_pos (mul_pos two_pos hrσ.pos) Real.pi_pos)) 1))))
  refine ⟨min γ₁ (Real.exp (-(1 / 2))), lt_min h0 (Real.exp_pos _), (min_le_left _ _).trans_lt h1, ?_⟩
  intro γ hγ h5 s C hs hCL hCM hCeM Φ hΦK heMc hM₂ h𝔱 hΦ hΦB hΦK₁ hδd op hop heM₁ n hk
  obtain ⟨G₁, G₂, G₃, G₄, G₅, G₆, -⟩ := H γ hγ (h5.trans (min_le_left _ _)) hs
  subst hCL hCM hCeM heMc
  obtain ⟨hgε, hℓ⟩ := G₃ n hk.le
  have hε0 := (G₄ n hk.le).2.2.1
  have hϑ0 := (G₄ n hk.le).2.2.2.1
  have hsets := (Φ.c.minimiserSetting_of_sigma_eq hK hΦK hM₂ Φ.s.g).1
  have hεr : ∀ j ≤ C.k, (Φ.c.ε j).toReal = s.ε j := fun j hj ↦ by rw [hΦ.ε_eq j hj, ENNReal.toReal_ofReal (G₄ j hj).2.2.1.le]
  have hϑr : (Φ.c.ϑ n).toReal = s.ϑ n := by rw [hΦ.ϑ_eq n hk.le, ENNReal.toReal_ofReal hϑ0.le]
  have hs_eq := hΦ.s_eq
  have hB : Φ.c.minimiser.B₃ = K.B₃ := MinimiserConstants.of_sigma_eq (p := fun _ _ K' ↦ K'.B₃ = K.B₃) hΦK (hr' := hr) rfl Φ.c.hr
  have hrr : Φ.c.r = r := congrArg Sigma.fst hΦK
  intro D' t p d ht b X
  -- the bound of the data
  obtain ⟨ν, hνd⟩ : ∃ x, x = D.admissibleConstants.cascadeExponent C.L := ⟨_, rfl⟩
  rw [← hνd] at G₁
  have hw1 : 1 ≤ logInv (s.ĝ n) ^ ν := Real.one_le_rpow hℓ (hνd ▸ hν)
  obtain ⟨η, hη⟩ : ∃ x, x = (4 * (C.L : ℝ) ^ 2 + 1 / K.B₃) * F * (logInv (s.ĝ n) ^ ν * s.ε n) := ⟨_, rfl⟩
  have hcas : D.admissibleConstants.cascadeThreshold C.L s.ĝ n = F * (logInv (s.ĝ n) ^ ν * s.ε n) := by
    rw [AdmissibleConstants.cascadeThreshold, AdmissibleConstants.cascadeFactor, ← logInv_eq_log_zpow, ← hF, ← hνd, mul_assoc, hs.ε_eq n hk.le, couplingThreshold, ← logInv_eq_log_zpow]
    rfl
  have hεF : s.ε n ≤ F * (logInv (s.ĝ n) ^ ν * s.ε n) := by
    rw [← mul_assoc]
    exact le_mul_of_one_le_left hε0.le (one_le_mul_of_one_le_of_one_le hF1 hw1)
  have hη1 : s.ε n ≤ K.B₃ * η := by
    refine hεF.trans ?_
    calc F * (logInv (s.ĝ n) ^ ν * s.ε n) = K.B₃ * (1 / K.B₃ * F * (logInv (s.ĝ n) ^ ν * s.ε n)) := by field_simp
      _ ≤ K.B₃ * η := by
          rw [hη]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (zero_le_one.trans hF1)) (by positivity)) hB₃.le
  have hηT : Φ.c.historyTests.newDataConstant d.T.ε ≤ η := by
    refine (d.data_le.trans (hδd n hk.le)).trans ?_
    have hκs : Φ.c.historyTests.κs ≤ 1 := hΦ.κs_eq.trans_le hs.κs_le
    have hκs0 : 0 ≤ Φ.c.historyTests.κs := hs.κs_pos.le.trans_eq hΦ.κs_eq.symm
    rw [hcas, max_eq_right hεF, HistoryTests.newDataConstant, hη]
    have h2 : 2 * (C.L : ℝ) ^ 2 * (1 + Φ.c.historyTests.κs) ≤ 4 * (C.L : ℝ) ^ 2 + 1 / K.B₃ := by
      have h3 := mul_le_mul_of_nonneg_left hκs (show 0 ≤ 2 * (C.L : ℝ) ^ 2 by positivity)
      have h4 : 0 < 1 / K.B₃ := one_div_pos.2 hB₃
      linarith only [h3, h4]
    calc _ ≤ (4 * (C.L : ℝ) ^ 2 + 1 / K.B₃) * (F * (logInv (s.ĝ n) ^ ν * s.ε n)) := mul_le_mul_of_nonneg_right h2 (hε0.le.trans hεF)
      _ = _ := (mul_assoc _ _ _).symm
  -- the numbers at the failed tests
  have num : FailedTestNumbers Φ.c Q c₀ Cα δ γ₀ C₄ aStar η n := G₁ rfl rfl Φ.c hrr hB (MinimiserConstants.of_sigma_eq (p := fun _ _ K' ↦ K.a₁v ≤ K'.a₁v) hΦK (hr' := hr) le_rfl Φ.c.hr) hΦ.ε_eq hΦ.ϑ_eq
    (MinimiserConstants.of_sigma_eq (p := fun _ hr' K' ↦ K'.IsLayerComparisonConstants hr' hG Φ.c.eMc c₀ Cα δ) hΦK hcomp Φ.c.hr) (MinimiserConstants.of_sigma_eq (p := fun _ hr' K' ↦ K'.IsDeviationActionBound hr' hG Q γ₀ C₄ aStar C.eM) hΦK hdev Φ.c.hr) hsets
    (MinimiserConstants.of_sigma_eq (p := fun _ hr' K' ↦ K'.IsLocalisedBackgroundConstants hr' hG Φ.c.eMc Q) hΦK hQ Φ.c.hr) h𝔱 (hs.κs_pos.trans_eq hΦ.κs_eq.symm) hsum hac n hk η hη1 hη.le
  have hgapd : WalkFamilies.gammaGap Φ.c.hG d.𝒲.R₀ d.𝒲.𝔫.rM = WalkFamilies.gammaGap Kc.hG Kc.R₀ Kc.𝔫.rM :=
    congrArg (fun K' : StepConsts G ↦ WalkFamilies.gammaGap K'.hG K'.R₀ K'.𝔫.rM) d.consts_eq
  -- the gain
  have hgain := G₂ rfl rfl n hk
  have hℓ0 : 0 < logInv (s.ĝ n) := one_pos.trans_le hℓ
  have hc : 𝔠.gain Φ.s n ≤ stepGain C hG cf (s.g n) (s.ε n) (s.ϑ n) n := by
    rw [CreditData.gain, hs_eq]
    exact (mul_le_mul hc1 (Real.rpow_le_rpow_of_exponent_le hℓ hp) (Real.rpow_nonneg hℓ0.le _) (hc0.trans hc1)).trans hgain
  have hεs : (Φ.c.ε n).toReal ≤ min Φ.c.r (2 * rσ / Real.pi) := by
    rw [hεr n hk.le, hrr]
    exact (G₅ n hk.le).2.1
  have hmain := d.factor_formed_le_rpow (op := op) (E₁ := E₁) (β' := β') (Cε := Cε) (A₀ := D.A₀) (A₁ := D.A₁) (rσ := rσ) (heM₁ := heM₁) hΦ hs (h5.trans (min_le_right _ _)) hκ₀ hE₀c hβ' ((hop n).symm ▸ num) hγ₀.le ((hop _).trans (hop _).symm) hηT hL ht hrσ
    (by rw [hs_eq, hεr n hk.le]; exact hgε) hεs hA₀ hA₁ (hB ▸ hB₃) (hΦK₁ ▸ hK₁.le) (by rw [hs_eq]; exact hϑ0.le) (by rw [hs_eq]; exact hϑr) (by rw [hs_eq, hεr n hk.le]; exact hs.ϑ_eq n hk.le)
    (by
      rw [hεr n hk.le, hεr (n + 1) hk]
      have h2 := G₆ n (n + 1) n.le_succ hk
      linarith only [h2, hε0])
    (by
      rw [hB, hgapd, hΦK₁, ← hcf, hs_eq, hεr n hk.le]
      exact (mul_nonneg (by positivity) (Real.rpow_nonneg hℓ0.le _)).trans hgain)
    (hΦB ▸ hB₀) hE₁ hCε
    (fun q Ω' Λ' ↦ by
      have h2 := Hε C rfl Φ.c Φ.s.g n hk (by rw [hs_eq]; exact (G₄ n hk.le).2.1) (by rw [hs_eq, hεr n hk.le]; exact hgε) (hrr ▸ hεs) q Ω' Λ'
      exact h2) b X
  refine hmain.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)
  rw [hB, hgapd, hΦK₁, ← hcf, hs_eq, hεr n hk.le, hΦB, he]
  have h2 : stepRateConst C.L C.M Cε B₀ E₁ (cellConst C.L β' D.cg E₀c κ₀) (WalkFamilies.gammaGap Kc.hG Kc.R₀ Kc.𝔫.rM) (Module.finrank ℝ (GaugeGroup.LieSpace Φ.c.historyTests.cubeTest.hG)) ≤ 𝔠.CS := (hCR.symm.trans_le (le_max_right _ _)).trans hCS
  have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hℓ0.le (4 * D.r + 1))) (Nat.cast_nonneg (α := ℝ) #(Label.compCubes (.ofCascade p.region p.R p.newΛ) d.T.hLR X.1))
  have h4 := mul_le_mul_of_nonneg_right (hs_eq ▸ hc) (Nat.cast_nonneg (α := ℝ) (d.failures X))
  exact add_le_add (neg_le_neg h4) h3

end CoreLean.WilsonLoop

end
