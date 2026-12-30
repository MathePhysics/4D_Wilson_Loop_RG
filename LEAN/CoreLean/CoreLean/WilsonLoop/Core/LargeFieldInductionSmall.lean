module

public import CoreLean.WilsonLoop.Core.LargeFieldInduction
public import CoreLean.WilsonLoop.Core.StepFactorBoundSmall

/-!
# The factors of the regions of large fields for small couplings

Core (`BALABAN_CORE.tex`), `prop:large-field-factors`: the conditions `StepFrame.IsCreditSystem`, from which the bounds of the factors follow (`StepFrame.Run.factorBounds`), hold for small couplings.

* `StepFrame.Run.HasUntreatedFactors.mono`: the bound of the untreated factors for a smaller number `c_⋆`.
* `HasSupportMovedMinimiser.exists_forSmall_isCreditSystem`: the conditions, with the factors of the components of the second class (`lem:second-class-factor`) as the only input on the densities.
-/

@[expose] public section

open Filter Topology Finset

open scoped ENNReal

noncomputable section

namespace CoreLean.WilsonLoop

open CoreTerm

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier]

/-- A smaller number `c_⋆` gives a weaker bound of the untreated factors. -/
theorem StepFrame.Run.HasUntreatedFactors.mono {C : CubeSystem} {Φ : StepFrame C G} {op : ℕ → ROperationParams} {hL : 28 ≤ C.L} {s₀ : LumpedNumbers} {K : StepConsts G} {n : ℕ} {hk : n < C.k} {𝓡 : Φ.Run op hL s₀ K n hk.le}
    {heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k} {E₁ β' c c' p : ℝ} {ϱ : IndexedDensity C G (n + 1) hk} (h : 𝓡.HasUntreatedFactors heM₁ E₁ β' c' p ϱ) (hc : c ≤ c') (hℓ : 0 ≤ logInv (Φ.s.ĝ (n + 1))) :
    𝓡.HasUntreatedFactors heM₁ E₁ β' c p ϱ := by
  intro i i' hi hi' X hX R
  obtain ⟨hh, Y, h1, h2⟩ := h i i' hi hi' X hX R
  refine ⟨hh, Y, h1, h2.trans (mul_le_mul_right (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)) _)⟩
  have h3 := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hℓ p)
  linarith only [h3]

/-- **The conditions of `prop:large-field-factors` for small couplings** (Core). The constants of `thm:minimiser` and of the comparison of minimal configurations are given; the numbers `c_⋆` and `C_𝖲` do not depend on `γ`. The conclusion of
`lem:second-class-factor` is the hypothesis on the components of the second class. -/
theorem HasSupportMovedMinimiser.exists_forSmall_isCreditSystem {r : ℝ} {L : ℕ} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r} {hG : G.LieInput} {Kd : BackgroundFieldNumbers} {eMc : ℕ} {c₉ B₈ c₁₀ C₁₄ : ℝ} (hL28 : 28 ≤ L)
    (hK : K.IsMinimalOrbit hr hG) (hS : HasSupportMovedMinimiser K hr hG Kd)
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) (hc : K.IsFreeDataConstants hr hG eMc c₉ B₈) (hcl : K.IsCriticalClosedConstants hr hG eMc c₉) (hb : K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄) {Q : LocalisedBackgroundConstants}
    (hQ : K.TwoMinimisersComparison hr hG eMc Kd Q) (hsum : summationR1 L (1 / 2) (Q.δ₂ / 2) ≤ 27 * (L : ℝ) ^ eMc) {cb δb Cb : ℝ} (hcb : 0 < cb) (hδb : 0 < δb) (hCb : 0 ≤ Cb)
    (hbond : K.BondComparison hr hG eMc cb δb Cb) {cs cc ϱ : ℝ} (hcs : 0 < cs) (hcc : 0 < cc) (hcoer : K.IsStageCoerciveConstant hr hG cs cc ϱ) (hϱ : ϱ ≤ ((27 * L ^ eMc : ℕ) : ℝ))
    {s' : ℕ} {cB B : ℝ} (hB : IsPlaquetteBallConstants hG L s' cB B) (hsM : s' * L ≤ 27 * L ^ eMc)
    {cl Cα δl : ℝ} (hlp : K.IsLargePlaqDataConstants hr hG eMc cl Cα δl) {Q' : LocalisedBackgroundConstants} {c₀ Cα' δ' : ℝ} (hcomp : K.IsLayerComparisonConstants hr hG eMc c₀ Cα' δ')
    (hQ' : K.IsLocalisedBackgroundConstants hr hG eMc Q') (hCα' : 0 ≤ Cα') (hδ' : 0 < δ') (ha₁ : 0 < K.a₁v) (Kc : StepConsts G) :
    ∃ a₀ : ℝ, 0 < a₀ ∧ ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → 2 * aStar ≤ c₀ → ∀ (eM : ℕ) (γ₀ C₄ : ℝ), 0 < γ₀ → 0 ≤ C₄ → K.IsDeviationActionBound hr hG Q' γ₀ C₄ aStar eM →
    ∀ (D : ThresholdData) (M : ℕ), 1 ≤ M → summationR1 L (1 / 2) Q'.δ₂ ≤ 27 * (M : ℝ) → 0 ≤ D.q₀ → D.q₁ = D.q₀ → 18 * D.r + 1 < 2 * D.p₁ →
    ∀ E₁ β' B₀ κ κ₀ E₀c cθ ch K₁ : ℝ, 0 ≤ E₁ → 0 ≤ B₀ → 0 < β' → 8 < κ₀ → 0 ≤ E₀c → 0 < K₁ → K₁ ≤ 1 →
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ CS₀ : ℝ, 0 ≤ CS₀ ∧ ∀ cstar CS : ℝ, 0 < cstar → cstar ≤ c₁ → CS₀ ≤ CS → ForSmall D fun s C => ∀ (hL : 28 ≤ C.L) (hCL : C.L = L), C.M = M → C.eM = eM → s.κs ≤ 1 / 4 → (∀ i ≤ C.k, 516 * C.M * C.R i * C.L ^ i ≤ C.size) →
      ∀ Φ : StepFrame C G, (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨r, hCL ▸ K⟩ → Φ.c.eMc = eMc → Φ.c.eMc ≤ C.eM₂ → Φ.c.historyTests.UsesMeanTransports → Φ.IsFor s κ κ₀ E₀c cθ ch → Φ.c.B₀ = B₀ → Φ.K₁ = K₁ →
        (∀ j ≤ C.k, Φ.δd j ≤ Φ.c.historyTests.newDataConstant (max (s.ε j) (D.admissibleConstants.cascadeThreshold C.L s.ĝ j))) →
        ∀ (op : ℕ → ROperationParams) (β M₀ : ℝ), s.κs ≤ β / 4 → Φ.IsOperationNumbers op D β M₀ aStar → ∀ (s₀ : LumpedNumbers), s₀.smallness = c₉ * (C.M : ℝ)⁻¹ ^ 10 → ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k),
        (∀ (n : ℕ) (hk : n < C.k) (𝓡 : Φ.Run op hL s₀ Kc n hk.le) (ϱ ϱ' : IndexedDensity C G (n + 1) hk) (w : ℕ), 𝓡.IsNext hk ϱ → Φ.IsOperationOf hL Kc op s₀ ϱ ϱ' → Φ.IsConstructed w ϱ' →
          (∀ j (hj : j ≤ n), Φ.HasFactorBounds op Kc heM₁ E₁ β' ⟨cstar, 2 * D.p₁ - 14 * D.r, CS, 4 * D.r + 1⟩ (𝓡.after j hj) (𝓡.clocks j hj)) → 𝓡.HasSecondClassFactors heM₁ E₁ β' cstar (2 * D.p₁ - 14 * D.r) ϱ ϱ') →
        Φ.IsCreditSystem op hL s₀ Kc heM₁ E₁ β' ⟨cstar, 2 * D.p₁ - 14 * D.r, CS, 4 * D.r + 1⟩ := by
  obtain ⟨a₀, ha₀, H⟩ := hS.exists_untreatedFactor_le hL28 hK hMc hc hcl hb hQ hsum hcb hδb hCb hbond hcs hcc hcoer hϱ hB hsM hlp Kc
  refine ⟨a₀, ha₀, fun aStar haS haa hac eM γ₀ C₄ hγ₀ hC₄ hdev D M hM hsum' hq₀ hq₁ hp E₁ β' B₀ κ κ₀ E₀c cθ ch K₁ hE₁ hB₀ hβ' hκ₀ hE₀c hK₁ hK₁1 ↦ ?_⟩
  have hr2 := D.two_le_r
  have hp₁ := D.p₁_lt
  obtain ⟨a, ha⟩ : ∃ a, a = { D with γ := 1 / 2, γ_pos := by norm_num : ThresholdData }.admissibleConstants := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂, g₀, hg₀, G₁⟩ := H aStar haS haa a M (by rw [ha]; show 1 / 2 < D.p₀; linarith only [hr2, hp₁, hp]) (by rw [ha]; exact hq₀.trans_eq hq₁.symm) (by rw [ha]; exact hp) E₁ β' B₀ κ κ₀ E₀c cθ ch hE₁ hB₀ hβ' hκ₀ hE₀c
  obtain ⟨c₁, hc₁, CS₀, hCS₀, G₂⟩ := forSmall_hasStepFactorBound hL28 hK hM hcomp hdev hQ' hCα' hδ' hγ₀ hC₄ haS hac ha₁ hsum' D (by linarith only [hr2, hp₁, hp]) hq₀ hq₁ Kc hE₁ hβ' hB₀ hκ₀ hE₀c hK₁ κ cθ ch
  refine ⟨min c₂ c₁, lt_min hc₂ hc₁, CS₀, hCS₀, fun cstar CS hcs0 hcs1 hCS ↦ ?_⟩
  have G₃ := forSmall_creditNumbers D (show 1 < L by omega) ⟨cstar, 2 * D.p₁ - 14 * D.r, CS, 4 * D.r + 1⟩ hcs0 (hCS₀.trans hCS) (show 0 ≤ 4 * D.r + 1 by linarith only [hr2]) (show 4 * D.r + 1 < 2 * D.p₁ - 14 * D.r by linarith only [hp])
  have G₂ := G₂ ⟨cstar, 2 * D.p₁ - 14 * D.r, CS, 4 * D.r + 1⟩ hcs0.le (hcs1.trans (min_le_right _ _)) (show 2 * D.p₁ - 14 * D.r ≤ 2 * D.p₀ by linarith only [hr2, hp₁]) hCS rfl
  -- the untreated factors
  have G₁ : ForSmall D fun s C => ∀ (hL : 28 ≤ C.L) (hCL : C.L = L), C.M = M → s.κs ≤ 1 / 4 → ∀ Φ : StepFrame C G, (⟨Φ.c.r, Φ.c.minimiser⟩ : Σ r, MinimiserConstants G r C.L) = ⟨r, hCL ▸ K⟩ → Φ.c.eMc = eMc → Φ.c.eMc ≤ C.eM₂ →
      Φ.c.historyTests.UsesMeanTransports → Φ.IsFor s κ κ₀ E₀c cθ ch → Φ.c.B₀ = B₀ → (∀ j ≤ C.k, Φ.δd j ≤ Φ.c.historyTests.newDataConstant (max (s.ε j) (D.admissibleConstants.cascadeThreshold C.L s.ĝ j))) →
      ∀ (op : ℕ → ROperationParams) (β M₀ : ℝ), s.κs ≤ β / 4 → Φ.IsOperationNumbers op D β M₀ aStar → ∀ (heM₁ : Φ.c.minimiser.eM₁ ≤ C.mT + C.k) (n : ℕ) (hk : n < C.k) (s₀ : LumpedNumbers) (_ : s₀.smallness = c₉ * (C.M : ℝ)⁻¹ ^ 10) (𝓡 : Φ.Run op hL s₀ Kc n hk.le) (ϱ : IndexedDensity C G (n + 1) hk),
        𝓡.IsNext hk ϱ → 𝓡.HasUntreatedFactors heM₁ E₁ β' c₂ (2 * D.p₁ - 14 * D.r) ϱ := by
    refine forSmall_of_eventually D ?_
    rw [← ha]
    filter_upwards [Ioc_mem_nhdsGT hg₀] with γ hγ S ĝ hadm hγk hL hCL hCM hκs Φ hΦK heMc hM₂ h𝔱 hΦ hΦB hδd op β M₀ hκβ hop heM₁ n hk s₀ hs₀ 𝓡 ϱ hϱ
    have h1 := G₁ S ĝ hadm hCM (hγk.trans hγ.2) hL hCL Φ hΦK heMc hM₂ h𝔱 hκs hΦ hΦB op β M₀ hκβ (by rw [ha]; exact ⟨hop.depth, hop.δ'_eq, hop.β_eq, hop.M₀_eq, hop.aStar_eq, hop.width_eq⟩) (by rw [ha]; exact hδd) heM₁ n hk s₀ hs₀ 𝓡 ϱ hϱ
    rw [ha] at h1
    exact h1
  obtain ⟨γ₅, h0, h1, H⟩ := G₁.and (G₂.and (G₃.and (forSmall_coupling_le D (by linarith only [hr2, hp₁, hp]))))
  refine ⟨γ₅, h0, h1, fun γ hγ h5 s C hs hL hCL hCM hCeM hκs hsize Φ hΦK heMc hM₂ h𝔱 hΦ hΦB hΦK₁ hδd op β M₀ hκβ hop s₀ hs₀ heM₁ hsec ↦ ?_⟩
  obtain ⟨F₁, F₂, F₃, F₄⟩ := H γ hγ h5 hs
  obtain ⟨E₁', E₂, E₃, E₄, E₅, E₆⟩ := F₃ hCL op fun j hj N₀ N' h ↦ hop.depth j hj N₀ N' (by rw [hΦ.s_eq]; exact h)
  have hℓ : ∀ j ≤ C.k, 0 ≤ logInv (Φ.s.ĝ j) := fun j hj ↦ by
    rw [hΦ.s_eq]
    exact zero_le_one.trans (F₄ j hj).2
  exact {
    clock n hn := hΦ.isClockSystem hs (h5.trans_lt h1) (hΦK₁.symm ▸ hK₁) (hΦK₁.symm ▸ hK₁1) ⟨hop.depth, hop.δ'_eq, hop.β_eq, hop.M₀_eq, hop.aStar_eq, hop.width_eq⟩ (by omega) hsize E₄ E₅ E₆ hn
    CS_nonneg := hCS₀.trans hCS
    cstar_nonneg := hcs0.le
    logInv_nonneg := hℓ
    credit := by rw [hΦ.s_eq]; exact E₁'
    step := by rw [hΦ.s_eq]; exact E₂
    reserve_anti := by rw [hΦ.s_eq]; exact E₃
    width_ge j hj hjk := by
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
      rw [hop.width_eq m hjk]
      have := le_max_right ⌈(StepFrame.operationWidth op m * C.R m : ℚ) / (C.L * C.R (m + 1))⌉₊ 10
      omega
    stepFactor n hk := F₂ hCL hCM hCeM Φ hΦK heMc hM₂ h𝔱 hΦ hΦB hΦK₁ hδd op hop.aStar_eq heM₁ n hk
    untreated n hk 𝓡 ϱ hϱ := (F₁ hL hCL hCM hκs Φ hΦK heMc hM₂ h𝔱 hΦ hΦB hδd op β M₀ hκβ hop heM₁ n hk s₀ hs₀ 𝓡 ϱ hϱ).mono (hcs1.trans (min_le_left _ _)) (hℓ _ hk)
    secondClass := hsec }

end CoreLean.WilsonLoop

end
