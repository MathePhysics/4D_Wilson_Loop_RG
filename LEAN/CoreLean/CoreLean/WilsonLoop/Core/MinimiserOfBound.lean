module

public import CoreLean.WilsonLoop.Core.Minimiser
public import CoreLean.SupportedOrbit

@[expose] public section

/-!
# The Numbers of the Minimiser for Given Small Bounds

`exists_isMinimalOrbit` gives one system of numbers of `thm:minimiser`. Its proof works for all small bounds `a^v_0`, `a^v_1` and every large constant `B₃`: the numbers `M₁`, `R₂`, a number `ā`, and a number `B`
exist such that for all `a^v_0, a^v_1 ≤ ā` and `B₃ ≥ B` with `2B₃a^v_1 ≤ a^v_0` (`OrbitBound`) there is one minimal orbit. So the minimiser of the densities can have the bounds which `thm:small-field-step`
chooses.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The minimal orbit for all small bounds** (see the module documentation). -/
theorem exists_isMinimalOrbit_of_orbitBound (hr : G.IsLogRadius r) (hG : G.LieInput) [ConnectedSpace G.carrier] {L : ℕ} (hL : 3 ≤ L) (e₀ R₀ : ℕ) :
    ∃ (eM₁ R₂ : ℕ) (ā B : ℝ), e₀ ≤ eM₁ ∧ R₀ ≤ R₂ ∧ 0 < ā ∧ ∀ a₀ a₁ B₃ : ℝ, OrbitBound ā B a₀ a₁ B₃ → 0 < a₁ →
      ∃ K : MinimiserConstants G r L, K.eM₁ = eM₁ ∧ K.R₂ = R₂ ∧ K.a₀v = a₀ ∧ K.a₁v = a₁ ∧ K.B₃ = B₃ ∧ K.IsMinimalOrbit hr hG := by
  obtain ⟨eE, RE, a₁E, BE, ha₁E, hBE, hE⟩ := exists_hasCriticalFields hr hG hL
  obtain ⟨eC, RC, cC, BC, hcC, hBC, hC⟩ := exists_criticalRegularBound hr hG hL
  obtain ⟨eM, RM, a₀M, cM, ha₀M, hcM, hM⟩ := exists_criticalIsStrictMin hr hG hL
  obtain ⟨δ, hδ, hcov⟩ := exists_criticalFieldsOrbitClosed hr hG hL
  have hc₂ := regAvgSmallConst_pos G hr.pos (by omega : 0 < L)
  have hcm := criticalMarginConst_pos G L
  have hBE₀ : 0 < BE := zero_lt_one.trans_le hBE
  have hBC₀ : 0 < BC := zero_lt_one.trans_le hBC
  have hL3 : 10 ≤ L ^ 3 := le_trans (by norm_num) (Nat.pow_le_pow_left hL 3)
  obtain ⟨ā, hā, l₁, l₂, l₃, l₄, l₅, l₆, l₇, l₈, l₉⟩ : ∃ ā : ℝ, 0 < ā ∧ ā ≤ a₀M ∧ ā ≤ cC ∧ ā ≤ regAvgSmallConst G r L ∧ ā ≤ δ ∧ ā ≤ a₁E ∧ ā ≤ cM ∧ ā ≤ cC / BC ∧ ā ≤ cM / BC ∧ ā ≤ criticalMarginConst G L :=
    ⟨min (min (min a₀M cC) (min (regAvgSmallConst G r L) δ)) (min (min a₁E cM) (min (min (cC / BC) (cM / BC)) (criticalMarginConst G L))),
      lt_min (lt_min (lt_min ha₀M hcC) (lt_min hc₂ hδ)) (lt_min (lt_min ha₁E hcM) (lt_min (lt_min (div_pos hcC hBC₀) (div_pos hcM hBC₀)) hcm)),
      by simp only [min_le_iff, le_refl, true_or, or_true, and_self]⟩
  obtain ⟨eM₁, hEe, hCe, hMe, h3e, h0e, hFe⟩ : ∃ e : ℕ, eE ≤ e ∧ eC ≤ e ∧ eM ≤ e ∧ 3 ≤ e ∧ e₀ ≤ e ∧ (minimiserFloors G r L).1 ≤ e :=
    ⟨max (max eE eC) (max eM (max 3 (max e₀ (minimiserFloors G r L).1))), by omega, by omega, by omega, by omega, by omega, by omega⟩
  obtain ⟨R₂, hER, hCR, hMR, hLR, h0R, hFR⟩ : ∃ R : ℕ, RE ≤ R ∧ RC ≤ R ∧ RM ≤ R ∧ 21 * L ≤ R ∧ R₀ ≤ R ∧ (minimiserFloors G r L).2 ≤ R :=
    ⟨max (max RE RC) (max RM (max (21 * L) (max R₀ (minimiserFloors G r L).2))), by omega, by omega, by omega, by omega, by omega, by omega⟩
  refine ⟨eM₁, R₂, ā, BE, h0e, h0R, hā, fun a₀ a₁ B₃ hb ha₁ => ?_⟩
  have ha₀ := hb.pos
  have hB₃ : 1 ≤ B₃ := hBE.trans hb.le_B₃
  have hBa : B₃ * a₁ ≤ a₀ := by
    have h1 := hb.two_mul_le
    have h2 : 0 ≤ B₃ * a₁ := mul_nonneg (zero_le_one.trans hB₃) ha₁.le
    linarith only [h1, h2]
  have hBE' : BE * a₁ ≤ B₃ * a₁ := mul_le_mul_of_nonneg_right hb.le_B₃ ha₁.le
  have hC₁ : BC * a₁ ≤ cC := (le_div_iff₀' hBC₀).1 (hb.aV1_le.trans l₇)
  have hC₂ : BC * a₁ ≤ cM := (le_div_iff₀' hBC₀).1 (hb.aV1_le.trans l₈)
  -- the numbers with the constant of the critical fields
  let K₀ : MinimiserConstants G r L :=
    { eM₁ := eM₁, R₂ := R₂, a₀v := a₀, a₁v := a₁, B₃ := BE, ten_le_pow_eM₁ := hL3.trans (Nat.pow_le_pow_right (by omega) h3e), two_le_eM₁ := by omega, twentyOne_mul_le_R₂ := hLR, minimiserFloors_fst_le := hFe, minimiserFloors_snd_le := hFR, a₀v_pos := ha₀, a₁v_pos := ha₁
      one_le_B₃ := hBE, two_mul_B₃_mul_a₁v_le := by linarith only [hb.two_mul_le, hBE'], a₀v_le_regAvgSmallConst := hb.aV0_le.trans l₃, B₃_mul_a₁v_le_criticalMarginConst := (hBE'.trans hBa).trans (hb.aV0_le.trans l₉) }
  let K : MinimiserConstants G r L :=
    { eM₁ := eM₁, R₂ := R₂, a₀v := a₀, a₁v := a₁, B₃ := B₃, ten_le_pow_eM₁ := hL3.trans (Nat.pow_le_pow_right (by omega) h3e), two_le_eM₁ := by omega, twentyOne_mul_le_R₂ := hLR, minimiserFloors_fst_le := hFe, minimiserFloors_snd_le := hFR, a₀v_pos := ha₀, a₁v_pos := ha₁
      one_le_B₃ := hB₃, two_mul_B₃_mul_a₁v_le := hb.two_mul_le, a₀v_le_regAvgSmallConst := hb.aV0_le.trans l₃, B₃_mul_a₁v_le_criticalMarginConst := hBa.trans (hb.aV0_le.trans l₉) }
  refine ⟨K, rfl, rfl, rfl, rfl, rfl, MinimiserConstants.IsMinimalOrbit.mono (K := K₀) (K' := K) (fun S e he R _ D hK heK W ↦ ?_) le_rfl le_rfl rfl le_rfl hb.le_B₃⟩
  have hcol := W.supportCollar (MinimiserConstants.Fits.two_le_R₂_mul hK)
  exact minimalOrbit_of_criticalIsStrictMin
    ((hE D (DomainSeq.FitsBlock.mono hK hEe hER) (hEe.trans heK) (W.mono hEe hER)).mono (hb.aV1_le.trans l₅))
    (hC D (DomainSeq.FitsBlock.mono hK hCe hCR) (hCe.trans heK) (W.mono hCe hCR))
    ((hM D (DomainSeq.FitsBlock.mono hK hMe hMR) (hMe.trans heK) (W.mono hMe hMR)).mono (hb.aV0_le.trans l₁) le_rfl)
    (hcov D W.sites hK.L_eq ((Nat.mul_le_mul_right _ (by norm_num : 2 ≤ 4)).trans (MinimiserConstants.Fits.four_mul_L_le hK)) hcol ha₀.le (hb.aV0_le.trans l₄))
    hBE₀.le hcM hBC₀.le ((hBE'.trans hBa).trans (hb.aV0_le.trans l₆)) (hBE'.trans hBa) (hb.aV0_le.trans l₂) hC₁ hC₂

end CoreLean.WilsonLoop

end
