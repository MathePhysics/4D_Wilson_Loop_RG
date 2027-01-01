module

public import CoreLean.WilsonLoop.Core.MinimiserAtReferenceCentre
public import CoreLean.WilsonLoop.Core.MinimiserTwoContinuations
public import CoreLean.WilsonLoop.Core.ComplexMinimiserDefined

/-!
# The centre of a reference field: small constants, and two continuations

For a reference field `U` with a small constant the averages of `U` are regular data with a small
constant, and so is their minimal configuration.  At small complex rows the minimiser about these data
does not depend on the continuation of the minimal configuration off the support (Core,
`def:chain-pair`(ii), `lem:complex-minimisers`).

## Main statements

* `CoreLean.WilsonLoop.LocalisedSetting.exists_regular_and_minimiser_eq`.

## References

* Core `lem:complex-minimisers`, `def:chain-pair`(ii), `lem:regular-averages`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.LocalisedSetting

open SequenceIndex RetainedVariational BlockFormDirichlet

/-- **The centre of a reference field with a small constant** (Core, `lem:complex-minimisers`): for
numbers `ε₀, ρ_m > 0` and `M ≥ 0` there are `ϑ > 0` and `s ∈ (0, ρ_m]` with the following property.  Let `V₀` be
the averages of a field `U` which is regular with the constant `ϑ`.  Then the data `V₀` and their
minimal configuration are regular with the constant `ε₀`, and the minimisers about `V₀` built on two
continuations of this configuration, with radii `≥ s` and bounds in `[0, M]`, are equal on the bonds
of the support at the data `e^{iB}V₀` with a complex row `‖B‖ ≤ s`. -/
theorem exists_regular_and_minimiser_eq {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier]
    {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) {L : ℕ} (hL : 3 ≤ L)
    {K : MinimiserConstants G r L} (hK : K.IsMinimalOrbit hr hG) {ε₀ M ρm : ℝ} (hε₀ : 0 < ε₀)
    (hM : 0 ≤ M) (hρm : 0 < ρm) :
    ∃ ϑ s : ℝ, 0 < ϑ ∧ 0 < s ∧ s ≤ 1 / 4 ∧ s ≤ ρm ∧
      ∀ {S : Scales} {e e' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {R R' : ℕ} [NeZero R']
        (𝔖 : LocalisedSetting he R he' R'), K.Fits 𝔖.D' →
      ∀ {heM₁ : K.eM₁ ≤ S.mT + S.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ →
      ∀ {U : SupportField G 𝔖.X}, U ∈ regularFields 𝔖.D 𝔖.X hG ϑ →
      ∀ {V₀ : Data G S}, (∀ i hi, ∀ b ∈ 𝔖.D'.layerBonds i hi, b ∈ S.bondsWithin i hi 𝔖.Y →
        V₀ i b.1 b.2 = Data.averages hr (U.extend 1) i b.1 b.2) →
      IsRegularData hr 𝔖.D' 𝔖.Y V₀ ε₀ ∧
      axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀ ∈
        regularFields 𝔖.D' 𝔖.Y hG ε₀ ∧
      RegularDataOn 𝔖.D'.toSeqDom (S.toTorus 𝔖.Y) (V₀.toLayer 𝔖.D') ε₀ ∧
      ∀ {F₀ F₁ : GField G S.size},
        SupportField.restrict 𝔖.Y F₀ =
          axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀ →
        SupportField.restrict 𝔖.Y F₁ =
          axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀ →
      ∀ {ρ₀ ρ₁ M₀ M₁ : ℝ}, s ≤ ρ₀ → s ≤ ρ₁ → 0 ≤ M₀ → M₀ ≤ M → 0 ≤ M₁ → M₁ ≤ M →
        𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y K.a₀v V₀ F₀ ρ₀ M₀ →
        𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y K.a₀v V₀ F₁ ρ₁ M₁ →
      ∀ B ∈ rowPolydiscC G (LBond 𝔖.D'.toSeqDom) s, ∀ b ∈ bondsIn 𝔖.Y,
        𝔖.D'.complexAxialMinimiser hG 𝔖.Y V₀ F₀ ρ₀ M₀
            (retainedBackgroundMovedData (V₀.toLayer 𝔖.D') B) b.1 b.2 =
          𝔖.D'.complexAxialMinimiser hG 𝔖.Y V₀ F₁ ρ₁ M₁
            (retainedBackgroundMovedData (V₀.toLayer 𝔖.D') B) b.1 b.2 := by
  obtain ⟨cR, CR, hcR, hCR, hmoved⟩ :=
    retained_background_moved_data_regular_on G G.isClosed_mats L
  obtain ⟨cD, hcD, hdef⟩ := DomainSeq.exists_isComplexAxialMinimiserDefined (N := N) hG L
  have hCR₀ : 0 < CR := by linarith only [hCR]
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have hB₃ : 0 < K.B₃ := one_pos.trans_le K.one_le_B₃
  have ha₁ := K.a₁v_pos
  have hav := avgDomainConst_pos (N := N) hr.pos (by omega : 0 < L)
  have hreg₀ := regAvgSmallConst_pos (G := G) hr.pos (by omega : 0 < L)
  -- the constant of the data
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min (min ε₀ (ε₀ / K.B₃)) (min cR (cD / K.B₃)))
    (min (min K.a₁v (K.a₁v / CR)) (min (avgDomainConst N r L) (avgDomainConst N r L / CR))) :=
    ⟨_, rfl⟩
  have hεp : 0 < ε := by rw [hε]; positivity
  have hεl := hε ▸ min_le_left (min (min ε₀ (ε₀ / K.B₃)) (min cR (cD / K.B₃)))
    (min (min K.a₁v (K.a₁v / CR)) (min (avgDomainConst N r L) (avgDomainConst N r L / CR)))
  have hεr := hε ▸ min_le_right (min (min ε₀ (ε₀ / K.B₃)) (min cR (cD / K.B₃)))
    (min (min K.a₁v (K.a₁v / CR)) (min (avgDomainConst N r L) (avgDomainConst N r L / CR)))
  simp only [le_min_iff] at hεl hεr
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hεl
  obtain ⟨⟨h₅, h₆⟩, h₇, h₈⟩ := hεr
  have h₂' : K.B₃ * ε ≤ ε₀ := (le_div_iff₀' hB₃).1 h₂
  have h₄' : K.B₃ * ε ≤ cD := (le_div_iff₀' hB₃).1 h₄
  have h₆' : CR * ε ≤ K.a₁v := (le_div_iff₀' hCR₀).1 h₆
  have h₈' : CR * ε ≤ avgDomainConst N r L := (le_div_iff₀' hCR₀).1 h₈
  refine ⟨min (ε / (2 * (L : ℝ) ^ 2)) (regAvgSmallConst G r L / (L : ℝ) ^ 2),
    min (min (min ε (1 / 4)) (cD / (M + 1))) ρm, by positivity, by positivity,
    (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)), min_le_right _ _, ?_⟩
  obtain ⟨ϑ, hϑ⟩ : ∃ ϑ : ℝ, ϑ = min (ε / (2 * (L : ℝ) ^ 2)) (regAvgSmallConst G r L / (L : ℝ) ^ 2) :=
    ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = min (min (min ε (1 / 4)) (cD / (M + 1))) ρm := ⟨_, rfl⟩
  rw [← hϑ, ← hs]
  have hϑp : 0 < ϑ := by rw [hϑ]; positivity
  have hsp : 0 < s := by rw [hs]; positivity
  have hϑ₁ : 2 * (L : ℝ) ^ 2 * ϑ ≤ ε := (le_div_iff₀' (by positivity)).1 (hϑ ▸ min_le_left _ _)
  have hϑ₂ : (L : ℝ) ^ 2 * ϑ ≤ regAvgSmallConst G r L :=
    (le_div_iff₀' (by positivity)).1 (hϑ ▸ min_le_right _ _)
  have hsε : s ≤ ε := hs ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs₄ : s ≤ 1 / 4 :=
    hs ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hsM : (M + 1) * s ≤ cD := (le_div_iff₀' (by positivity)).1 (hs ▸ (min_le_left _ _).trans (min_le_right _ _))
  intro S e e' he he' R R' _ 𝔖 hfit heM₁ hsupp U hU V₀ hV₀
  obtain rfl : S.L = L := hfit.L_eq
  have H := hK.minimiserHyp hfit hsupp.toSupport
  have hRM := H.two_mul_L_le
  have heM₁1 : 1 ≤ K.eM₁ := by have := K.two_le_eM₁; omega
  have hR₂ : 5 < K.R₂ := by have := K.twentyOne_mul_le_R₂; omega
  have hwide : 𝔖.D'.toSeqDom.IsWide (S.toTorus 𝔖.Y) := hsupp.toSupport.isWide hR₂
  -- the data are regular
  have hV₀reg : IsRegularData hr 𝔖.D' 𝔖.Y V₀ ε := by
    have havg : IsRegularData hr 𝔖.D' 𝔖.Y (Data.averages hr (U.extend 1))
        (2 * ((S.L : ℝ) ^ 2 * ϑ)) :=
      isRegularData_averages_extend_of_mem_regularFields hr 𝔖.D' hRM H.hasCollar 𝔖.D 𝔖.Ω_subset
        𝔖.Y_subset_X hG hϑp.le hϑ₂ hU 1
    have heq : V₀.EqOnLayers 𝔖.D' 𝔖.Y (Data.averages hr (U.extend 1)) :=
      ⟨fun j hj b hb h h' ↦ hV₀ j hj b hb (Scales.mem_bondsWithin.2 ⟨h, h'⟩)⟩
    exact ((heq.isRegularData_iff hRM H.hasCollar).2 havg).mono (by rw [← mul_assoc]; exact hϑ₁)
  have hminreg : axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀ ∈
      regularFields 𝔖.D' 𝔖.Y hG (K.B₃ * ε) :=
    H.axialMinimiser_mem_regularFields _ hεp.le h₅ hV₀reg
  have hV₀D : RegularDataOn 𝔖.D'.toSeqDom (S.toTorus 𝔖.Y) (V₀.toLayer 𝔖.D') ε := by
    have h := (hsupp.toSupport.isRegularData_iff hr heM₁1 hRM h₇).1 hV₀reg
    rw [← 𝔖.D'.ef_preimage_toTorus] at h
    exact retained_support_regular_data_on 𝔖.D'.toSeqDom _ _ h
  refine ⟨hV₀reg.mono h₁, regularFields_mono h₂' hminreg,
    fun j i k x hp hx ↦ (hV₀D j i k x hp hx).trans h₁, ?_⟩
  intro F₀ F₁ hF₀ hF₁ ρ₀ ρ₁ M₀ M₁ hρ₀ hρ₁ hM₀ hM₀' hM₁ hM₁' hb₀ hb₁ B hB b hb
  have hlog : (1 / 4 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
  -- the moved data at real rows are regular
  have hreg (B : LBond 𝔖.D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ) (hB : ∀ c, B c ∈ G.lie)
      (hBn : ‖B‖ ≤ s) (V : Data G S)
      (hV : V.toLayer 𝔖.D' = retainedBackgroundMovedData (V₀.toLayer 𝔖.D') B) :
      IsRegularData hr 𝔖.D' 𝔖.Y V K.a₁v := by
    have h := (hmoved 𝔖.D'.toSeqDom rfl hRM (S.toTorus 𝔖.Y) hwide (V₀.toLayer 𝔖.D') ε hεp.le h₃
      hV₀D (V₀.toLayer_mem 𝔖.D') B (hBn.trans hsε) hB).2
    rw [← hV] at h
    have h' : IsRegularData hr 𝔖.D' 𝔖.Y V (CR * ε) := by
      refine (hsupp.toSupport.isRegularData_iff hr heM₁1 hRM h₈').2 ?_
      rw [← 𝔖.D'.ef_preimage_toTorus]
      refine (supportedRegularData_iff_regularDataOn 𝔖.D'.toSeqDom
        (𝔖.D'.toSeqDom.ef ⁻¹' S.toTorus 𝔖.Y) (V.toLayer 𝔖.D') (CR * ε)).2 fun j i k x hp hx ↦ ?_
      exact h j i k x hp fun a b ↦ Set.image_preimage_subset _ _ (hx a b)
    exact h'.mono h₆'
  -- the minimisers are defined at the complex rows
  have hdefined {F : GField G S.size} (hF : SupportField.restrict 𝔖.Y F =
      axialMinimiser hr 𝔖.D' 𝔖.Y hG (TransportRule.mean S hr hG) K.a₀v K.a₁v V₀) {ρ M' : ℝ}
      (hρ : s ≤ ρ) (hM' : 0 ≤ M') (hM'M : M' ≤ M)
      (hbase : 𝔖.D'.IsSupportBackgroundBase hG 𝔖.Y K.a₀v V₀ F ρ M')
      (B : LBond 𝔖.D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ)
      (hB : B ∈ rowPolydiscC G (LBond 𝔖.D'.toSeqDom) s) :
      𝔖.D'.IsComplexAxialMinimiserDefined hG 𝔖.Y K.a₀v V₀ F ρ M'
        (retainedBackgroundMovedData (V₀.toLayer 𝔖.D') B) := by
    have hrow : WilsonLoop.layerRows (retainedBackgroundMovedData (V₀.toLayer 𝔖.D') B)
        (V₀.toLayer 𝔖.D') = B :=
      DomainSeq.layerRows_retainedBackgroundMovedData ((hB.2.trans hs₄).trans_lt hlog)
    refine hdef (S := S) rfl 𝔖.D' hRM 𝔖.Y H.hasCollar K.a₀v ρ M' V₀ F hbase (K.B₃ * ε)
      (by positivity) h₄' (hF ▸ hminreg) _ (fun c ↦ ?_) (hrow.symm ▸ ⟨hB.1, hB.2.trans hρ⟩) ?_
    · have hc : ‖B c‖ ≤ 1 / 4 := (norm_le_pi_norm B c).trans (hB.2.trans hs₄)
      rw [retainedBackgroundMovedData, mul_inv_cancel_right]
      exact (norm_expU_I_smul_sub_one_le_two_mul (hc.trans (by norm_num))).trans_lt
        (by linarith only [hc])
    · rw [hrow]
      refine (mul_le_mul hM'M hB.2 (norm_nonneg B) hM).trans ?_
      linarith only [hsM, hsp]
  exact DomainSeq.complexAxialMinimiser_eq_of_restrict (hr := hr) (B₃ := K.B₃)
    H.toMinimiserUniquenessHyp H.hasCollar (hV₀reg.mono h₅) hF₀ hF₁ hs₄ hreg
    (hdefined hF₀ hρ₀ hM₀ hM₀' hb₀) (hdefined hF₁ hρ₁ hM₁ hM₁' hb₁) hB hb

end CoreLean.WilsonLoop.LocalisedSetting
