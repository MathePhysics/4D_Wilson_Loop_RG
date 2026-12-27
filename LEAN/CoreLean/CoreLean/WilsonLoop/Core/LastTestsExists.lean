module

public import CoreLean.WilsonLoop.Core.BoxPlaquettes
public import CoreLean.WilsonLoop.Core.LastStageTested
public import CoreLean.WilsonLoop.Core.LastStageThresholds
public import CoreLean.WilsonLoop.Core.LastTests
public import CoreLean.WilsonLoop.Core.SupportMovedMinimiserExists
public import CoreLean.WilsonLoop.Core.WilsonBasePlaquettes

/-!
# The proof of `prop:last-tests`

This file puts together the parts of the proof of `prop:last-tests` of the Core (`Continuum Limit
Drafts/BALABAN_CORE.tex`).  At data at which the tests of the box do not vanish, the data of the
last stage are regular, and the hypotheses of the two comparisons hold
(`Core/LastStageTested.lean`); the comparisons are those of `Core/AwayFromOldPlaquettes.lean` and
`Core/NearOldRegion.lean`, and their bounds are compared with the thresholds of the cascade in
`Core/LastStageThresholds.lean`.  What is left is that the conditions (K1)--(K5) of the proposition
give the numbers of these parts.

## Main statements

* `CoreLean.WilsonLoop.ParameterSystem.IsLastTestsSmall.lastStageRoom`: (K4) and (K5) in the form of
  the comparison with the thresholds.
* `CoreLean.WilsonLoop.ParameterSystem.IsLastTestsSmall.comparison_le`: (K2) and (K3) bound the
  errors of the two comparisons.
* `CoreLean.WilsonLoop.MinimiserConstants.TwoMinimisersComparison.exists_isLastTestsConstants`: the
  proposition for given numbers of the lemmas.
* `CoreLean.WilsonLoop.MinimiserConstants.eventually_exists_isLastTestsConstants`:
  **`prop:last-tests`**.

## References

* Core, `prop:last-tests`, `eq:last-tests-quantities`, `eq:a-star`, `lem:two-minimisers`,
  `prop:box-background`(ii), `prop:box-general`, `def:cascade`.
-/

@[expose] public section

noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator Topology

namespace CoreLean.WilsonLoop

open GaugeGroup

/-! ### The numbers -/

namespace ParameterSystem.IsLastTestsSmall

variable {S : ParameterSystem} {P : ROperationParams} {A δ c : ℝ} {n : ℕ}

/-- **(K4) and (K5) in the form of the comparison with the thresholds** (Core, the proof of
`prop:last-tests`, "The thresholds"), for the bound `(5/2 + C₁₄ M⁶ e^{-ρ d}) ε_n` of the background
of the box, a constant `A ≥ 12 + 16 C₁₄` and a rate `δ ≤ 4 ρ`. -/
theorem lastStageRoom (h : S.IsLastTestsSmall P A δ c n) (hn : n ≤ S.k) {C₁₄ ρ : ℝ} (hC : 0 ≤ C₁₄)
    (hA : 12 + 16 * C₁₄ ≤ A) (hρ : 0 ≤ ρ) (hδ : δ ≤ 4 * ρ) :
    Label.IsSmallOld.LastStageRoom S.toCubeSystem P n S.ε (C₁₄ * (S.M : ℝ) ^ 6) ρ := by
  have hM : (1 : ℝ) ≤ S.M := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
  have hM6 : (1 : ℝ) ≤ (S.M : ℝ) ^ 6 := one_le_pow₀ hM
  have hA₀ : 0 ≤ A := by linarith
  exact
    { ε_nonneg := fun i _ hi ↦ (S.ε_pos i (hi.trans hn)).le
      ε_le := h.K4
      b_nonneg := by positivity
      ρ_nonneg := hρ
      exp_le := by
        have he : Real.exp (-(ρ * (4 * S.M))) ≤ Real.exp (-(δ * S.M)) :=
          Real.exp_le_exp.2 (neg_le_neg (by nlinarith))
        have h₁ : 16 * C₁₄ * (S.M : ℝ) ^ 6 * Real.exp (-(ρ * (4 * S.M))) ≤ 1 := by
          refine le_trans ?_ h.K5_exp
          gcongr
          linarith
        linarith
      startDepth := by
        have h₁ : (12 + 16 * C₁₄) * (S.M : ℝ) ^ 6 ≤ 4 ^ (P.startDepth S.toCubeSystem n - 1) :=
          (mul_le_mul_of_nonneg_right hA (by positivity)).trans h.K5_startDepth
        have : 0 ≤ C₁₄ * (S.M : ℝ) ^ 6 := by positivity
        linarith }

/-- **(K2) and (K3) bound the errors of the two comparisons** (Core, the proof of `prop:last-tests`,
`eq:last-tests-near`, `eq:last-tests-away`), for `ϖ = δ'_n + C₀ M⁷ L^{-N} ε_n`, a constant
`A ≥ 1920 C_c (1 + C₀) + 1280 C_c C_s B₃` and a rate `δ ≤ ρ`. -/
theorem comparison_le (h : S.IsLastTestsSmall P A δ c n) (hn : n ≤ S.k) {Cc C₀ Cs B₃ ρ : ℝ}
    (hCc : 0 ≤ Cc) (hC₀ : 0 ≤ C₀) (hCs : 0 ≤ Cs) (hB₃ : 0 ≤ B₃) (hρ : 0 ≤ ρ)
    (hA : 1920 * (Cc * (1 + C₀)) + 1280 * (Cc * Cs * B₃) ≤ A) (hδ : δ ≤ ρ) {ϖ : ℝ}
    (hϖ : ϖ = P.δ' n + C₀ * ((S.M : ℝ) ^ 7 * ((S.L : ℝ) ^ P.depth)⁻¹ * S.ε n)) {i : ℕ}
    (hi : P.oldOrder n ≤ i) (hin : i ≤ n) :
    10 * Cc * (2 * ϖ + Real.exp (-(ρ * (S.M * S.R (P.oldOrder n)))) *
      (2 * (Cs * (B₃ * (2 * P.aStar)) + 2 * ϖ))) ≤ 1 / 16 * S.ε i := by
  have hε := S.ε_pos n hn
  have ha := P.aStar_pos
  have hδ' := P.δ'_pos n
  set q := (S.M : ℝ) ^ 7 * ((S.L : ℝ) ^ P.depth)⁻¹ * S.ε n with hq
  have hq₀ : 0 ≤ q := by positivity
  set E := Real.exp (-(ρ * (S.M * S.R (P.oldOrder n)))) with hE
  have hE₀ : 0 ≤ E := (Real.exp_pos _).le
  have hE₁ : E ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))
  have hEδ : E ≤ Real.exp (-(δ * S.M * S.R (P.oldOrder n))) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [mul_assoc δ]
    exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have hX₀ : 0 ≤ Cc * (1 + C₀) := by positivity
  have hY₀ : 0 ≤ Cc * Cs * B₃ := by positivity
  have hA₀ : 0 ≤ A := by linarith
  have hϖ₀ : 0 ≤ ϖ := hϖ ▸ by positivity
  have h₂ : 1920 * (Cc * (1 + C₀)) * (P.δ' n + q) ≤ S.ε i :=
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity)).trans (h.K2 i hi hin)
  have h₃ : 1280 * (Cc * Cs * B₃) * P.aStar * E ≤ S.ε i := by
    refine le_trans ?_ (h.K3 i hi hin)
    gcongr
    linarith
  have h₄ : Cc * ϖ ≤ Cc * (1 + C₀) * (P.δ' n + q) := by
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (hϖ.trans_le ?_) hCc
    nlinarith [mul_nonneg hC₀ hδ'.le]
  have h₅ : Cc * ϖ * E ≤ Cc * ϖ := mul_le_of_le_one_right (by positivity) hE₁
  calc _ = 20 * (Cc * ϖ) + 40 * (Cc * Cs * B₃ * P.aStar * E) + 40 * (Cc * ϖ * E) := by ring
    _ ≤ _ := by linarith

end ParameterSystem.IsLastTestsSmall

/-! ### The proposition -/

variable {N : ℕ} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {r : ℝ}
  {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {eMc : ℕ}
  {Kd Kd' : BackgroundFieldNumbers} {Q : LocalisedBackgroundConstants}

/-- **`prop:last-tests` for given numbers of the lemmas** (Core).  Let `K` be numbers of
`thm:minimiser`, `Kd'` numbers of `lem:support-moved-minimiser`, `Pn` of `thm:propagators`, and let
`lem:two-minimisers`(ii) hold with the numbers `Kd` and `Q` for the block size `M_c = L^{eMc}`,
`M_c ≥ L R₂ M₁`.  There is a bound `a₀ > 0` of `a_⋆`, and for all numbers of `prop:free-data` and
`prop:box-general` a constant `A ≥ 1`, and for every `a_⋆ ≤ a₀` a number `c > 0`, with which the
proposition holds with the rate `¼ δ₂`. -/
theorem MinimiserConstants.TwoMinimisersComparison.exists_isLastTestsConstants (hL28 : 28 ≤ L)
    (htwo : K.TwoMinimisersComparison hr hG eMc Kd Q) (hK : K.IsMinimalOrbit hr hG)
    (Pn : PropagatorNumbers L K.R₂) (hS : HasSupportMovedMinimiser K hr hG Kd')
    (hMc : L * K.R₂ * K.M₁ ≤ L ^ eMc) :
    ∃ a₀ > (0 : ℝ), ∀ c₉ B₈ c₁₀ C₁₄ : ℝ, K.IsFreeDataConstants hr hG eMc c₉ B₈ →
      K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → ∃ A ≥ (1 : ℝ),
      ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∃ c > (0 : ℝ),
        K.IsLastTestsConstants hr hG eMc c₉ aStar A (Q.δ₂ / 4) c := by
  obtain ⟨Cs, cs, hs⟩ := exists_isAxialStraightConstants (G := G) hr hG
  obtain ⟨a₀, s, ha₀, hs₀, hsmall⟩ := K.exists_forall_isLastStageSmall hs Kd Q eMc
  have hB₃ := K.B₃_pos
  have hCs : 0 ≤ Cs := zero_le_one.trans hs.one_le
  have hCc := Q.Cc_nonneg
  have hQs := Q.Cs_nonneg
  have hδ₂ := Q.δ₂_pos
  refine ⟨a₀, ha₀, fun c₉ B₈ c₁₀ C₁₄ hf hb ↦ ?_⟩
  have hB₈ : 0 < B₈ := zero_lt_one.trans_le hf.one_le
  obtain ⟨C₀, hC₀, hstage⟩ := hS.exists_lastStage_of_boxFactor_ne_zero hL28 hK Pn hMc hf hb
  obtain ⟨C, -, hplaq⟩ := htwo.exists_isBoxPlaquetteConstants hL28 hK
    ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by omega))).trans hMc) hf hb
  -- the constant `A`
  have hC : 0 ≤ max C 0 := le_max_right _ _
  have hX₀ : 0 ≤ Q.Cc * (1 + C₀) := by positivity
  have hY₀ : 0 ≤ Q.Cc * Cs * K.B₃ := by positivity
  have hZ₀ : 0 ≤ 10 * Q.Cc * Q.Cs := by positivity
  refine ⟨12 + 16 * max C 0 + 10 * Q.Cc * Q.Cs +
    (1920 * (Q.Cc * (1 + C₀)) + 1280 * (Q.Cc * Cs * K.B₃)), by linarith, fun a ha haa ↦ ?_⟩
  set A := 12 + 16 * max C 0 + 10 * Q.Cc * Q.Cs +
    (1920 * (Q.Cc * (1 + C₀)) + 1280 * (Q.Cc * Cs * K.B₃)) with hAdef
  obtain ⟨c₁, hc₁, hc₁₀, hstage⟩ := hstage a ha
  obtain ⟨c₂, -, hb', hbp⟩ := hplaq a ha
  have hc₂ := hb'.pos
  -- the number `c`
  have ev (x : ℝ) {b : ℝ} (hb : 0 < b) : ∀ᶠ c in 𝓝[>] (0 : ℝ), x * c ≤ b :=
    nhdsWithin_le_nhds (eventually_const_mul_le_nhds_zero x hb)
  obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ :=
    ((eventually_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))).and <| (ev 1 hc₁).and <| (ev 1 hc₂).and <|
      (ev (5 * B₈) (by positivity : 0 < 2 * a)).and (ev (2 * (1 + C₀)) hs₀)).exists
  rw [one_mul] at h₁ h₂
  refine ⟨c, hc, ?_⟩
  intro S hL 𝔫 h𝔫 h𝔱 n ℓ P X hX hnum hκ hPa hsm R W hφ hbox
  have hn := ℓ.ord_le
  have hold : P.oldOrder n ≤ n := P.oldOrder_le n
  have hε := S.ε_pos n hn
  have hδ' := P.δ'_pos n
  have hκ₀ : 0 < 𝔫.κs := hnum.κs_eq ▸ S.κs_pos
  have hκ' : 𝔫.κs ≤ 1 / 4 := hnum.κs_eq ▸ hκ
  have hM : (1 : ℝ) ≤ S.M := by exact_mod_cast Nat.one_le_pow _ _ S.L_pos
  have hLN : ((S.L : ℝ) ^ P.depth)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast S.L_pos))
  -- (K1)
  have hK1 : (S.M : ℝ) ^ 7 * S.ε n + P.δ' n ≤ c :=
    (le_mul_of_one_le_left (by positivity) (by linarith : 1 ≤ A)).trans
      (hsm.K1.trans (min_le_right _ _))
  have hM7 : 0 ≤ (S.M : ℝ) ^ 7 * S.ε n := by positivity
  have hδc : P.δ' n ≤ c := by linarith
  have hM6 : (S.M : ℝ) ^ 6 * S.ε n ≤ c :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM (by norm_num)) hε.le).trans
      (by linarith : (S.M : ℝ) ^ 7 * S.ε n ≤ c)
  -- the data of the last stage in the gauge of the box
  obtain ⟨href, hnear⟩ := hstage S.toCubeSystem hL 𝔫 h𝔫 h𝔱 hκ₀ hκ' n ℓ P X hX hPa
    hsm.isBoxSmall.seven_le_R (by rw [hnum.ε_eq _ hold]; exact ENNReal.ofReal_ne_top) (S.ε n) hε
    (hnum.ε_eq n le_rfl) (hsm.isBoxSmall.pow_sixteen_mul_ε_le.trans h₁)
    (hsm.isBoxSmall.pow_five_mul_R_mul_ε_le.trans h₁) (hδc.trans h₁) R W _ hφ hbox rfl
  set V' := ℓ.boxGaugedData P.toOperationParams X R
    (ℓ.boxReferenceData P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n)) W with hV'
  set ϑ := C₀ * ((S.M : ℝ) ^ 7 * ((S.L : ℝ) ^ P.depth)⁻¹ * S.ε n) with hϑ
  have hϑ₀ := href.ϑ_nonneg
  have hϑc : ϑ ≤ C₀ * c := by
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (by linarith : (S.M : ℝ) ^ 7 * S.ε n ≤ c)) hC₀
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hLN) hε.le
  have hα : 5 * (K.B₃ * B₈ * (S.M : ℝ) ^ 6 * S.ε n) ≤ 2 * K.B₃ * P.aStar := by
    have := mul_le_mul_of_nonneg_left hM6 (by positivity : 0 ≤ 5 * B₈)
    have := mul_le_mul_of_nonneg_left (this.trans h₃) hB₃.le
    rw [hPa]
    linarith
  -- the smallness of the two comparisons
  have hcC : 0 ≤ C₀ * c := mul_nonneg hC₀ (le_of_lt hc)
  have hsm₁ := hsmall P.aStar_pos.le (hPa.trans_le haa) hα (by linarith : P.δ' n ≤ s)
    (by linarith : ϑ ≤ s)
  have hsm₂ := hsmall P.aStar_pos.le (hPa.trans_le haa)
    (by nlinarith [P.aStar_pos] : K.B₃ * P.aStar ≤ 2 * K.B₃ * P.aStar)
    (by linarith : 2 * (P.δ' n + ϑ) ≤ s) hs₀.le
  have hcomp {i : ℕ} (hi : P.oldOrder n ≤ i) (hin : i ≤ n) := hsm.comparison_le hn hCc hC₀ hCs
    hB₃.le (by positivity : 0 ≤ Q.δ₂ / 4) (by linarith) le_rfl (ϖ := P.δ' n + ϑ)
    (by rw [hϑ]) hi hin
  have hεh := S.ε_pos _ (hold.trans hn)
  have H := h𝔫.minimiserHyp_stageLocalSeq hX hL P.depth
  have hreg : hX.IsStageRegular hL 𝔫 P.depth V' :=
    href.isRegularData.mono (hsm₁.a_le.trans h𝔫.a₁v_eq.ge)
  -- the plaquettes of the last stage
  have hpl := href.lastStagePlaquettes (ε := S.ε) (b := max C 0 * (S.M : ℝ) ^ 6) (ρ := Q.δ₂ / 2)
    hnear h𝔫 h𝔱 htwo hs (by linarith [hsm₁.a_le, P.aStar_pos]) hsm₁ hsm₂
    (F := (hX.stageMinimiser hL 𝔫 P.depth V').extend 1) (SupportField.restrict_extend _ _) hκ₀ hκ'
    hεh (hnum.ε_eq _ hold)
    (Label.IsSmallOld.boxHalfFactor_ne_zero_of_boxFactor_ne_zero hφ)
    ((hcomp le_rfl hold).trans (by linarith)) (fun j hj hjn ↦ le_trans ?_ (hcomp hj hjn))
    fun p hp ↦ ?_
  · have hV'reg := hX.isRegularData_stageLocalData_boxGaugedData_iff hL
      (ℓ.boxReferenceData P X 𝔫 R (c₉ * (S.M : ℝ)⁻¹ ^ 10) (W n)) W (R := R)
      (H.two_mul_L_le) P.depth 𝔫.cubeTest.a₁v
    have key := hpl.cascadeFunction_eq_one (hsm.lastStageRoom hn hC (by linarith)
      (by positivity) (by linarith)) (fun i _ hi ↦ hnum.ε_eq i hi) hκ₀ hreg
    rw [hV', hX.cascadeFunction_boxGaugedData hL _ W H.toMinimiserUniquenessHyp] at key
    exact ⟨hV'reg.1 hreg, key⟩
  · -- the error away from the old region
    exact mul_le_mul_of_nonneg_left (add_le_add (by linarith) (mul_le_mul_of_nonneg_left
      (by linarith) (Real.exp_pos _).le)) (by positivity)
  · -- `eq:box-background-plaquettes`
    have hpX : p ∈ plaquettesIn ((S.pi n ℓ.ord_le).unionSites X) :=
      mem_plaquettesIn.2 ⟨(mem_plaquettesIn.1 hp).1,
        (mem_plaquettesIn.1 hp).2.trans (CubeGrid.shrinkSites_subset _ _)⟩
    rw [Label.plaqDev_boxReferenceField (SupportField.restrict_extend 1 _) hpX]
    refine hbox.plaqDev_boxMinimiserAt_le hX h𝔫 h𝔱 (hbp.mono le_rfl (le_max_left _ _)) hκ₀ hκ'
      hsm.isBoxSmall.seven_le_R hε (hnum.ε_eq n le_rfl)
      (hsm.isBoxSmall.pow_sixteen_mul_ε_le.trans h₂)
      (hsm.isBoxSmall.pow_five_mul_R_mul_ε_le.trans h₂) (le_trans ?_ hsm.exp_R_le) R
      (SupportField.restrict_extend _ _) hpX (mem_plaquettesIn.1 hp).2
    have := P.aStar_pos
    rw [hPa] at this ⊢
    gcongr
    · linarith
    · linarith

/-- **The tests of the box imply the last tests of the cascade** (Core, `prop:last-tests`): for a
compact connected group and `L ≥ 28`, the numbers `K` of `thm:minimiser` beyond some thresholds have
a rate `δ > 0` such that for every large block size `M_c = L^{eMc}` there is a bound `a₀ > 0` of
`a_⋆` (the Core's `a_∘`), and for all numbers of `prop:free-data` and `prop:box-general` a constant
`A ≥ 1`, and for every `a_⋆ ≤ a₀` a number `c > 0`, with which the proposition holds
(`IsLastTestsConstants`).

The proof compares `U^{(N)}_{n,X}` near the old region with the minimiser `U_{h,1/2}` of the test
and elsewhere with the background `U^r_0` of the box, by `lem:two-minimisers`, on the supports of
`lem:last-tests-supports`. -/
theorem MinimiserConstants.eventually_exists_isLastTestsConstants [ConnectedSpace G.carrier]
    (hr : G.IsLogRadius r) (hG : G.LieInput) (hL : 28 ≤ L) :
    ∀ᶠ K in orbitRegime L hr hG, ∃ δ > (0 : ℝ), ∀ᶠ eMc in atTop, ∃ a₀ > (0 : ℝ),
      ∀ c₉ B₈ c₁₀ C₁₄ : ℝ, K.IsFreeDataConstants hr hG eMc c₉ B₈ →
        K.IsBoxGeneralConstants hr hG eMc c₉ B₈ c₁₀ C₁₄ → ∃ A ≥ (1 : ℝ),
      ∀ aStar : ℝ, 0 < aStar → aStar ≤ a₀ → ∃ c > (0 : ℝ),
        K.IsLastTestsConstants hr hG eMc c₉ aStar A δ c := by
  filter_upwards [eventually_isMinimalOrbit, eventually_exists_twoMinimisersComparison hr hG,
    eventually_exists_hasSupportMovedMinimiser hr hG (by omega) le_rfl,
    eventually_holds ⟨0, L * (20 + 5 * (21 * L)) + 6, 1, fun _ _ ↦ one_pos⟩]
    with K hK ⟨Kd, δ₂, h⟩ ⟨Kd', _, hS⟩ hR₂
  have hδ₂ : 0 < δ₂ := by
    obtain ⟨_, Q, rfl, -⟩ := h.exists
    exact Q.δ₂_pos
  refine ⟨δ₂ / 4, by positivity, ?_⟩
  filter_upwards [h, K.eventually_le_blockSize _] with eMc ⟨Q, hQ, _, htwo⟩ hMc
  exact hQ ▸ htwo.exists_isLastTestsConstants hL hK ⟨21 * L, le_rfl, hR₂.R₀_le⟩ hS hMc

end CoreLean.WilsonLoop
