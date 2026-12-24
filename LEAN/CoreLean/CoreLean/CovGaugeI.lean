module

public import CoreLean.CovGaugeCharts
public import CoreLean.CovariantGaugeStatement
public import CoreLean.P3B24d
public import CoreLean.P3B27c
public import CoreLean.P3B29d

@[expose] public section

/-! # `lem:covariant-gauge`, CVG5: the part (i)

Proof of `lem:covariant-gauge`(i): "`Θ = wT_𝐔` is holomorphic, being a product of holomorphic functions
(Proposition `prop:cube-gauge` and Lemma `lem:block-average-transports`), with values in `G` for real `A'`; and
`‖Ad_Θ^{±1}X‖ ⩽ 2e^{3C₁₇M(α'₀+α'₁)}‖X‖` from the bounds of `w` and of `T_𝐔`."

* `ad_factor_bound`: for `w_r ∈ G`, `‖w_c − id‖ ⩽ ε ⩽ ½` and `‖Ad_T^{±1}Z‖ ⩽ 2‖Z‖`, the product `Θ = w_rw_cT` has
  `‖Ad_Θ^{±1}X‖ ⩽ 2e^{3ε}‖X‖`: `Ad_{w_r}` is an isometry (`GaugeGroup.opNorm_Ad`), `‖w_c‖ ⩽ 1 + ε`, `‖w_c^{−1}‖ ⩽
  (1 − ε)^{−1}` (from `w_c^{−1} = id + w_c^{−1}(id − w_c)`), and `(1 + ε)(1 − ε)^{−1} ⩽ e^{3ε}` (`e^{3ε} ⩾ 1 + 3ε +
  9ε²/2`, `Real.quadratic_le_exp_of_nonneg`; FINDINGS F567).
* `cube_theta_i`: at a representative, `T_𝐔` is the transport of the move `e^{ia₀A'}U` on `T_□` (`cube_move_setup`,
  `cube_transport_restrict`), which is holomorphic in `A'` (`supported_W_analyticAt`, composed with the restriction of
  the form to the bonds of `□₀`, `formT`, at every `A''` by `restrict_pair_eq_move`), in `G` for real `A'`
  (`supported_W_real`), and has `‖Ad^{±1}Z‖ ⩽ 2‖Z‖` (`supported_W_bound`); `w` is holomorphic on an open set containing
  the representatives and `G`-valued for real `A'` (`CubeGauge.holo`, `CubeGauge.real`). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **`(1 + ε)(1 − ε)^{−1} ⩽ e^{3ε}`** for `0 ⩽ ε ⩽ ½`. -/
theorem one_add_div_one_sub_le_exp {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 2) :
    (1 + ε) * (1 - ε)⁻¹ ≤ Real.exp (3 * ε) := by
  have hp : 0 < 1 - ε := by linarith
  have hq := Real.quadratic_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ 3 * ε)
  rw [← div_eq_mul_inv, div_le_iff₀ hp]
  -- `(1 + 3ε + 9ε²/2)(1 − ε) − (1 + ε) = ε(1 + 3ε/2 − 9ε²/2) ⩾ 0`
  have hpoly : 1 + ε ≤ (1 + 3 * ε + (3 * ε) ^ 2 / 2) * (1 - ε) := by
    nlinarith only [h0, h1, mul_nonneg h0 h0, mul_nonneg (mul_nonneg h0 h0) (by linarith : (0 : ℝ) ≤ 1 / 2 - ε)]
  exact hpoly.trans (mul_le_mul_of_nonneg_right hq hp.le)

/-- **`‖Ad_Θ^{±1}X‖ ⩽ 2e^{3ε}‖X‖` for `Θ = w_rw_cT`.** -/
theorem ad_factor_bound (G : GaugeGroup N) {wr wc T : GLN} (hwr : wr ∈ G.carrier) {ε : ℝ} (h0 : 0 ≤ ε)
    (h1 : ε ≤ 1 / 2) (hwc : ‖(wc : Mat) - 1‖ ≤ ε) (hT : ∀ Z : Mat, ‖Ad T Z‖ ≤ 2 * ‖Z‖ ∧ ‖Ad T⁻¹ Z‖ ≤ 2 * ‖Z‖)
    (X : Mat) :
    ‖Ad (wr * wc * T) X‖ ≤ 2 * Real.exp (3 * ε) * ‖X‖ ∧
      ‖Ad (wr * wc * T)⁻¹ X‖ ≤ 2 * Real.exp (3 * ε) * ‖X‖ := by
  have hp : 0 < 1 - ε := by linarith
  -- `‖w_c‖ ⩽ 1 + ε`
  have hn : ‖(wc : Mat)‖ ≤ 1 + ε := by
    calc ‖(wc : Mat)‖ = ‖1 + ((wc : Mat) - 1)‖ := by rw [add_sub_cancel]
      _ ≤ ‖(1 : Mat)‖ + ‖(wc : Mat) - 1‖ := norm_add_le _ _
      _ ≤ 1 + ε := by rw [norm_one]; linarith
  -- `‖w_c^{−1}‖ ⩽ (1 − ε)^{−1}`, from `w_c^{−1} = id + w_c^{−1}(id − w_c)`
  have hni : ‖((wc⁻¹ : GLN) : Mat)‖ ≤ (1 - ε)⁻¹ := by
    have e : ((wc⁻¹ : GLN) : Mat) = 1 + ((wc⁻¹ : GLN) : Mat) * (1 - (wc : Mat)) := by
      rw [mul_sub, mul_one, Units.inv_mul, add_sub_cancel]
    have h : ‖((wc⁻¹ : GLN) : Mat)‖ ≤ 1 + ‖((wc⁻¹ : GLN) : Mat)‖ * ε := by
      calc ‖((wc⁻¹ : GLN) : Mat)‖ = ‖1 + ((wc⁻¹ : GLN) : Mat) * (1 - (wc : Mat))‖ := by rw [← e]
        _ ≤ ‖(1 : Mat)‖ + ‖((wc⁻¹ : GLN) : Mat) * (1 - (wc : Mat))‖ := norm_add_le _ _
        _ ≤ 1 + ‖((wc⁻¹ : GLN) : Mat)‖ * ε := by
          rw [norm_one]
          gcongr
          refine (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
          rw [norm_sub_rev]; exact hwc
    rw [inv_eq_one_div (1 - ε), le_div_iff₀ hp]
    nlinarith only [h]
  have hK := one_add_div_one_sub_le_exp h0 h1
  have hK0 : 0 ≤ (1 + ε) * (1 - ε)⁻¹ := by positivity
  -- `‖Ad_{w_c}^{±1}Y‖ ⩽ (1 + ε)(1 − ε)^{−1}‖Y‖ ⩽ e^{3ε}‖Y‖`
  have hAdc : ∀ Y : Mat, ‖Ad wc Y‖ ≤ Real.exp (3 * ε) * ‖Y‖ ∧ ‖Ad wc⁻¹ Y‖ ≤ Real.exp (3 * ε) * ‖Y‖ := by
    intro Y
    have hY := norm_nonneg Y
    have hin := norm_nonneg ((wc⁻¹ : GLN) : Mat)
    constructor
    · calc ‖Ad wc Y‖ ≤ ‖(wc : Mat)‖ * ‖Y‖ * ‖((wc⁻¹ : GLN) : Mat)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ ≤ (1 + ε) * ‖Y‖ * (1 - ε)⁻¹ := by gcongr
        _ = (1 + ε) * (1 - ε)⁻¹ * ‖Y‖ := by ring
        _ ≤ Real.exp (3 * ε) * ‖Y‖ := mul_le_mul_of_nonneg_right hK hY
    · calc ‖Ad wc⁻¹ Y‖ ≤ ‖((wc⁻¹ : GLN) : Mat)‖ * ‖Y‖ * ‖(((wc⁻¹)⁻¹ : GLN) : Mat)‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖((wc⁻¹ : GLN) : Mat)‖ * ‖Y‖ * ‖(wc : Mat)‖ := by rw [inv_inv]
        _ ≤ (1 - ε)⁻¹ * ‖Y‖ * (1 + ε) := by gcongr
        _ = (1 + ε) * (1 - ε)⁻¹ * ‖Y‖ := by ring
        _ ≤ Real.exp (3 * ε) * ‖Y‖ := mul_le_mul_of_nonneg_right hK hY
  have hE := Real.exp_pos (3 * ε)
  constructor
  · rw [Ad_mul, Ad_mul, GaugeGroup.opNorm_Ad hwr]
    calc ‖Ad wc (Ad T X)‖ ≤ Real.exp (3 * ε) * ‖Ad T X‖ := (hAdc _).1
      _ ≤ Real.exp (3 * ε) * (2 * ‖X‖) := mul_le_mul_of_nonneg_left (hT X).1 hE.le
      _ = 2 * Real.exp (3 * ε) * ‖X‖ := by ring
  · rw [mul_inv_rev, mul_inv_rev, ← mul_assoc, Ad_mul, Ad_mul]
    calc ‖Ad T⁻¹ (Ad wc⁻¹ (Ad wr⁻¹ X))‖ ≤ 2 * ‖Ad wc⁻¹ (Ad wr⁻¹ X)‖ := (hT _).2
      _ ≤ 2 * (Real.exp (3 * ε) * ‖Ad wr⁻¹ X‖) := by gcongr; exact (hAdc _).2
      _ = 2 * Real.exp (3 * ε) * ‖X‖ := by
        rw [GaugeGroup.opNorm_Ad (G.carrier.inv_mem hwr)]; ring

open Classical in
/-- **`lem:covariant-gauge`(i).** -/
theorem cube_theta_i (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (R₀ : SeqDom)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ c₁₁ : ℝ, 0 < c₁₁ → c₁₁ ≤ c₀ →
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ (n : ℕ) (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {α₀ α₁ : ℝ},
      0 ≤ α₀ → 0 ≤ α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ c₁₁ →
    ∀ {xb : Site (SequenceAverages.N0 S)} (g : CubeGauge Q n hn k α₀ α₁ xb) (C₁₇ : ℝ),
      0 ≤ C₁₇ → C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) ≤ 1 / 2 →
      (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' →
        ∃ wr wc : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, wr x ∈ G.carrier) ∧
          ∀ x ∈ fineSet S (cube0 S n k), g.w q U A' x = wr x * wc x ∧
            ‖((wc x : Matˣ) : Mat) - 1‖ ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁))) →
      (∀ (U : SupportedConfig S (fineSet S (cube0 S n k)) N) (J A' : XBonds S (cube0 S n k) → Mat),
        CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ (cubeMkPair n k A' U J) U A' → ∀ x,
          DifferentiableAt ℂ (fun A'' => ((cubeTheta g (cubeMkPair n k A'' U J) U A'' x : Matˣ) : Mat)) A') ∧
      (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' → (∀ b, A' b ∈ G.lie) →
        ∀ x, cubeTheta g q U A' x ∈ G.carrier) ∧
      (∀ q U A', CubePairRep Q (n + 1) hn (cube0 S n k) α₀ α₁ q U A' → ∀ x ∈ fineSet S (cube0 S n k), ∀ X : Mat,
        ‖Ad (cubeTheta g q U A' x) X‖ ≤ 2 * Real.exp (3 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)))) * ‖X‖ ∧
        ‖Ad (cubeTheta g q U A' x)⁻¹ X‖ ≤ 2 * Real.exp (3 * (C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)))) * ‖X‖) := by
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cA, hcA, hWA⟩ := supported_W_analyticAt G hG hGc (hS R₀) hh
  obtain ⟨cR, hcR, hWR⟩ := supported_W_real G hG hGc (hS R₀) hh
  obtain ⟨cB, hcB, hWB⟩ := supported_W_bound G hG hGc (hS R₀) hh
  have hc : 0 < min cA (min cR cB) := lt_min hcA (lt_min hcR hcB)
  obtain ⟨c₀, hc₀, hSet⟩ := cube_move_setup G hG R₀ P₀ hP₀ hc
  refine ⟨c₀, hc₀, ?_⟩
  intro c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k α₀ α₁ hα₀ hα₁ hsm xb g C₁₇ hC hCε hfac
  have hmA : min cA (min cR cB) ≤ cA := min_le_left _ _
  have hmR : min cA (min cR cB) ≤ cR := (min_le_right _ _).trans (min_le_left _ _)
  have hmB : min cA (min cR cB) ≤ cB := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨fun U J A' hq x => ?_, fun q U A' hq hreal x => ?_, fun q U A' hq x hx X => ?_⟩
  · -- holomorphy: `w` by `CubeGauge.holo`, `T_𝐔` as the transport of the move on `T_□`
    obtain ⟨hcol, hRM, hTh, hmT, hUG, ρ, hρ0, h1, h2, -, hPl, hAT, -⟩ :=
      hSet c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm _ U A' hq
    obtain ⟨O, hO, hmem, hwO, -⟩ := g.holo U J
    have hw : DifferentiableAt ℂ (fun A'' => ((g.w (cubeMkPair n k A'' U J) U A'' x : Matˣ) : Mat)) A' :=
      (hwO x).differentiableAt (hO.mem_nhds (hmem A' hq))
    have hAn := hWA (cubeT S Q n hn k) hTh hmT _ hcol hRM _ hUG (formT S Q n hn k A')
      (formT_mem Q n hn k hq.form_mem) α₀ ρ hα₀ hρ0 (h1.trans hmA) (h2.trans hmA) hPl hAT x
    have hform : DifferentiableAt ℂ (fun A'' : XBonds S (cube0 S n k) → Mat => formT S Q n hn k A'') A' := by
      unfold formT; fun_prop
    have hTe : (fun A'' => ((blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k))
        (pairConfig S (cubeMkPair n k A'' U J)) x : Matˣ) : Mat)) =
        (fun B => ((blockChainTransport (cubeT S Q n hn k) (supportedConfigValue (cubeT S Q n hn k)
          (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
          (supportMove (restrictSupport (cubeT S Q n hn k) (SeqDom.ef (cubeT S Q n hn k) ⁻¹' cube0 S n k)
            (supportedConfigValue S (fineSet S (cube0 S n k)) U)) B)) x : Matˣ) : Mat)) ∘
          (fun A'' => formT S Q n hn k A'') := by
      funext A''
      simp only [Function.comp_apply]
      rw [← restrict_pair_eq_move Q n hn k U J A'', cube_transport_restrict]
    have hT : DifferentiableAt ℂ (fun A'' => ((blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le
        (cube0 S n k)) (pairConfig S (cubeMkPair n k A'' U J)) x : Matˣ) : Mat)) A' := by
      rw [hTe]
      exact hAn.differentiableAt.comp A' hform
    have e : (fun A'' => ((cubeTheta g (cubeMkPair n k A'' U J) U A'' x : Matˣ) : Mat)) =
        fun A'' => ((g.w (cubeMkPair n k A'' U J) U A'' x : Matˣ) : Mat) *
          ((blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k))
            (pairConfig S (cubeMkPair n k A'' U J)) x : Matˣ) : Mat) := by
      funext A''
      exact Units.val_mul _ _
    rw [e]
    exact hw.mul hT
  · -- values in `G`
    obtain ⟨hcol, hRM, hTh, hmT, hUG, ρ, hρ0, h1, h2, -, hPl, hAT, hpair⟩ :=
      hSet c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm q U A' hq
    have hTR := hWR (cubeT S Q n hn k) hTh hmT _ hcol hRM _ hUG (formT S Q n hn k A')
      (formT_mem Q n hn k hq.form_mem) α₀ ρ hα₀ hρ0 (h1.trans hmR) (h2.trans hmR) hPl hAT
      (formT_mem Q n hn k hreal) x
    rw [← hpair, cube_transport_restrict] at hTR
    exact G.carrier.mul_mem ((g.real q U A' hq hreal).1 x) hTR
  · -- the bound of `Ad_Θ^{±1}`
    obtain ⟨hcol, hRM, hTh, hmT, hUG, ρ, hρ0, h1, h2, -, hPl, hAT, hpair⟩ :=
      hSet c₁₁ hc₁₁ hc₁₁₀ S Q hSL hSame hϱ hM n hn k hα₀ hα₁ hsm q U A' hq
    have hTB : ∀ Z : Mat,
        ‖Ad (blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (pairConfig S q) x) Z‖ ≤
          2 * ‖Z‖ ∧
        ‖Ad (blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k))
          (pairConfig S q) x)⁻¹ Z‖ ≤ 2 * ‖Z‖ := fun Z => by
      have h := hWB (cubeT S Q n hn k) hTh hmT _ hcol hRM _ hUG (formT S Q n hn k A')
        (formT_mem Q n hn k hq.form_mem) α₀ ρ hα₀ hρ0 (h1.trans hmB) (h2.trans hmB) hPl hAT x Z
      rw [← hpair, cube_transport_restrict] at h
      exact h
    obtain ⟨wr, wc, hwr, hwx⟩ := hfac q U A' hq
    obtain ⟨hwe, hwc⟩ := hwx x hx
    have hε0 : 0 ≤ C₁₇ * ((S.L : ℝ) ^ S.mM * (α₀ + α₁)) := by positivity
    have hΘ : cubeTheta g q U A' x = wr x * wc x *
        blockChainTransport (derivedSeq S hG Q.P Q.mc (n + 1) hn Q.mc_le (cube0 S n k)) (pairConfig S q) x := by
      show g.w q U A' x * _ = _
      rw [hwe]
    rw [hΘ]
    exact ad_factor_bound G (hwr x) hε0 hCε hwc hTB X

end RetainedSmallField
end CoreLean

end
