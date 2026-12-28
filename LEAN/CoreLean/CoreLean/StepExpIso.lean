module

public import CoreLean.LAStepChart
public import CoreLean.StepOldInv
public import CoreLean.StepPairMin
public import CoreLean.StepFullSeq
public import CoreLean.StepPartsReal
public import CoreLean.StepMinIso
public import CoreLean.StepOldSum

@[expose] public section

/-! # The exponent of the fluctuation integral under the isometries

BALABAN_CORE.tex, proof of `thm:small-field-step`(i), "The covariance". Let `U` be the background of a step on the torus
(`Ω_1 = ⋯ = Ω_{n+1} = 𝕋`), critical, with the averages `e^{iB}` on `T^{(n+1)}`, and let `r` be an isometry of the torus which maps
`T^{(n+1)}` onto itself. For a fluctuation field `X` with values in `𝔤` on `𝖻^*(𝒪)`, small, there is a minimal configuration
`U_n` for `X` such that `rU_n` is minimal for `rX` at the background `rU`, and the terms of the exponent agree
(`exponent_iso`): the gauge-fixing function, the Jacobians `J_c`, the determinants of the exponential map, and the
differences of the old terms. (The action is invariant by `action_config`.) These terms are real, the differences of the old
terms if the families have real sums (`RealSums`): the first step of part (iv), "Reality". -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField
namespace SignedPerm

open Lattices SeqDom SequenceAverages SequenceIndex LatticePaths RetainedVariational RetainedGauge WalkLocal
  MultiscaleAverages RetainedUnit AverageHolo RelativeAverage

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The exponent of the fluctuation integral is invariant** (see the module documentation). -/
theorem exponent_iso (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {aV0 aV1 B₃ εBF : ℝ} (hB₃1 : 1 ≤ B₃) (hData : StepDataExist hG R₀.L aV0 aV1 B₃ εBF) {rM : ℝ} (hrM : 0 < rM)
    (hrMG : ∃ r, G.IsLogRadius r ∧ rM ≤ r / (16 * Lr (hS R₀))) :
    ∃ (m R : ℕ) (a₆ c₀ a : ℝ), 0 < a₆ ∧ 0 < c₀ ∧ 0 < a ∧ ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
      m ≤ S.mM → R ≤ S.L ^ (S.mM - m) → 10 * S.L ^ S.mM < S.L ^ S.mT →
    ∀ {n : ℕ} (hn : n + 1 ≤ S.k), (∀ i ≤ n + 1, S.Ω i = Set.univ) → (∀ i, n + 1 < i → S.Ω i = ∅) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → α ≤ a → RegularField S hG U α → CriticalField S hG U →
    (∀ i ≤ n + 1, ∀ μ x, averaged S U i μ x ∈ G.carrier) ∧
    (∀ (P : SignedPerm) (t : Site (SequenceAverages.N0 S)), S.ef t ∈ S.TL (n + 1) →
      ∀ σ σ' : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
      σ.Vref = averaged S U n → σ'.Vref = averaged S (P.config t U) n →
      σ.cset = Finset.univ.filter (· ∈ RetainedUnit.cO S n) → σ'.cset = Finset.univ.filter (· ∈ RetainedUnit.cO S n) →
      (∀ b, b ∈ σ.bset ↔ b ∈ RetainedUnit.bO S n) → (∀ b, b ∈ σ'.bset ↔ b ∈ RetainedUnit.bO S n) → P.SettingsIso S n t σ σ') ∧
    ∀ {α₀ α₁ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ c₀ * min α₀ α₁ → ρ ≤ a → ρ ≤ c₀ * (Q.P.C_d * cubeEps S Q) →
    ∀ B : Form1 N (nn (hS S) S.mT S.k (n + 1)), (∀ μ x, B μ x ∈ G.lie) → ‖B‖ ≤ ρ →
      (∀ μ x, averaged S U (n + 1) μ x = expU (Complex.I • B μ x)) →
    ∀ (P : SignedPerm) (t : Site (SequenceAverages.N0 S)), S.ef t ∈ S.TL (n + 1) →
    ∀ σ σ' : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
      σ.Vref = averaged S U n → σ'.Vref = averaged S (P.config t U) n →
      σ.cset = Finset.univ.filter (· ∈ RetainedUnit.cO S n) → σ'.cset = Finset.univ.filter (· ∈ RetainedUnit.cO S n) →
      (∀ b, b ∈ σ.bset ↔ b ∈ RetainedUnit.bO S n) → (∀ b, b ∈ σ'.bset ↔ b ∈ RetainedUnit.bO S n) → σ.IsReal →
    ∀ X : Form1 N (nn (hS S) S.mT S.k n), (∀ μ z, (μ, z) ∉ RetainedUnit.bStarO S n → X μ z = 0) → (∀ μ z, X μ z ∈ G.lie) →
      (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖X‖ ≤ a7 (hS S) rM → ‖Bprime σ X‖ ≤ ρ →
    ∃ Un : Config N (SequenceAverages.N0 S),
      MinimalField (oldSeq S n) hG aV0 (movedData S n U (Bprime σ X)) Un ∧
      MinimalField (oldSeq S n) hG aV0 (movedData S n (P.config t U)
        (Bprime σ' (RetainedUnit.isoForm P (levelTrans S n t) (averaged S U n) X))) (P.config t Un) ∧
      gaugeFix S n σ'.Vref (Bprime σ' (RetainedUnit.isoForm P (levelTrans S n t) (averaged S U n) X)) =
        gaugeFix S n σ.Vref (Bprime σ X) ∧
      ∑ c ∈ σ'.cset, Jc σ' hG (σ'.Cmap (RetainedUnit.isoForm P (levelTrans S n t) (averaged S U n) X)) c =
        ∑ c ∈ σ.cset, Jc σ hG (σ.Cmap X) c ∧
      ∑ b ∈ σ'.bset, Complex.log (detC hG (Bprime σ' (RetainedUnit.isoForm P (levelTrans S n t) (averaged S U n) X) b.1 b.2)) =
        ∑ b ∈ σ.bset, Complex.log (detC hG (Bprime σ X b.1 b.2)) ∧
      ((gaugeFix S n σ.Vref (Bprime σ X)).im = 0 ∧ (∑ c ∈ σ.cset, Jc σ hG (σ.Cmap X) c).im = 0 ∧
        (∑ b ∈ σ.bset, Complex.log (detC hG (Bprime σ X b.1 b.2))).im = 0) ∧
      ∀ (D : OldTermData S n), D.IsTorus → ∀ {E₀ κ : ℝ} (F : ∀ j : ℕ, OldFamily Q j α₀ α₁ E₀ κ) (β : ℕ → ℝ),
        ∑ᶠ (τ : OldTerm S) (_ : τ.Mem D), (τ.value hG D (fun j => (F j).E) β (P.config t Un) -
            τ.value hG D (fun j => (F j).E) β (P.config t U)) =
          ∑ᶠ (τ : OldTerm S) (_ : τ.Mem D), (τ.value hG D (fun j => (F j).E) β Un - τ.value hG D (fun j => (F j).E) β U) ∧
        ((∀ j, 1 ≤ j → ∀ hjn : j ≤ n, RealSums hG S Q.P.aV0 j (hjn.trans (Nat.le_of_succ_le hn)) (F j).E) →
          (∑ᶠ (τ : OldTerm S) (_ : τ.Mem D),
            (τ.value hG D (fun j => (F j).E) β Un - τ.value hG D (fun j => (F j).E) β U)).im = 0) := by
  classical
  have hB₃ : 0 < B₃ := zero_lt_one.trans_le hB₃1
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hh₀ : 1 ≤ hS R₀ := by have := SequenceAverages.L_eq R₀; have := R₀.three_le_L; omega
  obtain ⟨rG, hrG, hrMG⟩ := hrMG
  have hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ rG → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie :=
    fun W hW h => by
      obtain ⟨A, hA, -, -, h1, -⟩ := hrG.chart W hW h
      rw [h1, smul_smul, one_div_mul_cancel Complex.I_ne_zero, one_smul]
      exact hA
  obtain ⟨m, R, a₁, ha₁, hMin⟩ := step_minimal_iso hG hGc hconn R₀ hB₃1 hData
  obtain ⟨δ, hδ, hGood⟩ := goodAt_step G hG hGc (hS R₀) hh₀
  obtain ⟨a₆, c₀, ρ₀, ha₆, hc₀, hρ₀, hOld⟩ := old_sums_iso G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨aP, haP, hPM⟩ := pair_minimal_of_critical G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨rd, hrd, hdet, hdre⟩ : ∃ rd : ℝ, 0 < rd ∧ (∀ Z ∈ G.lie, ‖Z‖ < rd → detC hG (-Z) = detC hG Z) ∧
      ∀ Z ∈ G.lie, ‖Z‖ < rd → (Complex.log (detC hG Z)).im = 0 := by
    obtain ⟨r₁, hr₁, h₁⟩ := detC_neg hG hGc
    obtain ⟨r₂, hr₂, h₂⟩ := log_detC_im hG hGc
    exact ⟨min r₁ r₂, lt_min hr₁ hr₂, fun Z hZ h => h₁ Z hZ (h.trans_le (min_le_left _ _)),
      fun Z hZ h => h₂ Z hZ (h.trans_le (min_le_right _ _))⟩
  have hL1 : (1 : ℝ) ≤ R₀.L := by exact_mod_cast R₀.Lpos
  -- the constant
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (R₀.L : ℝ) ^ 5 * (B₃ * (2 * (R₀.L : ℝ) ^ 2 + 8)) := ⟨_, rfl⟩
  have hL2 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ 2 := one_le_pow₀ hL1
  have hL5 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ 5 := one_le_pow₀ hL1
  have hbr : (R₀.L : ℝ) ^ 2 + 8 ≤ B₃ * (2 * (R₀.L : ℝ) ^ 2 + 8) := by
    have h1 : 1 * (2 * (R₀.L : ℝ) ^ 2 + 8) ≤ B₃ * (2 * (R₀.L : ℝ) ^ 2 + 8) :=
      mul_le_mul_of_nonneg_right hB₃1 (by linarith only [hL2])
    linarith only [h1, hL2]
  have hbr0 : 0 < B₃ * (2 * (R₀.L : ℝ) ^ 2 + 8) := by linarith only [hbr, hL2]
  have hK2 : B₃ * (2 * (R₀.L : ℝ) ^ 2 + 8) ≤ K := by rw [hK]; exact le_mul_of_one_le_left hbr0.le hL5
  have hK0 : 0 < K := hbr0.trans_le hK2
  have hK1 : 1 ≤ K := by linarith only [hK2, hbr, hL2]
  refine ⟨m, R, a₆, c₀, min (min a₁ ρ₀) (min (rd / 2) (min (aP / K) (δ / K))), ha₆, hc₀, by positivity, ?_⟩
  intro S Q hSL hSame hϱ hM hβd hmM hRm hw n hn hΩ hΩ' U α hα hαa hU hUc
  have hle : ∀ x : ℝ, x ≤ min (min a₁ ρ₀) (min (rd / 2) (min (aP / K) (δ / K))) →
      x ≤ a₁ ∧ x ≤ ρ₀ ∧ x ≤ rd / 2 ∧ K * x ≤ aP ∧ K * x ≤ δ := fun x hx => by
    obtain ⟨h1, h2⟩ := le_min_iff.1 hx
    obtain ⟨h3, h4⟩ := le_min_iff.1 h1
    obtain ⟨h5, h6⟩ := le_min_iff.1 h2
    obtain ⟨h7, h8⟩ := le_min_iff.1 h6
    exact ⟨h3, h4, h5, (le_div_iff₀' hK0).1 h7, (le_div_iff₀' hK0).1 h8⟩
  obtain ⟨hα1, -, -, hα4, hα5⟩ := hle α hαa
  have hSh : hS S = hS R₀ := hS_eq_of_L hSL
  have hh : 1 ≤ hS S := hSh ▸ hh₀
  have hnk : n < S.k := hn
  have hnk' : n ≤ S.k := Nat.le_of_succ_le hn
  have hmT := S.one_le_mT
  have hrMG' : rM ≤ rG / (16 * Lr (hS S)) := by rw [hSh]; exact hrMG
  have hΩ2 : S.Ω (n + 2) = ∅ := hΩ' _ (by omega)
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM := by
    have h1 : 1 ≤ S.L ^ Q.mc := Nat.one_le_pow _ _ S.Lpos
    calc 2 * S.L ≤ 2 * (27 + S.L) * 1 := by omega
      _ ≤ 2 * (27 + S.L) * S.L ^ Q.mc := Nat.mul_le_mul_left _ h1
      _ ≤ S.L ^ S.mM := hM
      _ ≤ S.R * S.L ^ S.mM := Nat.le_mul_of_pos_left _ S.one_le_R
  -- the configurations
  obtain ⟨hAvG, hMin⟩ := hMin S hSL hmM hRm hw hn hΩ hΩ' U α hα hα1 hU
  have hI : ∀ (P : SignedPerm) (t : Site (SequenceAverages.N0 S)), S.ef t ∈ S.TL (n + 1) →
      ∀ σ σ' : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n,
      σ.Vref = averaged S U n → σ'.Vref = averaged S (P.config t U) n →
      σ.cset = Finset.univ.filter (· ∈ RetainedUnit.cO S n) → σ'.cset = Finset.univ.filter (· ∈ RetainedUnit.cO S n) →
      (∀ b, b ∈ σ.bset ↔ b ∈ RetainedUnit.bO S n) → (∀ b, b ∈ σ'.bset ↔ b ∈ RetainedUnit.bO S n) →
      P.SettingsIso S n t σ σ' := fun P t ht σ σ' hV hV' hc hc' hb hb' =>
    { hn := hnk, ht := ht
      hΩ := fun i z => by
        by_cases hi : i ≤ n + 1
        · rw [hΩ i hi]; exact iff_of_true trivial trivial
        · rw [hΩ' i (not_le.1 hi)]; exact iff_of_false (Set.notMem_empty _) (Set.notMem_empty _)
      Vref := by rw [hV', hV]; exact (hMin P t ht).1
      cset := hc, cset' := hc', bset := hb, bset' := hb'
      VG := fun μ x => by rw [hV]; exact hAvG n (Nat.le_succ n) μ x
      MG := fun c _ => by
        rw [hV, ← averaged_succ_avgM]
        exact hAvG (n + 1) le_rfl c.1 c.2
      hh := hh, rM_pos := hrM }
  refine ⟨hAvG, hI, ?_⟩
  intro α₀ α₁ hα₀ hα₁ hα₀a hα₁a ρ hρ hρ1 hρa hρ3 B hB hBn hBU P t ht σ σ' hV hV' hc hc' hb hb' hreal X hX0 hXl hXs hXρ
  obtain ⟨hr1, hr2, hr3, hr4, hr5⟩ := hle ρ hρa
  obtain ⟨-, hMin⟩ := hMin P t ht
  have I := hI P t ht σ σ' hV hV' hc hc' hb hb'
  have hB'l : ∀ μ x, Bprime σ X μ x ∈ G.lie := Bprime_mem_lie σ hh hmT hnk hG hGc hreal hLog hrM hrMG' hXs hXl le_rfl
  obtain ⟨Un, hR1, hR2, hC1, hC2, hM1, hM2⟩ := hMin (Bprime σ X) hB'l (hXρ.trans hr1)
  have h7 := a7_pos (h := hS S) hrM
  have hCn := (norm_Bprime_le σ hh hmT hnk hrM hXs X le_rfl).1
  have hX7 : ‖X‖ < a7 (hS S) rM := by
    have h1 : 0 ≤ 4 * Lr (hS S) ^ 3 * Cul (hS S) rM * ‖X‖ := by
      have := Lr_pos (hS S)
      have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
      positivity
    have h2 : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖X‖ = 2 * ‖X‖ + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM * ‖X‖ := by ring
    rw [h2] at hXs
    linarith only [h1, hXs, h7, norm_nonneg X]
  have hBp : Bprime σ' (RetainedUnit.isoForm P (levelTrans S n t) (averaged S U n) X) =
      RetainedUnit.isoForm P (levelTrans S n t) (averaged S U n) (Bprime σ X) := by
    have h := I.Bprime_config hX0 (hCn.trans (by linarith only [h7]))
    rwa [hV] at h
  have hCm : σ'.Cmap (RetainedUnit.isoForm P (levelTrans S n t) (averaged S U n) X) =
      RetainedUnit.isoForm P (levelTrans S n t) (averaged S U n) (σ.Cmap X) := by
    have h := I.Cmap_config hX0
    rwa [hV] at h
  -- the sizes of the minimal configurations
  have hReg : ∀ W : Config N (SequenceAverages.N0 S),
      RegularField (oldSeq S n) hG W (B₃ * (2 * ((S.L : ℝ) ^ 2 * α) + 8 * ‖Bprime σ X‖)) →
      RegularField (oldSeq S n) hG W aP ∧ ∃ α', 0 ≤ α' ∧ (S.L : ℝ) ^ 2 * α' ≤ δ ∧ RegularField S hG W α' := fun W hW => by
    have h1 : B₃ * (2 * ((S.L : ℝ) ^ 2 * α) + 8 * ‖Bprime σ X‖) ≤ B₃ * (2 * (R₀.L : ℝ) ^ 2 + 8) * max α ρ := by
      rw [hSL, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hB₃.le
      have h2 := mul_le_mul_of_nonneg_left (le_max_left α ρ) (zero_le_one.trans hL2)
      have h3 := hXρ.trans (le_max_right α ρ)
      linarith only [h2, h3]
    have h0 : 0 ≤ max α ρ := hα.trans (le_max_left _ _)
    have h2 : (R₀.L : ℝ) ^ 5 * (B₃ * (2 * (R₀.L : ℝ) ^ 2 + 8) * max α ρ) = K * max α ρ := by rw [hK]; ring
    have h3 : K * max α ρ ≤ aP := by
      rcases max_choice α ρ with h | h <;> rw [h]
      exacts [hα4, hr4]
    have h4 : K * max α ρ ≤ δ := by
      rcases max_choice α ρ with h | h <;> rw [h]
      exacts [hα5, hr5]
    refine ⟨regularField_mono hW (h1.trans ((mul_le_mul_of_nonneg_right hK2 h0).trans h3)), _, ?_, ?_, regular_next hn hΩ hΩ' (α := B₃ *
      (2 * (R₀.L : ℝ) ^ 2 + 8) * max α ρ) (mul_nonneg hbr0.le h0) (regularField_mono hW h1)⟩
    · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (mul_nonneg hbr0.le h0)
    · rw [← mul_assoc, ← pow_add, hSL, h2]
      exact h4
  obtain ⟨hUa, αn, hαn, hαn', hUn⟩ := hReg Un hR1
  obtain ⟨-, αr, hαr, hαr', hUr⟩ := hReg _ hR2
  have hΩn : ∀ i ≤ n, S.Ω i = Set.univ := fun i hi => hΩ i (by omega)
  have hAn : averaged S Un n = moveC (averaged S U n) (Bprime σ X) := averaged_of_moved hnk' hΩn hM1.1.2
  have hAr : averaged S (P.config t Un) n = moveC (averaged S (P.config t U) n)
      (RetainedUnit.isoForm P (levelTrans S n t) (averaged S U n) (Bprime σ X)) := averaged_of_moved hnk' hΩn hM2.1.2
  have hUL : (S.L : ℝ) ^ 2 * α ≤ δ := by
    rw [hSL]
    refine (mul_le_mul_of_nonneg_right ?_ hα).trans hα5
    linarith only [hK2, hbr]
  have hUrot : RegularField S hG (P.config t U) α := regularField_iso hComplex P hΩ hΩ' t hU
  refine ⟨Un, hM1, by rw [hBp]; exact hM2, ?_, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_⟩
  · -- the gauge-fixing function
    rw [hBp]
    have h := I.gaugeFix_config (B' := Bprime σ X) fun y hy => ?_
    · rwa [hV] at h ⊢
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hV]; exact hGood S hSh hRM hnk hΩ2 (W := Set.univ) (fun _ _ _ _ => Set.mem_univ _) U α hα hUL hU.1
        (RetainedSmallField.regularField_baseBounds S _ hα hU) y hy
    · rw [hV']; exact hGood S hSh hRM hnk hΩ2 (W := Set.univ) (fun _ _ _ _ => Set.mem_univ _) _ α hα hUL hUrot.1
        (RetainedSmallField.regularField_baseBounds S _ hα hUrot) y hy
    · rw [hV, ← hAn]; exact hGood S hSh hRM hnk hΩ2 (W := Set.univ) (fun _ _ _ _ => Set.mem_univ _) _ αn hαn hαn' hUn.1
        (RetainedSmallField.regularField_baseBounds S _ hαn hUn) y hy
    · rw [hV', hV, ← hAr]; exact hGood S hSh hRM hnk hΩ2 (W := Set.univ) (fun _ _ _ _ => Set.mem_univ _) _ αr hαr hαr' hUr.1
        (RetainedSmallField.regularField_baseBounds S _ hαr hUr) y hy
  · rw [hCm]
    have h := I.sum_Jc_config hG hGc hComplex hrG.pos hLog (B := σ.Cmap X) (hCn.trans_lt (by linarith only [h7]))
      fun μ z => G.lie_subset_lieC (Cmap_mem_lie σ hh hmT hnk hG hGc hreal hLog hrM hrMG' hXl μ z)
    rwa [hV] at h
  · rw [hBp]
    have h := I.sum_detC_config hG hComplex hdet (B' := Bprime σ X) ((hXρ.trans hr3).trans_lt (by linarith only [hrd])) hB'l
    rwa [hV] at h
  · -- the gauge-fixing function is real
    refine gaugeFix_im (G := G) (fun μ x => by rw [hV]; exact hAvG n (Nat.le_succ n) μ x) hB'l fun y hy => ⟨?_, ?_⟩
    · rw [hV]; exact hGood S hSh hRM hnk hΩ2 (W := Set.univ) (fun _ _ _ _ => Set.mem_univ _) U α hα hUL hU.1
        (RetainedSmallField.regularField_baseBounds S _ hα hU) y hy
    · rw [hV, ← hAn]; exact hGood S hSh hRM hnk hΩ2 (W := Set.univ) (fun _ _ _ _ => Set.mem_univ _) _ αn hαn hαn' hUn.1
        (RetainedSmallField.regularField_baseBounds S _ hαn hUn) y hy
  · rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun c hc₁ => Jc_im σ hh hmT hnk hG hGc hreal hLog hrM hrMG' hc₁
      (Cmap_mem_lie σ hh hmT hnk hG hGc hreal hLog hrM hrMG' hXl) hCn
  · rw [Complex.im_sum]
    exact Finset.sum_eq_zero fun b _ => hdre _ (hB'l _ _)
      (((norm_le_pi_norm (Bprime σ X b.1) b.2).trans (norm_le_pi_norm (Bprime σ X) b.1)).trans_lt
        ((hXρ.trans hr3).trans_lt (by linarith only [hrd])))
  · intro D hD E₀ κ F β
    have hfin := oldTerms_finite hnk' D
    have hsub : ∀ f g : OldTerm S → ℂ, ∑ᶠ (τ : OldTerm S) (_ : τ.Mem D), (f τ - g τ) =
        ∑ᶠ (τ : OldTerm S) (_ : τ.Mem D), f τ - ∑ᶠ (τ : OldTerm S) (_ : τ.Mem D), g τ := fun f g =>
      finsum_mem_sub_distrib f g hfin
    rw [hsub, hsub, old_sum_torus hG hnk' hD, old_sum_torus hG hnk' hD, old_sum_torus hG hnk' hD, old_sum_torus hG hnk' hD,
      P.action_config, P.action_config]
    -- the background is minimal for `𝖲_{n+1}`
    have hΩf := full_Ω hn hΩ hΩ'
    have hUdata : layerData (fullSeq S (n + 1) hn) U =
        fun c => expU (Complex.I • B c.val.2.2 (crd S (n + 1) c.val.2.1)) := by
      funext c
      obtain ⟨⟨j, y, μ⟩, hcj⟩ := c
      obtain rfl : j = n + 1 := full_scale hn ⟨⟨j, y, μ⟩, hcj⟩
      exact hBU μ (crd S (n + 1) y)
    have hαP : α ≤ aP := (le_mul_of_one_le_left hα hK1).trans hα4
    have hUm : MinimalField (fullSeq S (n + 1) hn) hG Q.P.aV0
        (fun c => expU (Complex.I • B c.val.2.2 (crd S (n + 1) c.val.2.1))) U := by
      have h := hPM S Q hSL hSame hϱ hM (Nat.succ_pos n) hn U (regular_full hG hn hΩf (regularField_mono hU hαP))
        (critical_full hG hn hΩf hUc) fun c => by rw [hUdata]; exact expU_mem_of_lie (hB _ _)
      rwa [hUdata] at h
    obtain ⟨hO1, hO2⟩ := hOld S Q hSL hSame hϱ hM hβd hn hα₀ hα₁ hα₀a hα₁a ρ hρ hρ1 hr2 hρ3
      (fun c => B c.val.2.2 (crd S (n + 1) c.val.2.1)) (fun c => hB _ _)
      (fun c => ((norm_le_pi_norm (B c.val.2.2) _).trans (norm_le_pi_norm B _)).trans hBn) U hUm P t ht
    have hO3 := fun j (hj1 : 1 ≤ j) (hjn : j ≤ n) =>
      hO2 (fun c => Bprime σ X c.val.2.2 (crd S n c.val.2.1)) (fun c => hB'l _ _)
        (fun c => ((norm_le_pi_norm (Bprime σ X c.val.2.2) _).trans (norm_le_pi_norm (Bprime σ X) _)).trans hXρ) Un
        (old_minimal_full (Q := Q) (hj1.trans hjn) hnk' hΩn
          (fun W h1 h2 h3 => hPM S Q hSL hSame hϱ hM (hj1.trans hjn) hnk' W h1 h2 h3) hUa hC1 hB'l
          (fun μ x => hAvG n (Nat.le_succ n) μ x) hAn) j hj1 hjn (F j)
    refine ⟨congrArg₂ (· - ·) (Finset.sum_congr rfl fun j hj => ?_) (Finset.sum_congr rfl fun j hj => ?_), fun hR => ?_⟩
    rotate_left 2
    · -- the differences of the old terms are real
      rw [← Finset.sum_sub_distrib, Complex.im_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
      have h1 := (hO3 j hj1 hjn).2 (hR j hj1 hjn)
      have a1 : (action Un).im = 0 := action_im_zero_of_real S G hR1.1
      have a2 : (action U).im = 0 := action_im_zero_of_real S G hU.1
      rw [Complex.sub_im] at h1
      rw [Complex.sub_im, Complex.sub_im, Complex.sub_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, a1, a2]
      linarith only [h1]
    · obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
      rw [(hO3 j hj1 hjn).1]
    · obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.1 hj
      rw [hO1 j hj1 hjn (F j)]

end SignedPerm
end RetainedSmallField
end CoreLean

end

end
