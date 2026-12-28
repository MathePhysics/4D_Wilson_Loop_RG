module

public import CoreLean.LPV3a
public import CoreLean.LP5j
public import CoreLean.LP5k
public import CoreLean.LP5n

@[expose] public section

/-! # `lem:layer-pair`(v), LP5o: the facts of one pair `(U, A')` in the setting

For a gauge field `U` and a form `A'` with the hypotheses of `lem:layer-pair` and `𝐔 = e^{ia₀A'}U`, for `M(α₀ + α₁)`
small (in terms of a given number `c_ax`):
* every chart at `(U, 𝐔)` has `−i log w_B ∈ 𝔤^c` (`chart_log_lieC`, with `U₀` regular at `B₃ε₁⁺` by the orbit of its
  data, `chart_U0_regular`), `w_B ∈ G^c` (`lem:support-moved-minimiser`), and `w_B ∈ G` when `A'` has its values in `𝔤`
  (the deviation is then real: `supported_data_real`, `supportDeviation_mem_lie`);
* there is the wide chart, with `ε₁⁺ = 2L²α₀ + 16(K + 1)Lα₁`, `‖B‖_∞ ≤ KLα₁`, `B ∈ 𝔤^c`, and orbits of the moved data
  `e^{iB''}V₀` at real `B''` with `‖B''‖_∞ ≤ ε₁⁺`, whose constant `α` has `L²α ≤ c_ax`.
* `layerPair_v_pair`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  LatticeKappa WalkFamilies

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The facts of one pair** (see the module documentation). -/
theorem layerPair_v_pair (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {cax : ℝ} (hcax : 0 < cax) :
    ∃ cA K : ℝ, 0 < cA ∧ 0 ≤ K ∧ ∀ (S : SeqDom) (n : ℕ) (Q : PairSetting hG S), S.L = R₀.L →
      Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb → (hn : n < S.k) → (h27 : 27 ≤ S.R) → (hmc : Q.mc ≤ S.mM) →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM →
    ∀ Y : Set (Tor (ellT S.L S.mT)), IsCubeUnion S (gridSide S (S.L ^ S.mM) n) Y →
  ∀ Ys : Set (Tor (ellT S.L S.mT)), LayerSupport S Y Ys →
    let SY := localisedSeq S Q.P.m₁ Q.mc (n + 1) Y hn hmc h27
    let TY := retainedBaseReblock SY Q.P.m₁ Q.m₁_le (retained_base_cells (S := SY) Q.m₁_le)
    let Yf := SeqDom.ef TY ⁻¹' Ys
    ∀ α₀ α₁ : ℝ, 0 < α₀ → 0 < α₁ → (S.L : ℝ) ^ S.mM * (α₀ + α₁) ≤ cA →
    ∀ (U : SupportedConfig TY Yf N) (A' : supportBondSet TY Yf → Mat),
      (∀ b, U b ∈ G.carrier) → (∀ b, A' b ∈ G.lieC) →
      (∀ i ≤ n + 1, ∀ μ ν x, μ ≠ ν → PlaqIn (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) μ ν x →
        hs ((plaq (supportedConfigValue TY Yf U) μ ν x : Mat) - 1) ≤ α₀ * (a0 S / sp S.L S.k i) ^ 2) →
      (∀ i ≤ n + 1, ∀ b : supportBondSet TY Yf, b.val ∈ supportBondSet TY (SeqDom.ef TY ⁻¹' (Ys ∩ S.Ω i)) →
        sp S.L S.k i * ‖A' b‖ ≤ α₁) →
      (∀ d : SupportChart hG SY Q.P Q.m₁_le Ys U (supportMove U A'),
        (∀ x, (-Complex.I) • LogM ((d.wB x : Matˣ) : Mat) ∈ G.lieC) ∧ (∀ x, d.wB x ∈ G.complexified) ∧
        ((∀ b, A' b ∈ G.lie) → ∀ x, d.wB x ∈ G.carrier)) ∧
      ∃ dw : SupportChart hG SY Q.P Q.m₁_le Ys U (supportMove U A'),
        dw.ε₁ = 2 * ((S.L : ℝ) ^ 2 * α₀) + 16 * (K + 1) * ((S.L : ℝ) * α₁) ∧
        ‖supportDeviation hG SY Q.P Q.m₁_le Ys U (supportMove U A')‖ ≤ K * ((S.L : ℝ) * α₁) ∧
        (∀ c, supportDeviation hG SY Q.P Q.m₁_le Ys U (supportMove U A') c ∈ G.lieC) ∧
        ∀ B : LBond TY → Mat, ‖B‖ ≤ dw.ε₁ → (∀ c, B c ∈ G.lie) → ∃ α : ℝ, 0 ≤ α ∧
          ((TY.L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧ RetainedSupportedMinimalOrbitAt hG TY Yf
            (retainedBackgroundMovedData (supportData hG SY Q.P Q.m₁_le Ys U) B) Q.P.aV0 α := by
  classical
  have hh : 1 ≤ hS R₀ := by
    change 1 ≤ (R₀.L - 1) / 2
    have := R₀.three_le_L; omega
  obtain ⟨cdlW, K, hcdlW, hK, hW⟩ := layerPair_chart_wide G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨cL, hcL, hDevL⟩ := vi_dev_lieC G hG hGc R₀
  obtain ⟨rMD, CMD, hrMD, hCMD, hMD⟩ := retained_background_moved_supported_regular G hGc R₀.L
  obtain ⟨rLam, CLam, rG, hrLam, hCLam, hrG, hLam⟩ := chart_log_lieC G hGc (hS R₀) hh
  obtain ⟨rdev, hrdev, hDevLie⟩ := supportDeviation_mem_lie G hGc
  obtain ⟨creal, hcreal, hDataReal⟩ := supported_data_real G hG hGc (hS R₀) hh
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  have hP₀' := hP₀
  obtain ⟨-, -, -, -, haV1, hB₃, -⟩ := hP₀'
  set L : ℝ := (R₀.L : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := by rw [hLdef]; exact_mod_cast R₀.Lpos
  have hKp1 : (1 : ℝ) ≤ K + 1 := by linarith
  set Ew : ℝ := 2 + 16 * (K + 1) with hEwdef
  have hEw : 0 < Ew := by positivity
  have hB₃0 : 0 < P₀.B₃ := by linarith
  have hCmm : 0 ≤ P₀.Cmm := P₀.B₆_nonneg.trans P₀.B₆_le
  set Cm : ℝ := P₀.Cmm + 1 with hCm
  have hCm0 : 0 < Cm := by positivity
  -- the constant
  set cA : ℝ := min (min (min cdlW cL) (min (rMD / Ew) (P₀.aV1 / (CMD * Ew))))
    (min (min (cax / (L ^ 2 * P₀.B₃ * CMD * Ew)) (2 * rLam / (L ^ 2 * P₀.B₃ * Ew)))
      (min (min (rLam / (4 * L * Cm * (K + 1))) (min (1 / 2) rG / (2 * CLam * L * Cm * (K + 1))))
        (min (rdev / (K + 1)) creal))) with hcAdef
  have hCMD0 : 0 < CMD := by linarith
  have hcA : 0 < cA := by
    refine lt_min (lt_min (lt_min hcdlW hcL) (lt_min (by positivity) (by positivity)))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (lt_min (by positivity) ?_) (lt_min (by positivity)
        hcreal)))
    exact div_pos (lt_min (by norm_num) hrG) (by positivity)
  refine ⟨cA, K, hcA, hK, ?_⟩
  intro S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs SY TY Yf α₀ α₁ hα₀ hα₁ hsmall U A' hUG hA'l hPl hA'b
  have e_R₂ : Q.P.R₂ = P₀.R₂ := hSame.2.2.1
  have e_aV1 : Q.P.aV1 = P₀.aV1 := hSame.2.2.2.2.1
  have e_B₃ : Q.P.B₃ = P₀.B₃ := hSame.2.2.2.2.2.1
  have e_Cmm : Q.P.Cmm = P₀.Cmm := hSame.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨hcol, hRM, hTh, hWideT, hmM2, -, -, -, -, -, hOrbC⟩ :=
    setting_facts G hG R₀ P₀ hP₀ S n Q hSL hSame hϱ hn h27 hmc hM Y Ys hY hYs
  have hSLr : (S.L : ℝ) = L := by rw [hLdef]; exact_mod_cast hSL
  have hTL : ((TY.L : ℕ) : ℝ) = L := hSLr
  have hL1' : (1 : ℝ) ≤ S.L := by rw [hSLr]; exact hL1
  obtain ⟨hα₀c, hα₁c⟩ := chart_small hL1' hmM2 hα₀.le hα₁.le hsmall
  -- the bounds of `c_A`
  have k1 : cA ≤ cdlW := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k2 : cA ≤ cL := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k3 : cA ≤ rMD / Ew := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have k4 : cA ≤ P₀.aV1 / (CMD * Ew) := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have k5 : cA ≤ cax / (L ^ 2 * P₀.B₃ * CMD * Ew) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have k6 : cA ≤ 2 * rLam / (L ^ 2 * P₀.B₃ * Ew) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have k7 : cA ≤ rLam / (4 * L * Cm * (K + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have k8 : cA ≤ min (1 / 2) rG / (2 * CLam * L * Cm * (K + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have k9 : cA ≤ rdev / (K + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have k10 : cA ≤ creal :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  -- the wide chart
  obtain ⟨⟨dw, hdw⟩, hBn, -⟩ := hW S n Q hSL hSame hϱ hn h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ (hsmall.trans k1) U A'
    hUG hPl hA'b
  have hR₂2 : 2 ≤ Q.P.R₂ := by
    rw [e_R₂]
    obtain ⟨-, -, h, -⟩ := hP₀
    exact le_trans (by norm_num) (le_trans (Nat.le_add_left 6 _) h)
  have hBl := hDevL S n Q hSL hR₂2 hϱ hn h27 hmc hM Y hY Ys hYs α₀ α₁ hα₀ hα₁ (hsmall.trans k2) U A' hUG hA'l hPl hA'b
  have hεw0 : 0 ≤ dw.ε₁ := dw.nonneg
  have hεwE : dw.ε₁ ≤ Ew * cA := by
    rw [hdw]
    have h1 : 2 * ((S.L : ℝ) ^ 2 * α₀) ≤ 2 * cA := by linarith
    have h2 : 16 * (K + 1) * ((S.L : ℝ) * α₁) ≤ 16 * (K + 1) * cA :=
      mul_le_mul_of_nonneg_left hα₁c (by positivity)
    rw [hEwdef]
    linarith
  have hεrMD : dw.ε₁ ≤ rMD := by
    have := mul_le_mul_of_nonneg_left k3 hEw.le
    rw [mul_div_cancel₀ _ hEw.ne'] at this
    linarith
  have hCMDa : CMD * dw.ε₁ ≤ Q.P.aV1 := by
    rw [e_aV1]
    have h1 : CMD * dw.ε₁ ≤ CMD * (Ew * cA) := mul_le_mul_of_nonneg_left hεwE hCMD0.le
    have h2 : CMD * (Ew * cA) ≤ CMD * (Ew * (P₀.aV1 / (CMD * Ew))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k4 hEw.le) hCMD0.le
    have h3 : CMD * (Ew * (P₀.aV1 / (CMD * Ew))) = P₀.aV1 := by field_simp
    linarith
  have hεaV1 : dw.ε₁ ≤ Q.P.aV1 := by
    have : dw.ε₁ ≤ CMD * dw.ε₁ := le_mul_of_one_le_left hεw0 (by linarith)
    linarith
  have hcaxε : ((TY.L : ℕ) : ℝ) ^ 2 * (Q.P.B₃ * (CMD * dw.ε₁)) ≤ cax := by
    rw [hTL, e_B₃]
    have hB : 0 ≤ L ^ 2 * P₀.B₃ * CMD := by positivity
    calc L ^ 2 * (P₀.B₃ * (CMD * dw.ε₁)) = (L ^ 2 * P₀.B₃ * CMD) * dw.ε₁ := by ring
      _ ≤ (L ^ 2 * P₀.B₃ * CMD) * (Ew * cA) := mul_le_mul_of_nonneg_left hεwE hB
      _ ≤ (L ^ 2 * P₀.B₃ * CMD) * (Ew * (cax / (L ^ 2 * P₀.B₃ * CMD * Ew))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k5 hEw.le) hB
      _ = cax := by field_simp
  have hU0α : ((TY.L : ℕ) : ℝ) ^ 2 * (Q.P.B₃ * dw.ε₁) ≤ 2 * rLam := by
    rw [hTL, e_B₃]
    have hB : 0 ≤ L ^ 2 * P₀.B₃ := by positivity
    calc L ^ 2 * (P₀.B₃ * dw.ε₁) = (L ^ 2 * P₀.B₃) * dw.ε₁ := by ring
      _ ≤ (L ^ 2 * P₀.B₃) * (Ew * cA) := mul_le_mul_of_nonneg_left hεwE hB
      _ ≤ (L ^ 2 * P₀.B₃) * (Ew * (2 * rLam / (L ^ 2 * P₀.B₃ * Ew))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left k6 hEw.le) hB
      _ = 2 * rLam := by field_simp
  -- the orbit of the data
  have hOrbV₀ := hOrbC (supportData hG SY Q.P Q.m₁_le Ys U) dw.ε₁ hεw0 hεaV1 dw.data_mem dw.data
  have hB₃Q : 0 ≤ Q.P.B₃ := by rw [e_B₃]; exact hB₃0.le
  refine ⟨fun d => ⟨?_, ?_, ?_⟩, dw, hdw, hBn, hBl, ?_⟩
  · -- `−i log w_B ∈ 𝔤^c`
    have hreg := chart_U0_regular hComplex d hOrbV₀
    have hSL0 : (0 : ℝ) < S.L := by linarith
    have hLa : (0 : ℝ) < (S.L : ℝ) * α₁ := mul_pos hSL0 hα₁
    set ρ₂ : ℝ := 2 * ((K + 1) * ((S.L : ℝ) * α₁)) with hρ₂
    have hρ₂0 : 0 < ρ₂ := by rw [hρ₂]; positivity
    have hBρ₂ : ‖supportDeviation hG SY Q.P Q.m₁_le Ys U (supportMove U A')‖ < ρ₂ := by
      have hKx := mul_nonneg hK hLa.le
      rw [hρ₂]
      linarith only [hBn, hKx, hLa]
    have hsmallρ : ρ₂ ≤ 2 * ((K + 1) * cA) := by
      rw [hρ₂]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hα₁c (by linarith)) (by norm_num)
    set ρ₀ := min (Q.P.C_d * d.ε₁) ρ₂ with hρ₀
    have hρ₀0 : 0 < ρ₀ := lt_min (lt_of_le_of_lt (norm_nonneg _) d.small) hρ₂0
    have hLC : ((TY.L : ℕ) : ℝ) * (Q.P.Cmm * ρ₀) ≤ L * Cm * (2 * ((K + 1) * cA)) := by
      rw [hTL, e_Cmm]
      have h1 : P₀.Cmm * ρ₀ ≤ Cm * ρ₀ := mul_le_mul_of_nonneg_right (by rw [hCm]; linarith) hρ₀0.le
      have h2 : Cm * ρ₀ ≤ Cm * (2 * ((K + 1) * cA)) :=
        mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hsmallρ) hCm0.le
      calc L * (P₀.Cmm * ρ₀) ≤ L * (Cm * (2 * ((K + 1) * cA))) :=
            mul_le_mul_of_nonneg_left (h1.trans h2) (by linarith)
        _ = L * Cm * (2 * ((K + 1) * cA)) := by ring
    have hLC1 : L * Cm * (2 * ((K + 1) * cA)) ≤ rLam / 2 := by
      have := mul_le_mul_of_nonneg_left k7 (by positivity : (0 : ℝ) ≤ 4 * L * Cm * (K + 1))
      rw [mul_div_cancel₀ _ (by positivity : (4 * L * Cm * (K + 1)) ≠ 0)] at this
      linarith only [this]
    have hLC2 : CLam * (L * Cm * (2 * ((K + 1) * cA))) ≤ min (1 / 2) rG := by
      have := mul_le_mul_of_nonneg_left k8 (by positivity : (0 : ℝ) ≤ 2 * CLam * L * Cm * (K + 1))
      rw [mul_div_cancel₀ _ (by positivity : (2 * CLam * L * Cm * (K + 1)) ≠ 0)] at this
      linarith only [this]
    exact hLam d hTh hcol hRM (mul_nonneg hB₃Q hεw0) hU0α hreg ρ₀ hρ₀0 (min_le_left _ _) (hLC.trans hLC1)
      ((mul_le_mul_of_nonneg_left hLC hCLam.le).trans hLC2) hBl (lt_min d.small hBρ₂)
  · -- `w_B ∈ G^c`
    intro x
    obtain ⟨-, -, hAll⟩ := d.move
    exact ((hAll _ d.small hBl).2.2.1 x).2
  · -- `w_B ∈ G` for real `A'`
    intro hreal x
    obtain ⟨hPlT, hAT⟩ := layerPair_hyps S n Q hn h27 hmc Y Ys U A' α₀ α₁ hPl hA'b
    have hmT : 2 ≤ TY.mT := by change 2 ≤ S.mT; exact hmM2.trans S.mM_le
    have hTL' : ((TY.L : ℕ) : ℝ) = S.L := rfl
    have hVG := hDataReal TY hTh hmT Yf hcol hRM U hUG A' hA'l α₀ α₁ hα₀.le hα₁
      (by rw [hTL']; linarith) (by rw [hTL']; linarith) hPlT hAT hreal
    have hBr : ‖supportDeviation hG SY Q.P Q.m₁_le Ys U (supportMove U A')‖ ≤ rdev := by
      have h1 : K * ((S.L : ℝ) * α₁) ≤ (K + 1) * cA :=
        (mul_le_mul_of_nonneg_left hα₁c hK).trans (mul_le_mul_of_nonneg_right (by linarith) hcA.le)
      have h2 := mul_le_mul_of_nonneg_left k9 (by linarith : (0 : ℝ) ≤ K + 1)
      rw [mul_div_cancel₀ _ (by linarith : (K + 1 : ℝ) ≠ 0)] at h2
      linarith
    have hBlie := hDevLie d.defined hVG d.data_mem hBr
    obtain ⟨-, -, hAll⟩ := d.move
    obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hAll _ d.small hBl
    exact (hR hBlie).2.1 x
  · -- the orbits of the moved data
    intro B'' hB'' hr
    obtain ⟨hmem, hreg⟩ := hMD TY hSL hRM Ys hWideT (supportData hG SY Q.P Q.m₁_le Ys U) dw.ε₁ hεw0 hεrMD dw.data
      dw.data_mem B'' hB'' hr
    exact ⟨Q.P.B₃ * (CMD * dw.ε₁), mul_nonneg hB₃Q (mul_nonneg hCMD0.le hεw0), hcaxε,
      hOrbC _ (CMD * dw.ε₁) (mul_nonneg hCMD0.le hεw0) hCMDa hmem hreg⟩

end CoreLean.RetainedSmallField

end
