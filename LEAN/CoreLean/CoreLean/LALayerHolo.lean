module

public import CoreLean.LAConsTQFamily
public import CoreLean.LALayerH1
public import CoreLean.LALayerH3
public import CoreLean.LALayerFam

@[expose] public section

/-! BALABAN_CORE.tex, `prop:localised-action`(vi), "the holomorphy … as in (ii)": the potential of a layer pair at the step is
holomorphic along the holomorphic families of the representatives (a)–(c) with one gauge field and of the functions `A`. Near a
parameter the charts of one datum give the data of the family (`exists_layer_family`); on them the potential is holomorphic
(`VlayerDef_family_analyticAt_Y`), since the constituents are (`layer_h1`, `layer_h3`) and the walk sums keep the holomorphy
(`remainder_local`, `consTQ_family_analyticAt`).
* `cutForm_analyticAt`, `layer_chart_mem`.
* `layer_holo`. -/

set_option linter.unusedVariables false

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField Filter Topology

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀
set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC
set_option hygiene false in
local notation "Yc" => centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)
set_option hygiene false in
set_option quotPrecheck false in
local notation "Q4" => Form1 N (SequenceAverages.N0 (TT)) × Form2 N (SequenceAverages.N0 (TT)) ×
  Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))
set_option hygiene false in
local notation "wH" => trip3W (tωP O.hD F.RW F.hRW) (walkZ O.hD F.RW) (tωM O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "fH" => tKH F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "w0" => trip3W (tωG O.hD F.hRW) (walkZ O.hD F.RW) (tωY O.hD F.hRW F.hRXW)
set_option hygiene false in
local notation "f0" => tKH0 F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb
set_option hygiene false in
local notation "wT" => tωGt O.hD F.hRW F.hRXW
set_option hygiene false in
local notation "fT" => tKGt F.hme O.heM O.hD G hG F.hRW F.hRXW F.γb

set_option hygiene false in
local notation "Ux" => restrictSupport 𝒢.S (fineSet 𝒢.S Yc) U
set_option hygiene false in
local notation "Uc" => supportedConfigValue 𝒢.S (fineSet 𝒢.S Yc) (restrictSupport 𝒢.S (fineSet 𝒢.S Yc) U)

omit [NeZero N] in
/-- The form cut off outside a set is holomorphic in a parameter. -/
theorem cutForm_analyticAt (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {A' : E → Form1 N (SequenceAverages.N0 S)} {t : E} (hA : AnalyticAt ℂ A' t) :
    AnalyticAt ℂ (fun t => cutForm S Z (A' t)) t := by
  refine analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => ?_
  have h := analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hA μ) x
  by_cases hc : (μ, x) ∈ supportBondSet S (fineSet S Z)
  · exact h.congr (Eventually.of_forall fun t' => (show cutForm S Z (A' t') μ x = A' t' μ x from dite_eq_left hc).symm)
  · exact (analyticAt_const (v := (0 : Mat))).congr (Eventually.of_forall fun t' =>
      (show cutForm S Z (A' t') μ x = 0 from dite_eq_right hc).symm)

variable {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

/-- **The chart of a datum in the layers**: its field lies in `𝔤^c`, its critical configuration in `G^c`, and the transported
functions `A` are at most `3‖A‖`. -/
theorem layer_chart_mem {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
    {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
        (baseSite 𝒢.S m k.1)}
    {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ cs c : ℝ}
    (H : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
    (W : LayerNums hG hGc hconn R₀ hR₀ P₀ hP₀ 𝒢.S 𝒢.Q mw F.RW cs mm γ cΓ αp₀ αp₁ c)
    (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k)
    {Y : Set 𝒢.Tr} (hY : IsLocDomain 𝒢.S n Y) {q : PairOn (N := N) 𝒢.S Yc}
    (d : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y) q) :
    (∀ μ x, d.chart.field μ x ∈ G.lieC) ∧ ∀ μ x, d.chart.critical μ x ∈ G.complexified := by
  obtain ⟨-, hCL⟩ := LAc.choose1' (chart_lieC G hG hGc hconn R₀ P₀ hP₀) rfl
  have hr := H.radii
  have hU : Yc = Y := cubesOf_cellsOf hmn hY.isCubeUnion
  have hcu : IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) Yc := by rw [hU]; exact hY.isCubeUnion
  obtain ⟨hUG, hA'l, h3, h4⟩ := layer_hyps_vi
    (Yt := RetainedSmallField.tilde 𝒢.S (RetainedSmallField.gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) (Yc) ∩ latSupport 𝒢.S 𝒢.Wp)
    𝒢.S n 𝒢.Q hj hmc hRS (fun x (hx : x ∈ (Yc) ∩ latSupport 𝒢.S 𝒢.Wp) => ⟨Or.inl hx.1, hx.2⟩) d.hU d.ha d.hA'l d.hb
  have ht : d.t ≤ αp₀ := by linarith only [d.hsum, d.hn', d.hγ₀, W.le₀]
  have hn' : d.n' ≤ αp₁ := by linarith only [d.hsum, d.ht, d.hγ₀, W.le₁]
  have hrepc := fun b : supportBondSet (retainedBaseReblock (localisedSeq 𝒢.S 𝒢.Q.P.m₁ 𝒢.Q.mc (n + 1) Yc hj hmc hRS)
      𝒢.Q.P.m₁ 𝒢.Q.m₁_le (retained_base_cells (S := localisedSeq 𝒢.S 𝒢.Q.P.m₁ 𝒢.Q.mc (n + 1) Yc hj hmc hRS) 𝒢.Q.m₁_le))
      (SeqDom.ef (retainedBaseReblock (localisedSeq 𝒢.S 𝒢.Q.P.m₁ 𝒢.Q.mc (n + 1) Yc hj hmc hRS) 𝒢.Q.P.m₁ 𝒢.Q.m₁_le
        (retained_base_cells (S := localisedSeq 𝒢.S 𝒢.Q.P.m₁ 𝒢.Q.mc (n + 1) Yc hj hmc hRS) 𝒢.Q.m₁_le)) ⁻¹' (Yc ∩ latSupport 𝒢.S 𝒢.Wp)) =>
    ((dite_eq_left (⟨b.2.1.1, b.2.2.1⟩ : _ ∧ _) : pairConfig 𝒢.S q b.val.1 b.val.2 =
        q.1 ⟨(b.val.1, b.val.2), ⟨b.2.1.1, b.2.2.1⟩⟩).trans
      (d.hq1 ⟨(b.val.1, b.val.2), ⟨b.2.1.1, b.2.2.1⟩⟩))
  obtain ⟨h1, h2, -⟩ := hCL 𝒢.S n 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq H.ϱ_le hj hRS hmc H.M_ge Yc hcu _ (layerSupport_inter 𝒢.S 𝒢.nearP _) αp₀ αp₁ hr.pos₀ hr.pos₁ hr.smG
    _ _ _ hUG hA'l (funext hrepc)
    (fun i hi μ ν x hμν hP => (h3 i hi μ ν x hμν hP).trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _)))
    (fun i hi b hb => (h4 i hi b hb).trans hn') d.chart
  exact ⟨h1, h2⟩

local notation "Cbr" =>
  LAc.Cbr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM
local notation "Cbd" =>
  LAc.Cbd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM

/-- The conditions on a function of the size `y ≤ 3x` and on the size `3x`, from those of `StepField` at `x`. -/
theorem layer_cond {θ c₁₂ C₁₉ κp Cbc Cb η r x y : ℝ}
    (hF : StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM θ c₁₂ C₁₉ κp Cbc Cb η r x) (hC₁₉ : 0 ≤ C₁₉) (hc₁₂ : 0 < c₁₂)
    (hθ : 0 < θ) (hy0 : 0 ≤ y) (hyx : y ≤ 3 * x) :
    20 * C₁₉ * R₀.toContSeq.c1 (1 / 2) (θ / 2) * Real.exp (112 * κp) * rowF hG (hS R₀) rM Cbd y ≤ η ∧
    16 * ((1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbr) * y) ≤ a7 (hS R₀) rM ∧
    16 * (Cul (hS R₀) rM * ((1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbr) * y) ^ (2 : ℕ)) ≤ a7 (hS R₀) rM ∧
    (1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbd) * y ≤ a7 (hS R₀) rM ∧
    16 * Real.exp (112 * κp) * rowF hG (hS R₀) rM Cbd y ≤ c₁₂ ∧
    (1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbd) * (3 * x) ≤ a7 (hS R₀) rM ∧
    Real.exp (112 * κp) * rowF hG (hS R₀) rM Cbd (3 * x) ≤ c₁₂ := by
  obtain ⟨-, -, -, -, hCbr, -, hCbd, -⟩ := LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) rfl rfl rfl rfl rfl rfl rfl
  change 0 ≤ Cbr at hCbr
  change 0 ≤ Cbd at hCbd
  have hrow := rowF_mono hG (hS R₀) hrM hCbd hy0 hyx
  have hLr : 0 ≤ Lr (hS R₀) := (Lr_pos (hS R₀)).le
  have hCul : 0 ≤ Cul (hS R₀) rM := by unfold Cul; positivity
  have hbr0 : 0 ≤ 1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbr := add_nonneg zero_le_one (mul_nonneg (by positivity) hCbr)
  have hbd0 : 0 ≤ 1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * Cbd := add_nonneg zero_le_one (mul_nonneg (by positivity) hCbd)
  have hbr := mul_le_mul_of_nonneg_left hyx hbr0
  have hc1 := (CoreLean.WalkFamilies.c1_pos R₀ (α := 1 / 2) (δ := θ / 2) (by norm_num) (by positivity)).le
  refine ⟨(mul_le_mul_of_nonneg_left hrow (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₁₉) hc1)
      (Real.exp_pos _).le)).trans hF.ηB, (mul_le_mul_of_nonneg_left hbr (by norm_num)).trans hF.s1,
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hbr0 hy0) hbr 2) hCul)
      (by norm_num)).trans hF.s2, (mul_le_mul_of_nonneg_left hyx hbd0).trans hF.d1,
    (mul_le_mul_of_nonneg_left hrow (mul_nonneg (by norm_num) (Real.exp_pos _).le)).trans hF.d2, hF.d1, ?_⟩
  have h2 := hF.d2
  rw [mul_assoc] at h2
  linarith only [h2, hc₁₂]

/-- **The holomorphy of the potentials of the pairs in the layers** (see the module documentation). -/
theorem layer_holo {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ (cs' cu a₀ c₁₅ Cct' : ℝ) (Cbs : Finset ℝ), 0 < cs' ∧ 0 < cu ∧ 0 < a₀ ∧ 0 < c₁₅ ∧ 0 < Cct' ∧ (∀ C ∈ Cbs, 0 ≤ C) ∧
    ∀ (F : WalkNums) (c₁₂ C₁₉ C₁₇ : ℝ), 0 < c₁₂ → 0 ≤ C₁₉ → 0 ≤ C₁₇ → ∃ crl' c₁₁' : ℝ, 0 < crl' ∧ 0 < c₁₁' ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
      {hj : n < 𝒢.S.k} {γ B a₃ a₅ αb αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ cs c : ℝ}
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
      (_ : LayerNums hG hGc hconn R₀ hR₀ P₀ hP₀ 𝒢.S 𝒢.Q mw F.RW cs mm γ cΓ αp₀ αp₁ c),
      cs ≤ cs' → cQ ≤ cu → am ≤ a₀ → 0 < am → crl ≤ crl' → c₁₁ ≤ c₁₁' → mm ≤ 1 →
    ∀ {ρ : RefNumbers} {E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (η : ℝ), 0 < η → 6 * η ≤ c₁₅ * mm →
      LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM * η ≤ 1 / 2 →
      Cct' * (3 * η) ≤ 1 / 2 →
    ∀ ρ₁ Cbc : ℝ, 0 < ρ₁ → (∀ x, 0 ≤ x → x ≤ ρ₁ → ∀ C ∈ Cbs,
        StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (F.δ / 4) c₁₂ C₁₉ (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc C η
          (crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ)))) x) →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (Y : Set 𝒢.Tr), IsLocDomain 𝒢.S n Y →
    ∀ t n' γ₀' : ℝ, 0 < t → 0 < n' → 0 < γ₀' → t + n' + γ₀' ≤ c →
    ∀ (m : ℕ) (Ω : Set (Fin m → ℂ)), IsOpen Ω → ∀ (U : SupportedConfig 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) N)
      (q' : (Fin m → ℂ) → PairOn (N := N) 𝒢.S (tilde 𝒢.S 𝒢.side Y)) (A' : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S))
      (K : (Fin m → ℂ) → Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : (Fin m → ℂ) → Form0 N (SequenceAverages.N0 𝒢.S))
      (p : (Fin m → ℂ) → Form1 N (SequenceAverages.N0 𝒢.S)) (A : (Fin m → ℂ) → 𝒢.Fld),
      AnalyticOnNhd ℂ A' Ω → AnalyticOnNhd ℂ K Ω → AnalyticOnNhd ℂ ψ Ω → AnalyticOnNhd ℂ p Ω → AnalyticOnNhd ℂ A Ω →
      (∀ z ∈ Ω, 𝒞.args Y (tilde 𝒢.S 𝒢.side Y) (q' z) U) →
      (∀ z ∈ Ω, 𝒢.LayerRep Y t n' γ₀' (q' z) U (A' z) (K z) (ψ z) (p z) ∧
        (∀ μ x, A z μ x ∈ G.lieC) ∧ 6 * (𝒞.g * ‖A z‖) < ρ₁) →
      AnalyticOnNhd ℂ (fun z => (layerPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ c
        (𝒞.largs Y (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z))) Y
        (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z))).V (A z)) Ω := by
  refine Classical.byContradiction fun hcon => ?_
  obtain ⟨csa, hcsa, HC⟩ := layerChoice_of_rep G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨cdf, hcdf, HCF⟩ := exists_layer_family G hG hGc hconn R₀ hR₀ P₀ hP₀
  obtain ⟨cs₁, a₆, c₁₅, cq₁, Cb₁, hcs₁, ha₆, hc₁₅, hcq₁, hCb₁, H1⟩ :=
    layer_h1 G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM hSize hBox
  obtain ⟨c₀', a', Cct', cq₃, Cb₃, hc₀', ha', hCct', hcq₃, hCb₃, H3⟩ := layer_h3 G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  obtain ⟨cT, CbT, hcT, hCbT, HT⟩ := consTQ_family_analyticAt G hGc hN (hS R₀) h28 rM hrM
  obtain ⟨c₀q, Kq, cmq, cQq, CJ₁q, CJ₂q, CdJq, hc₀q, hcmq, -, -, -, -, -, hKq, HR⟩ :=
    remainder_local G hG hGc hconn hN (hS R₀) h28 rM hrM
  obtain ⟨-, haL, -, hcrL, -, hcdL, -⟩ := LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) rfl rfl rfl rfl rfl rfl rfl
  change 0 < LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at haL
  change 0 < LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at hcrL
  change 0 < LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at hcdL
  obtain ⟨cu, hcu0, hcu1, hcu2, hcu3, hcu4, hcu5, hcu6⟩ : ∃ cu : ℝ, 0 < cu ∧ cu ≤ cq₁ ∧ cu ≤ cq₃ ∧ cu ≤ cT ∧ cu ≤ c₀q ∧
      cu ≤ min (LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM)
        (LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) ∧
      cu ≤ 1 / 256 :=
    ⟨min (min cq₁ cq₃) (min (min cT c₀q) (min (min _ _) (1 / 256))),
      lt_min (lt_min hcq₁ hcq₃) (lt_min (lt_min hcT hc₀q) (lt_min (lt_min hcrL hcdL) (by norm_num))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨a₀, ha₀, ha1, ha2, ha3, ha4⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ a₀ ≤ a₆ ∧
      a₀ ≤ LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM ∧
      a₀ ≤ a' ∧ a₀ ≤ 1 / 88 :=
    ⟨min (min a₆ _) (min a' (1 / 88)), lt_min (lt_min ha₆ haL) (lt_min ha' (by norm_num)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  refine hcon ⟨min cs₁ (min csa cdf / 2), cu, a₀, c₁₅ / 3, Cct', {Cb₁, Cb₃, CbT}, lt_min hcs₁ (half_pos (lt_min hcsa hcdf)),
    hcu0, ha₀, by positivity, hCct', by
      intro C h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with rfl | rfl | rfl <;> assumption, ?_⟩
  clear hcon
  intro F c₁₂ C₁₉ C₁₇ hc₁₂ hC₁₉ hC₁₇
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  obtain ⟨crq, hcrqE⟩ : ∃ x, x = crl₀ Kq cmq hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 := ⟨_, rfl⟩
  have hcrq : 0 < crq := hcrqE ▸ crl₀_pos (zero_le_one.trans hKq) hcmq hG hrM R₀ hc₁₂ hC₁₉ hθ one_pos le_rfl
  have hC2 : 0 < 2 * (Cct' * (C₁₇ + 1)) := by positivity
  refine ⟨crq, min c₀' (1 / (2 * (Cct' * (C₁₇ + 1)))), hcrq, lt_min hc₀' (one_div_pos.2 hC2), ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 mw hmw' hC hj γ B a₃ a₅ αb αp₀ αp₁ ΩD hWD O gp CS δ₀ cQ crl cΓ c₁₁ cdp am
    α₀ α₁ cs c H Wl hcs hcQ ham ham0 hcrl hc₁₁ hmm1 ρ E₀ 𝒞 hE₀ η hη hη6 hηC hηC' ρ₁ Cbc hρ₁ hF hmc hRS hmn Y hY t n' γ₀' ht
    hn' hγ₀' hsum m Ω hΩ U q' A' K ψ p A hA' hK hψ hp hA hargs hall z₀ hz₀
  refine Classical.byContradiction fun hcon => ?_
  have hsz := H.sizes
  have hr := H.radii
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSN : 𝒢.Q.P.SameNumbers P₀ := 𝒢.numbers.P_eq
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hΩ2 : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty (n + 2) (by omega)
  have hL28 : 28 ≤ 𝒢.S.L := hSL ▸ hR₀
  have hκ2 : (2 : ℝ) ≤ 2 ^ (10 : ℕ) * κ :=
    H.κ_ge.trans (le_mul_of_one_le_left (by linarith only [H.κ_ge]) (by norm_num))
  have hκp0 : (0 : ℝ) < 2 ^ (10 : ℕ) * κ + 1 / 2 := by linarith only [hκ2]
  have hFu : F.ccube ≤ cu := H.ccube_le.trans hcQ
  have hF256 : F.ccube ≤ 1 / 256 := hFu.trans hcu6
  have hcE1 : F.cE ≤ 1 / 256 := F.cE_le.trans hF256
  have hmw3 : 3 ≤ mw := (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 hsz.L3w
  have hle := carrier_le_complexified G hGc hconn
  have hgn : ‖((𝒞.g : ℝ) : ℂ)‖ = 𝒞.g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos 𝒞.g_pos]
  have hgA : ∀ X : 𝒢.Fld, ‖((𝒞.g : ℝ) : ℂ) • X‖ = 𝒞.g * ‖X‖ := fun X => by rw [norm_smul, hgn]
  have hcO := fun c hc => (O.σ_c c).1 hc
  have hbO := fun b hb => (O.σ_b b).1 hb
  have hU : Yc = Y := cubesOf_cellsOf hmn hY.isCubeUnion
  have hcu : IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) Yc := by rw [hU]; exact hY.isCubeUnion
  have hYt : Y ⊆ tilde 𝒢.S 𝒢.side Y := Set.subset_union_left
  have hc1T : (TT).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) = R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) := c1_eq hSL _ _
  have hmem1 : Cb₁ ∈ ({Cb₁, Cb₃, CbT} : Finset ℝ) := by simp
  have hmem2 : Cb₃ ∈ ({Cb₁, Cb₃, CbT} : Finset ℝ) := by simp
  have hmem3 : CbT ∈ ({Cb₁, Cb₃, CbT} : Finset ℝ) := by simp
  have hmm : 0 < mm := H.min_eq ▸ lt_min H.α₀_pos H.α₁_pos
  have hcc : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (c + c) ≤ min csa cdf := by
    have h1 := Wl.sm.trans (mul_le_mul_of_nonneg_right (hcs.trans (min_le_right _ _)) hmm.le)
    have h2 := mul_le_of_le_one_right (half_pos (lt_min hcsa hcdf)).le hmm1
    linarith only [h1, h2]
  -- the data of the family near `z₀`, with the charts of one datum
  have hch := fun z (hz : z ∈ Ω) => HC 𝒢 mw hmw' hC hj H.ϱ_le H.M_ge hsz.mM1 hmc hRS hmn c (hcc.trans (min_le_left _ _)) Y hY
    ht hn' hγ₀' hsum (hall z hz).1
  obtain ⟨d₀, hd₀U, hd₀A, -, -, -⟩ := hch z₀ hz₀
  obtain ⟨Ff, Tf, hFf, hTf, hev⟩ := HCF 𝒢 mw hmw' hC hj H.ϱ_le H.M_ge hmc hRS _ hcu c Wl.pos (hcc.trans (min_le_right _ _)) d₀
  rw [hd₀A] at hFf hTf hev
  have hcutA := fun z (hz : z ∈ Ω) => cutForm_analyticAt 𝒢.S (tilde 𝒢.S 𝒢.side Y) (hA' z hz)
  obtain ⟨Vp, hVps, hVp, hz₀V⟩ := _root_.mem_nhds_iff.1
    (((hcutA z₀ hz₀).continuousAt.eventually hev).and (hΩ.mem_nhds hz₀))
  have hcf : ∀ z ∈ Vp, ∃ d : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y)
        (restrictPairTo 𝒢.S Y Yc (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z))),
      d.U = d₀.U ∧ d.A' = cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z) ∧ d.K = K z ∧ d.ψ = ψ z ∧ d.p = p z ∧
      chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc d.chart = chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc d₀.chart ∧
      chartField 𝒢.S n 𝒢.Q hj hmc hRS Yc d.chart = Ff (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z)) ∧
      chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc d.chart = Tf (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z)) := by
    intro z hz
    obtain ⟨hz1, hz2⟩ := hVps hz
    obtain ⟨d₁, e1, e2, e3, e4, e5⟩ := hch z hz2
    obtain ⟨d₂, f1, f2, f3, f4, f5, f6, f7, f8⟩ := hz1 _ d₁ (e1.trans hd₀U.symm) e2
    exact ⟨d₂, f1.trans (e1.trans hd₀U.symm), f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6, f7, f8⟩
  clear hev hch
  choose cf hcU hcA hcK hcψ hcp hcR hcF hcT using hcf
  have hchart := fun z (hz : z ∈ Vp) =>
    layer_chart_mem G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H Wl hmc hRS hmn hY (cf z hz)
  have hFl : ∀ z ∈ Vp, ∀ μ x, Ff (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z)) μ x ∈ G.lieC :=
    fun z hz => hcF z hz ▸ (hchart z hz).1
  have hUYc : ∀ z ∈ Vp, ∀ μ x, (AverageHolo.moveC (chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc d₀.chart)
      (aC (TT) • Ff (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z)))) μ x ∈ G.complexified := fun z hz => by
    have h := (hchart z hz).2
    have e : (cf z hz).chart.critical = AverageHolo.moveC (chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc d₀.chart)
        (aC (TT) • Ff (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z))) := by
      rw [← hcR z hz, ← hcF z hz]; rfl
    rw [e] at h; exact h
  obtain ⟨A₁f, hA₁f⟩ : ∃ A₁f : (Fin m → ℂ) → XBonds 𝒢.S Yc → Mat, ∀ z b, A₁f z b =
      cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z) b.val.1 b.val.2 := ⟨_, fun _ _ => rfl⟩
  have hcA' : ∀ z (hz : z ∈ Vp), ∀ b : XBonds 𝒢.S Yc, (cf z hz).A' b.val.1 b.val.2 = A₁f z b := fun z hz b => by
    rw [hcA z hz, hA₁f]
  have hmemV : ∀ z ∈ Vp, ((formValue 𝒢.S Yc (A₁f z), K z, ψ z,
      (repQuad 𝒢.S n mw hmw' hC (restrictPairTo 𝒢.S Y Yc (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z)))
        (restrictSupport 𝒢.S (fineSet 𝒢.S Yc) d₀.U) (K z) (ψ z) (p z)).p) : Q4) ∈ lieCQuadSub (S := TT) G hG := by
    intro z hz
    have hl := (cf z hz).lieCQuad hle
    have hs := (cf z hz).skew
    rw [hcU z hz, hcK z hz, hcψ z hz, hcp z hz, show (fun b : XBonds 𝒢.S Yc => (cf z hz).A' b.val.1 b.val.2) = A₁f z from
      funext (hcA' z hz)] at hl
    rw [hcK z hz] at hs
    exact mem_lieCQuadSub.2 ⟨hl, fun μ ν x => hs ν μ x⟩
  have hAn : ∀ z ∈ Vp, AnalyticAt ℂ A₁f z ∧ AnalyticAt ℂ K z ∧ AnalyticAt ℂ ψ z ∧ AnalyticAt ℂ p z := fun z hz =>
    ⟨analyticAt_pi_iff.2 fun b => (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (hcutA z (hVps hz).2) b.val.1) b.val.2).congr
      (Eventually.of_forall fun z' => (hA₁f z' b).symm), hK z (hVps hz).2, hψ z (hVps hz).2, hp z (hVps hz).2⟩
  have hadm := layer_adm G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H Wl hF256 hmc hRS hmn hY (cf z₀ hz₀V)
  rw [hcU z₀ hz₀V, hcK z₀ hz₀V, hcψ z₀ hz₀V, hcp z₀ hz₀V] at hadm
  have hTr : ∀ z ∈ Vp, ∀ X : 𝒢.Fld, (∀ μ x, X μ x ∈ G.lieC) →
      ‖transA 𝒢.S n (Tf (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z))) X‖ ≤ 3 * ‖X‖ := fun z hz X hX => by
    have h := ((layer_crit G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H Wl hF256 hmc hRS hmn hY (cf z hz)).2.2.2.2 X hX).2
    rw [hcT z hz] at h; exact h
  have hAl₀ := (hall z₀ hz₀).2.1
  have hA₀6 := (hall z₀ hz₀).2.2
  have hx0 : 0 ≤ 𝒞.g * ‖A z₀‖ := mul_nonneg 𝒞.g_pos.le (norm_nonneg _)
  -- the radii of the old terms and of the cubes
  have hα₀m : 0 < min α₀ am := lt_min H.α₀_pos ham0
  have hα₁m : 0 < min α₁ am := lt_min H.α₁_pos ham0
  have hNtm : 1 ≤ (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt * min (min α₀ am) (min α₁ am) := by
    have h0 : (0 : ℝ) < (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt := pow_pos (by exact_mod_cast 𝒢.S.Lpos) _
    have h := mul_le_mul_of_nonneg_left (𝒢.Nt_least.1 : ((𝒢.S.L : ℝ) ^ 𝒢.OD.Nt)⁻¹ ≤ mm) h0.le
    rw [mul_inv_cancel₀ h0.ne'] at h
    rw [min_min_min_comm, min_self, H.min_eq, min_eq_left H.mm_le]; exact h
  have hC1' : Cct' * (3 * η + C₁₇ * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁))) ≤ 1 := by
    have hCdl : 0 < Cdl := (LAc.choose2' (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl).2.1
    have hu : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁)) ≤ 1 / (2 * (Cct' * (C₁₇ + 1))) := by
      have h1 := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hCdl.le hr.pos₁.le) :
        2 * Cdl * (αp₀ + αp₁) ≤ 2 * Cdl * (αp₀ + αp₁) + Cdl * αp₁) (pow_nonneg (Nat.cast_nonneg 𝒢.S.L) 𝒢.S.mM)
      exact h1.trans (hr.cube₁₁.trans (hc₁₁.trans (min_le_right _ _)))
    have h2 := mul_le_mul_of_nonneg_left hu (mul_nonneg hCct'.le hC₁₇)
    have h3 : Cct' * C₁₇ * (1 / (2 * (Cct' * (C₁₇ + 1)))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ hC2 two_pos]
      linarith only [hCct']
    linarith only [h2, h3, hηC']
  -- the rows at the radius `ρ₁/2`
  have hr₂ := hF (ρ₁ / 2) (half_pos hρ₁).le (half_le_self hρ₁.le)
  have hrow : ∀ C ∈ ({Cb₁, Cb₃, CbT} : Finset ℝ), 0 ≤ C → Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) *
      rowF hG (hS R₀) rM C (ρ₁ / 2) ≤ c₁₂ := fun C hC h0 => by
    have h1 := (hr₂ C hC).b2
    have h3 := rowF_mono hG (hS R₀) hrM h0 le_rfl (half_pos hρ₁).le
    have h4 : rowF hG (hS R₀) rM C 0 = 0 := by simp [rowF]
    have h2 := mul_nonneg (Real.exp_pos (112 * (2 ^ (10 : ℕ) * κ + 1 / 2))).le (h4 ▸ h3)
    linarith only [h1, h2]
  have hstr : (1 + 2 * Lr (hS R₀) ^ (3 : ℕ) * CbT) * (ρ₁ / 2) < a7 (hS R₀) rM := by
    have h1 := (hF ρ₁ hρ₁.le le_rfl CbT hmem3).b1
    have h2 : 0 < a7 (hS R₀) rM := a7_pos hrM
    linarith only [h1, h2]
  -- the first two terms (`remainder_local`)
  have hrsB : rStarRL Kq cmq hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0 (2 ^ (10 : ℕ) * κ) =
      crq * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) := by
    unfold rStarRL; rw [crlRL_eq Kq cmq hG rM 𝒢.L_eq, hcrqE]
  have hcm := mul_le_mul_of_nonneg_right hcrl (Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))).le
  have hHol := (HR 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) hsz.w22
    (fun q => qXT_zero_sub (hFu.trans hcu4) q) (qXT_localDomains hG hcE1 F.cE_le hF256 F.RX γ F.β) O.pf
    hκp0 (by omega) hsz.RM2 hsz.RMT hθ hsz.r14 hC₁₉ hsz.M6 hsz.w66 hsz.mM1 hsz.LRM hsz.RM1 hsz.exp8 hκ2 rfl hc₁₂ one_pos
    (le_refl (0 : ℝ)) (hrsB ▸ H.γ_le.trans hcm) hmn 𝒞.g 𝒞.g_pos).1
  have hAr : ‖((𝒞.g : ℝ) : ℂ) • A z₀‖ < rStarRL Kq cmq hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0
      (2 ^ (10 : ℕ) * κ) := by
    rw [hrsB, hgA]; exact (hF _ hx0 (by linarith only [hx0, hA₀6]) _ hmem1).lt.trans_le hcm
  -- the constituents of the third kind, on a smaller neighbourhood
  have hFfz := hFf.comp_of_eq (hcutA z₀ hz₀) rfl
  obtain ⟨V', hV', h₃⟩ := H3 H Wl (hcQ.trans hcu2) (hc₁₁.trans (min_le_left _ _)) ham0 (ham.trans ha3) hF256 𝒞 hE₀ η hη hC1' hNtm
    hmc hRS hmn Y hY _ hVp cf _ (fun z => Ff (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z)))
    (fun z => Tf (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z))) hcR hcF hz₀V hFfz (hFl z₀ hz₀V) (hUYc z₀ hz₀V) (A z₀)
    (half_pos hρ₁).le (by rw [hSh]; exact (hr₂ _ hmem2).b1) (by rw [hSh]; exact hrow _ hmem2 hCb₃)
    (by rw [hc1T, hSh]; exact (hr₂ _ hmem2).ηb)
    (by
      rw [hgA]
      have h := mul_le_mul_of_nonneg_left (hTr z₀ hz₀V (A z₀) hAl₀) 𝒞.g_pos.le
      linarith only [h, hA₀6])
  obtain ⟨V₁, hV₁s, hV₁, hz₀V₁⟩ := _root_.mem_nhds_iff.1 hV'
  have hsub : ∀ z ∈ Vp ∩ V₁, z ∈ Vp := fun z hz => hz.1
  have h₁ := H1 H Wl (hcs.trans (min_le_left _ _)) (hcQ.trans hcu1) ham0 (ham.trans ha1)
    (by linarith only [ham, ha4]) hmm1 hF256 𝒞 hE₀ η hη (by linarith only [hη6]) hmc hRS hmn Y hY
    (fun z => restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z)) (hVp.inter hV₁)
    (fun z hz b => by
      have hb : b.val ∈ supportBondSet 𝒢.S (fineSet 𝒢.S (tilde 𝒢.S 𝒢.side Y)) := bond_mem_of_subset (S := 𝒢.S) hYt b
      rw [show (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z)).2 b = (q' z).2 ⟨b.val, hb⟩ from dite_eq_left hb]
      exact (hall z (hVps hz.1).2).1.second_mem _)
    (fun z hz => cf z hz.1) d₀.U A₁f K ψ p (fun z hz => hcU z hz.1) (fun z hz => hcA' z hz.1) (fun z hz => hcK z hz.1)
    (fun z hz => hcψ z hz.1) (fun z hz => hcp z hz.1)
    (fun z hz => by
      have h := PairArgs.cells (S := 𝒢.S) hU.le ((hargs z (hVps hz.1).2).restrict hYt)
      rwa [← hd₀U] at h) (fun z hz => hmemV z hz.1) ⟨hz₀V, hz₀V₁⟩ (fun z hz => hAn z hz.1) hadm
    (A z₀) (half_pos hρ₁).le (by rw [hSh]; exact (hr₂ _ hmem1).b1) (by rw [hSh]; exact hrow _ hmem1 hCb₁)
    (by rw [hc1T, hSh]; exact (hr₂ _ hmem1).ηb) (by rw [hgA]; linarith only [hx0, hA₀6])
  -- the smallness of the transported functions
  have hOA : IsOpen {X : 𝒢.Fld | 6 * (𝒞.g * ‖X‖) < ρ₁} :=
    isOpen_lt (continuous_const.mul (continuous_const.mul continuous_norm)) continuous_const
  have hcond := fun z (hz : z ∈ Vp ∩ V₁) (X : 𝒢.Fld) (hX : 6 * (𝒞.g * ‖X‖) < ρ₁) (hXl : ∀ μ x, X μ x ∈ G.lieC) => by
    exact layer_cond G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (hF (𝒞.g * ‖X‖) (mul_nonneg 𝒞.g_pos.le (norm_nonneg _))
      (by have := mul_nonneg 𝒞.g_pos.le (norm_nonneg X); linarith only [this, hX]) _ hmem1) hC₁₉ hc₁₂ hθ
      (mul_nonneg 𝒞.g_pos.le (norm_nonneg (transA 𝒢.S n (Tf (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z))) X)))
      (by
        have h := mul_le_mul_of_nonneg_left (hTr z hz.1 X hXl) 𝒞.g_pos.le
        linarith only [h])
  have key₀ := (VlayerDef_family_analyticAt_Y G hG hGc hconn hN R₀ hR₀ P₀ hP₀ (hS R₀) h28 rM hrM _ _ _ _ _ _ rfl rfl rfl rfl rfl
    rfl).2.2.2.2.2 _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    𝒢.S n mw hmw' hC hSh (αl₀ := αp₀) (αl₁ := αp₁) O.hD wH fH w0 f0 wT fT a₃ a₅ hmn O.σ.cset O.σ.bset 𝒞.g hj hsz.lev
    hsz.threeL (by omega) hcO hκp0 hc₁₂.le (fun C => O.pf _) (cellsOf 𝒢.S n hmn Y) (W := 𝒢.Wp)
    (consK12 𝒢.OD (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset)
    𝒢.Q hSL hSN H.ϱ_le H.M_ge H.βd_le 𝒢.wide hsz.M6 hRS hΩ2 (by omega) hsz.mM1 𝒢.OD
    (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ hr.cube C₁₇ hC₁₇ hr.h16 O.cc gp H.gp_w
    (fun m k => (H.gp_of m k).choose_spec.2.1) (fun m k => (H.gp_of m k).choose_spec.2.2)
    (chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc d₀.chart) hα₀m hα₁m
    ((min_le_right _ _).trans (ham.trans ha2)) ((min_le_right _ _).trans (ham.trans ha2))
    (fun j => (𝒞.cutT hE₀ j).mono (min_le_left _ _) (min_le_left _ _)) (fun _ => rfl) η hη
    (by have := hr.ct1; linarith only [this, hηC]) hNtm H.βF hC₁₉ (show 2 ≤ 𝒢.S.L by omega) hsz.R27T hθ hsz.r12
    hsz.c1nn (show 9 ≤ 𝒢.S.L by omega) F.β_pos.le
    (show 4 * 𝒢.S.L ^ n < SequenceAverages.N0 𝒢.S by have := hsz.N4; omega) hsz.N4
    hsz.RM2 hsz.RMT hbO hsz.RT2 hsz.RTw hsz.L3w (hFu.trans hcu5) hmc H.support 𝒢.nearP
    (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) H.RWM H.Mw_eq H.RW_eq Wl.ϱs
    cΓ cΓ H.cΓ_pos le_rfl H.cΓ_le F.cE_le (hF256.trans (by norm_num)) H.γ_pos F.β_pos F.β_lt hr.pos₀ hr.pos₁
    (le_min (hr.sm.trans (min_le_left _ _)) Wl.dl) hr.h6 c Wl.le₀ Wl.le₁ _ (hVp.inter hV₁) (fun z hz => cf z hz.1) d₀.U A₁f K ψ p
    (fun z => Ff (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z))) (fun z => Tf (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z)))
    (fun z hz => hcU z hz.1) (fun z hz => hcA' z hz.1) (fun z hz => hcK z hz.1) (fun z hz => hcψ z hz.1)
    (fun z hz => hcp z hz.1) (fun z hz => hcR z hz.1) (fun z hz => hcF z hz.1) (fun z hz => hcT z hz.1)
    (fun z hz => hmemV z hz.1) ⟨hz₀V, hz₀V₁⟩ (hAn z₀ hz₀V).1 (hK z₀ hz₀) (hψ z₀ hz₀) (hp z₀ hz₀) (fun z hz => hFl z hz.1)
    (fun z hz => hUYc z hz.1) hFfz (fun x => (hTf x).comp_of_eq (hcutA z₀ hz₀) rfl) Wl.z1 Wl.z2 Wl.z3 Wl.Jγ hr.smG
    (𝔔 := QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
    (seProper_tKH _ _ _ _ _ _ _ _ _) (seProper_tKH0 _ _ _ _ _ _ _ _ _) (seProper_tKGt _ _ _ _ _ _ _ _ _) hmw3
    (fun i hi hiK => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_map.1 hiK
      simp [consK3] at hi) rfl Wl.m1 Wl.lct Wl.c5 Wl.cG Wl.cγ (fun z hz => (cf z hz.1).mem_complexified hle)
    ⟨A z₀, hAl₀⟩ hOA hA₀6
    (fun z hz X hX hXl => by
      have h := hcond z hz X hX hXl
      obtain ⟨x, hx⟩ : ∃ x, x = 𝒞.g * ‖X‖ := ⟨_, rfl⟩
      obtain ⟨y, hy⟩ : ∃ y, y = 𝒞.g * ‖transA 𝒢.S n (Tf (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z))) X‖ := ⟨_, rfl⟩
      rw [← hx, ← hy] at h
      rw [show gFormNorm 𝒢.S n 𝒞.g X = x from (hgA X).trans hx.symm,
        show gFormNorm 𝒢.S n 𝒞.g (transA 𝒢.S n (Tf (cutForm 𝒢.S (tilde 𝒢.S 𝒢.side Y) (A' z))) X) = y from
          (hgA _).trans hy.symm, hc1T, hSh]
      exact h)
    (WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((TT).ef ⁻¹' Yc)) _
    (fun U₁ v W _ _ _ φ hφ hφs w₀ had A₁ hA₁ =>
      hHol U₁ v φ hφ hφs O.σ.cset O.σ.bset hcO hbO (cellsOf 𝒢.S n hmn Y) w₀ had A₁ hA₁) hadm hAr
    _ (GoodQ 𝒢.S n mw hmw' hC O.hD (RW := F.RW) hmn G F.ccube F.cE F.RX γ F.β 𝒞.g (ρ₁ / 2))
    (fldQ 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM 𝒞.g)
    (DiscQ 𝒢.S n mw hmw' hC hmn (2 ^ (10 : ℕ) * κ + 1 / 2))
    (fun C σ U₁ W _ _ _ φ hφ hφs O' hO' F' hF' w₀ A₁ hg hO'₀ =>
      HT 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) hG
        (fun q => qXT_zero_sub (hFu.trans hcu3) q) (qXT_localDomains hG hcE1 F.cE_le hF256 F.RX γ F.β) hmn C (O.pf _) hκp0
        σ U₁ 0 φ hφ hφs O.σ.cset O.σ.bset hcO 𝒞.g (by rw [hSh]; exact hstr) (by rw [hSh]; exact hrow _ hmem3 hCbT) O' hO' F'
        (fun p h1 h2 h3 t ht => hF' p ⟨h1, h2⟩ h3 t ht) w₀ A₁ hg.1 hg.2 hO'₀)
    h₁ (fun Y₀ hY₀ he i hi hiY _ σ hσ => by
      obtain ⟨OO, a1, a2, a3, a4⟩ := h₃ Y₀ hY₀ he i hi hiY σ hσ
      exact ⟨OO, a1, a2, a3, fun z hz => a4 z (hV₁s hz.2)⟩)
  have key : AnalyticAt ℂ (fun p : (Fin m → ℂ) × lieForms (n := nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) hG =>
      O.LV gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ c (cellsOf 𝒢.S n hmn Y)
        (restrictPairTo 𝒢.S Y Yc (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' p.1))) (p.2 : 𝒢.Fld)) (z₀, ⟨A z₀, hAl₀⟩) := by
    unfold StepObjs.LV layerValue
    with_unfolding_none exact key₀
  -- the functions `A` as functions with values in the forms of `𝔤^c`
  obtain ⟨PL, hPL⟩ := LinearMap.exists_leftInverse_of_injective
    (lieForms (n := nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) hG).subtype (Submodule.ker_subtype _)
  have hPL' : ∀ X : lieForms (n := nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) hG, PL (X : 𝒢.Fld) = X := fun X => LinearMap.congr_fun hPL X
  have hin : AnalyticAt ℂ (fun z => (z, LinearMap.toContinuousLinearMap PL (A z))) z₀ :=
    analyticAt_id.prod (((LinearMap.toContinuousLinearMap PL).analyticAt _).comp (hA z₀ hz₀))
  refine hcon ((AnalyticAt.comp_of_eq key hin (Prod.ext rfl (hPL' ⟨A z₀, hAl₀⟩))).congr ?_)
  filter_upwards [hVp.mem_nhds hz₀V] with z hz
  have h : ((LinearMap.toContinuousLinearMap PL (A z) : lieForms (n := nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n) hG) : 𝒢.Fld) = A z :=
    congrArg Subtype.val (hPL' ⟨A z, (hall z (hVps hz).2).2.1⟩)
  refine Eq.trans ?_ (layerPot_V O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ c _ Y _ (A z)).symm
  exact congrArg (fun X : 𝒢.Fld => O.LV gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ c (cellsOf 𝒢.S n hmn Y)
    (restrictPairTo 𝒢.S Y Yc (restrictPairTo 𝒢.S (tilde 𝒢.S 𝒢.side Y) Y (q' z))) X) h

end RetainedUnit
end CoreLean
