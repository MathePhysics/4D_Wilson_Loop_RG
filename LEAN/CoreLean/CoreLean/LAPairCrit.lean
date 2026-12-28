module

public import CoreLean.LAPairStep

@[expose] public section

/-! # The critical configuration of a pair of the step

BALABAN_CORE.tex, `prop:localised-action`(ii): at a representative on `Z ⊃ Y^∼` of a pair of the step, the critical
configuration `U^Y` of `lem:layer-pair` on `Y` has its current in `𝔤^c`, its quadruple is admissible on `Y^{∼−2}`
(`lem:domain-pair`), its transports along the short paths of `Y^{∼−1}` are at most `2`, its restrictions to the cubes
`□₀ ⊂ Y^{∼−2}` are representatives of the pairs of the cubes (`lem:layer-pair`(iv)), and the function `A^T` has its values
in `𝔤^c` with `‖A^T‖ ≤ 3‖A‖`.
* `pair_crit`.
* `pair_adm` : the quadruple of the representative is admissible on `Y`.
* `PV_eq` : the potential `𝐕(Y; q, A)` is the sum of its terms at the representative. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀

variable {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC
set_option hygiene false in
local notation "Yc" => centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)

/-- **The critical configuration of a pair of the step** (see the module documentation). -/
theorem pair_crit {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
    {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
        (baseSite 𝒢.S m k.1)}
    {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ : ℝ}
    (H : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
    (hFc : F.ccube ≤ 1 / 256) (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k)
    {Y Z : Set 𝒢.Tr} (hZ : 𝒢.ZCond Z) (hY : 𝒢.YIn Y Z) {q : PairOn (N := N) 𝒢.S Z}
    (c : SpaceChoice hG 𝒢.S n 𝒢.Q hj hmc hRS Yc q αp₀ αp₁) :
    (∀ μ x, current (aC (TT)) hG (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart) μ x ∈ G.lieC) ∧
    WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((TT).ef ⁻¹' tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc)
      ⟨chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart, 0, 0,
        critP (TT) hG ((TT).ef ⁻¹' Yc) (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart)⟩ ∧
    (∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
      (∀ b ∈ γ', (TT).ef b.site ∈ tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 1 Yc ∧
        (TT).ef b.plus ∈ tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 1 Yc) →
      γ'.length ≤ (TT).L ^ n → ∀ X : Mat,
        ‖Ad ((chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart).hol γ') X‖ ≤ 2 * ‖X‖) ∧
    (∀ k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S (Fin.last n)) // IsGood 𝒢.S (Fin.last n) k},
      cube0 𝒢.S n k.1 ⊆ tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc →
      CubePairRep 𝒢.Q (n + 1) (Nat.succ_le_of_lt hj) (cube0 𝒢.S n k.1) (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (restrictPair 𝒢.S (cube0 𝒢.S n k.1) (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart)
            (current (aC 𝒢.S) hG (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart)))
          (restrictSupport 𝒢.S (fineSet 𝒢.S (cube0 𝒢.S n k.1)) (chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc c.chart))
          (restrictForm 𝒢.S (cube0 𝒢.S n k.1) (chartField 𝒢.S n 𝒢.Q hj hmc hRS Yc c.chart)) ∧
        ∃ g' : Site (SequenceAverages.N0 𝒢.S) → GLN,
          (∀ y : BPt (derivedSeq 𝒢.S hG 𝒢.Q.P 𝒢.Q.mc (n + 1) (Nat.succ_le_of_lt hj) 𝒢.Q.mc_le (cube0 𝒢.S n k.1)),
            g' (crd 𝒢.S 0 y.val.2) = 1) ∧
          ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet 𝒢.S (cube0 𝒢.S n k.1)) μ →
            derivedMinimiser 𝒢.S hG 𝒢.Q.P 𝒢.Q.mc (n + 1) (Nat.succ_le_of_lt hj) 𝒢.Q.mc_le 𝒢.Q.m₁_le (cube0 𝒢.S n k.1)
              (chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc c.chart) (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart) μ x =
              ((chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart).gauge g') μ x) ∧
    ∀ A : 𝒢.Fld, (∀ μ x, A μ x ∈ G.lieC) →
      (∀ μ x, transA 𝒢.S n (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart) A μ x ∈ G.lieC) ∧
      ‖transA 𝒢.S n (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart) A‖ ≤ 3 * ‖A‖ := by
  obtain ⟨-, hCL⟩ := LAc.choose1' (chart_lieC G hG hGc hconn R₀ P₀ hP₀) rfl
  obtain ⟨-, -, hLP⟩ := LAc.choose2' (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl
  obtain ⟨-, -, -, -, -, hDPA⟩ :=
    LAc.choose6' (domain_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl rfl rfl rfl rfl
  have hr := H.radii
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSN : 𝒢.Q.P.SameNumbers P₀ := 𝒢.numbers.P_eq
  have hΩ2 : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty (n + 2) (by omega)
  have hU : Yc = Y := cubesOf_cellsOf hmn hY.1.isCubeUnion
  have hcu : IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) Yc := by rw [hU]; exact hY.1.isCubeUnion
  have hYZ : Yc ⊆ Z := hU.le.trans (Set.subset_union_left.trans hY.2)
  have hYO : Yc ⊆ 𝒢.S.Ω (n + 1) := hYZ.trans hZ.2.2.sub
  -- the restriction of the representative to `Y`
  obtain ⟨hUG, hA'l, hPl, hA0, hrepc⟩ := rep_layer_hyps_S 𝒢.S 𝒢.Q n hj hmc hRS hYZ hr.pos₀.le c.rep
  obtain ⟨-, hcrit, htr⟩ := hCL 𝒢.S n 𝒢.Q hSL hSN H.ϱ_le hj hRS hmc H.M_ge Yc hcu _ (RetainedSmallField.layerSupport_self _ _) αp₀ αp₁ hr.pos₀ hr.pos₁ hr.smG
    _ _ _ hUG hA'l (funext fun b => (hrepc b).symm) hPl hA0 c.chart
  obtain ⟨hI, -, -, hIV, -⟩ := hLP 𝒢.S n 𝒢.Q hSL hSN H.ϱ_le hj hΩ2 hRS hmc H.M_ge Yc hcu _ (RetainedSmallField.layerSupport_self _ _) αp₀ αp₁ hr.pos₀ hr.pos₁
    (hr.sm.trans (min_le_left _ _)) _ _ _ hUG hA'l (funext fun b => (hrepc b).symm) hPl hA0
  obtain ⟨-, hadm, hAd⟩ := hDPA 𝒢.S n 𝒢.Q hSL hSN H.ϱ_le hj hΩ2 hRS hmc H.M_ge 𝒢.wide mw F.RW hmw' H.Mw_eq H.RW_eq
    H.ϱs_le hC O.hM O.hR O.hD F.ccube F.cE cΓ cΓ γ F.β F.RX H.cΓ_pos le_rfl H.cΓ_le F.cE_le (hFc.trans (by norm_num))
    H.γ_pos F.β_pos F.β_lt Yc hcu hYO αp₀ αp₁ hr.pos₀ hr.pos₁ (hr.sm.trans (min_le_right _ _)) _ _ _ hUG
    (fun b => (hrepc b).symm) hA'l hPl hA0 c.chart hr.z1 hr.z2 hr.z3 hr.Jγ
  refine ⟨fun μ x => current_mem _ hG hcrit μ x, ?_, fun γ' h1 h2 X => ?_, fun k h0 => ?_, fun A hA => ⟨?_, ?_⟩⟩
  · rw [GridMaps.gridSide_eq_piSide] at hadm
    exact hadm
  · refine hol_bound_two (hAd γ' (fun b hb => ?_) h2 X)
    rw [GridMaps.gridSide_eq_piSide]
    exact h1 b hb
  · have h5 : tildeIter 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) 5 (stepCube 𝒢.S n k.1) ⊆
        tildeNeg 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) 2 Yc := by
      rw [GridMaps.gridSide_eq_piSide]
      exact h0
    have hk := hIV (n + 1) (by omega) le_rfl (Nat.succ_le_of_lt hj) _ (isScaleCube_stepCube 𝒢.S n k.1) k.2 h5 c.chart
    exact ⟨hk.1, hk.2.1⟩
  · exact transA_mem_lieC hG 𝒢.S n htr hA
  · have h3 := (hI.2 c.chart).2.2.2.2.2.1
    have h0 : 0 ≤ 3 * ‖A‖ := by positivity
    refine (pi_norm_le_iff_of_nonneg h0).2 fun μ => (pi_norm_le_iff_of_nonneg h0).2 fun x => ?_
    exact (h3 _ _).1.trans (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (A μ) x).trans (norm_le_pi_norm A μ))
      (by norm_num))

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

/-- **The quadruple of a representative is admissible on `Y`** (`lem:space-admissible`). -/
theorem pair_adm {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
    {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
        (baseSite 𝒢.S m k.1)}
    {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ : ℝ}
    (H : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
    (hFc : F.ccube ≤ 1 / 256) (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k)
    {Y Z : Set 𝒢.Tr} (hZ : 𝒢.ZCond Z) (hY : 𝒢.YIn Y Z) {q : PairOn (N := N) 𝒢.S Z}
    (c : SpaceChoice hG 𝒢.S n 𝒢.Q hj hmc hRS Yc q αp₀ αp₁) :
    WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((TT).ef ⁻¹' Yc) (repQuad 𝒢.S n mw hmw' hC q c.Ux c.K c.ψ c.p) := by
  have hr := H.radii
  have hsz := H.sizes
  have hU : Yc = Y := cubesOf_cellsOf hmn hY.1.isCubeUnion
  have hsz0 : 0 < 𝒢.side := gridSide_pos 𝒢.S 𝒢.S.mM n
  have hMz : 0 < 2 * 𝒢.S.L ^ (𝒢.S.mT + 𝒢.S.k - (𝒢.S.mM + n)) := by have := 𝒢.S.Lpos; positivity
  have hZm := sites_sub_Zminus 𝒢.S hsz0 hMz (ellT_eq_gridSide 𝒢.S hmn)
    ((a0_le_half_gridSide 𝒢.S hsz.mM1 n).trans (half_le_self hsz0.le))
    (show IsCubeUnion 𝒢.S 𝒢.side Yc by rw [hU]; exact hY.1.isCubeUnion)
    (show tilde 𝒢.S 𝒢.side Yc ⊆ Z by rw [hU]; exact hY.2)
  exact admissible_QXT_of_QGamXT G H.cΓ_le F.cE_le fun q₀ r h1 h2 h3 =>
    (space_admissible_T G hG 𝒢.S n (𝒢.L_eq ▸ hR₀) hj (𝒢.step.empty (n + 2) (by omega)) mw F.RW hmw' H.RWM hC O.hM O.hR
      O.hD F.ccube F.cE cΓ cΓ γ F.β 𝒢.Q.βd F.RX H.cΓ_pos le_rfl H.cΓ_le F.cE_le (hFc.trans (by norm_num)) H.γ_pos F.β_pos
      H.βF.le 𝒢.Q.βd_lt_one Z hZ.2.2.sub hZ.2.1.isCubeUnion αp₀ αp₁ αp₀ 𝒢.Q.Br hr.pos₀ hr.pos₁ hr.pos₀ 𝒢.Q.one_le_Br hr.a1
      hr.a2 q c.Ux c.A'X c.K c.ψ c.p c.rep.rep c.rep.real_mem c.boxesG c.rep.form_mem c.rep.form_sup c.rep.form_grad c.div
      c.skew).1 q₀ r h1 h2 (h3.trans hZm)

/-- **The potential at a representative** `c` of the pair `q` on `Z` is the sum of its terms at `c`. -/
theorem PV_eq {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
    {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
        (baseSite 𝒢.S m k.1)}
    {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ : ℝ}
    (H : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
    (hQ1 : cQ ≤ min (LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM)
      (LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM))
    (hQ2 : cQ ≤ 1 / 256) (ham0 : 0 < am)
    (ham : am ≤ LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM)
    {ρ : RefNumbers} {E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) {η : ℝ} (hη : 0 < η)
    (hηC : LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM * η ≤
      1 / 2) {A : 𝒢.Fld} (hAl : ∀ μ x, A μ x ∈ G.lieC) {Cbc Cb r : ℝ}
    (hF : StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (F.δ / 4) c₁₂ C₁₉ (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc Cb η r
      (𝒞.g * ‖A‖))
    (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k)
    {Y Z : Set 𝒢.Tr} (hZ : 𝒢.ZCond Z) (hY : 𝒢.YIn Y Z) {q : PairOn (N := N) 𝒢.S Z}
    (c : SpaceChoice hG 𝒢.S n 𝒢.Q hj hmc hRS Yc q αp₀ αp₁) :
    O.PV gp hmc hRS 𝒢.OD hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ (cellsOf 𝒢.S n hmn Y) q αp₀ αp₁ A =
      VpairQ 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM 𝒞.g
        (repQuad 𝒢.S n mw hmw' hC q c.Ux c.K c.ψ c.p)
        (Quad.move (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart)
          ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
            (0 : Form0 N (SequenceAverages.N0 (TT))),
            critP (TT) hG ((TT).ef ⁻¹' Yc) (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart)))
        (consK12 𝒢.OD (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset) (consK3top 𝒢.S n)
        (consCc 𝒢.S n mw hmw' hC hmn)
        (consKfP hG 𝒢.Q 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ (fun X => restrictPairTo 𝒢.S Z X q)
          (pairConfig 𝒢.S q) (fun _ _ => 0) (fun _ _ _ => 1))
        (critKf hj 𝒢.Q 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ gp
          (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart) (chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc c.chart)
          (chartField 𝒢.S n 𝒢.Q hj hmc hRS Yc c.chart))
        (cellsOf 𝒢.S n hmn Y) A (transA 𝒢.S n (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart) A) := by
  have hr := H.radii
  have hsz := H.sizes
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hL28 : 28 ≤ 𝒢.S.L := hSL ▸ hR₀
  have hFc : F.ccube ≤ 1 / 256 := H.ccube_le.trans hQ2
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  have hκp : (0 : ℝ) < 2 ^ (10 : ℕ) * κ + 1 / 2 := by have := H.κ_ge; positivity
  have hmw3 : 3 ≤ mw := (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 hsz.L3w
  have hU : Yc = Y := cubesOf_cellsOf hmn hY.1.isCubeUnion
  have hYZ : Yc ⊆ Z := hU.le.trans (Set.subset_union_left.trans hY.2)
  have hYO : Yc ⊆ 𝒢.S.Ω (n + 1) := hYZ.trans hZ.2.2.sub
  have hsz0 : 0 < 𝒢.side := gridSide_pos 𝒢.S 𝒢.S.mM n
  have hMz : 0 < 2 * 𝒢.S.L ^ (𝒢.S.mT + 𝒢.S.k - (𝒢.S.mM + n)) := by have := 𝒢.S.Lpos; positivity
  have hgn : ‖((𝒞.g : ℝ) : ℂ)‖ = 𝒞.g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos 𝒞.g_pos]
  have hgN : gFormNorm 𝒢.S n 𝒞.g A = 𝒞.g * ‖A‖ := by unfold gFormNorm; rw [norm_smul, hgn]
  obtain ⟨x, hx⟩ : ∃ x, x = 𝒞.g * ‖A‖ := ⟨_, rfl⟩
  rw [← hx] at hF hgN
  have hc1T : (TT).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) = R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) := c1_eq hSL _ _
  have hα₀m : 0 < min α₀ am := lt_min H.α₀_pos ham0
  have hα₁m : 0 < min α₁ am := lt_min H.α₁_pos ham0
  have hNtm : 1 ≤ (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt * min (min α₀ am) (min α₁ am) := by
    have h0 : (0 : ℝ) < (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt := pow_pos (by exact_mod_cast 𝒢.S.Lpos) _
    have h := mul_le_mul_of_nonneg_left (𝒢.Nt_least.1 : ((𝒢.S.L : ℝ) ^ 𝒢.OD.Nt)⁻¹ ≤ mm) h0.le
    rw [mul_inv_cancel₀ h0.ne'] at h
    rw [min_min_min_comm, min_self, H.min_eq, min_eq_left H.mm_le]; exact h
  exact VspaceDef_eq3 G hG hGc hconn hN R₀ hR₀ P₀ hP₀ (hS R₀) h28 rM hrM _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    𝒢.S n mw hmw' hC hSh (αl₀ := αp₀) (αl₁ := αp₁) O.hD _ _ _ _ _ _ a₃ a₅ hmn O.σ.cset O.σ.bset 𝒞.g hj hsz.lev hsz.threeL
    (by omega) (fun c hc => (O.σ_c c).1 hc) hκp H.c₁₂_pos.le (fun C => O.pf _) (cellsOf 𝒢.S n hmn Y) _ _ A _ rfl
    (consK12 𝒢.OD (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset)
    𝒢.Q hSL 𝒢.numbers.P_eq H.ϱ_le H.M_ge H.βd_le 𝒢.wide hsz.M6 hRS (𝒢.step.empty (n + 2) (by omega)) (by omega) hsz.mM1
    𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ hr.cube C₁₇ H.C₁₇_nonneg hr.h16 O.cc gp H.gp_w
    (fun m k => (H.gp_of m k).choose_spec.2.1) (fun m k => (H.gp_of m k).choose_spec.2.2) _ _ hα₀m hα₁m
    ((min_le_right _ _).trans ham) ((min_le_right _ _).trans ham)
    (fun j => (𝒞.cutT hE₀ j).mono (min_le_left _ _) (min_le_left _ _)) (fun _ => rfl) η hη
    (by have := hr.ct1; linarith only [this, hηC]) hNtm H.βF H.C₁₉_nonneg (show 2 ≤ 𝒢.S.L by omega) hsz.R27T hθ hsz.r12
    hsz.c1nn (show 9 ≤ 𝒢.S.L by omega) F.β_pos.le
    (show 4 * 𝒢.S.L ^ n < SequenceAverages.N0 𝒢.S by have := hsz.N4; omega) hsz.N4
    (fun hn1 x hx => by
      have h := le_sc_walk 𝒢.S n mw hmw' hC le_rfl (𝒢.S.Ω_anti (Nat.le_succ n) (hYO hx))
      exact ⟨h, hn1.trans h⟩)
    hsz.RM2 hsz.RMT (fun b hb => (O.σ_b b).1 hb) (by rw [hgN, hc1T, hSh]; exact hF.ηB) hsz.RT2 hsz.RTw hsz.L3w
    (H.ccube_le.trans hQ1) (by rw [hgN, hSh]; exact hF.s1) (by rw [hgN, hSh]; exact hF.s2) (by rw [hgN, hSh]; exact hF.d1)
    (by rw [hgN, hSh]; exact hF.d2) hmc (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) hYO H.Mw_eq H.RW_eq H.ϱs_le
    cΓ cΓ H.cΓ_pos le_rfl H.cΓ_le F.cE_le (hFc.trans (by norm_num)) H.γ_pos F.β_pos F.β_lt hr.pos₀ hr.pos₁ hr.sm hr.h6 Z
    hYZ q c hr.z1 hr.z2 hr.z3 hr.Jγ rfl rfl rfl rfl hAl hr.smG
    (seProper_tKH _ _ _ _ _ _ _ _ _) (seProper_tKH0 _ _ _ _ _ _ _ _ _) (seProper_tKGt _ _ _ _ _ _ _ _ _) hmw3
    (fun i hi hiK => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_map.1 hiK
      simp [consK3top] at hi)
    hsz0 hMz (ellT_eq_gridSide 𝒢.S hmn) ((a0_le_half_gridSide 𝒢.S hsz.mM1 n).trans (half_le_self hsz0.le))
    (by rw [hU]; exact hY.1.isCubeUnion) (by rw [hU]; exact hY.2) hr.smT H.RWM hZ.2.2.sub hZ.2.1.isCubeUnion hr.a1 hr.a2

end RetainedUnit
end CoreLean

end
