module

public import CoreLean.LAPairStep
public import CoreLean.LALayerPot

@[expose] public section

/-! # The critical configuration of a pair in the layers of the step

BALABAN_CORE.tex, `prop:localised-action`(vi): at a datum of a pair in the layers (a gauge field with forms satisfying
(a)–(c)), the critical configuration `U^Y` of `lem:layer-pair` on `Y` has its current in `𝔤^c`, its quadruple is admissible on
`Y^{∼−2}` (`crit_pair_admissible`), its transports along the short paths of the cubes `□^{∼4}` are at most `e^{1/4}`, its restrictions
to the cubes `□₀ ⊂ Y^{∼−2}` of all the levels are representatives of the pairs of the cubes (`lem:layer-pair`(iv)), and the
function `A^T` has its values in `𝔤^c` with `‖A^T‖ ≤ 3‖A‖`.
* `LayerChoice.mem_complexified`, `LayerChoice.lieCQuad` : the pair and the forms of a datum lie in `G^c` and `𝔤^c`.
* `layer_crit`.
* `layer_adm` : the quadruple of the datum is admissible on `Y`.
* `layer_terms` : the data of the terms treated directly.
* `LV_eq` : the potential `𝐕(Y; q, A)` is the sum of its terms at the datum. -/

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

/-- The pair of a datum has its configuration in `G^c`. -/
theorem LayerChoice.mem_complexified {G : GaugeGroup N} {S : SeqDom} {n mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw} {hG : G.LieInput} (hle : G.carrier ≤ G.complexified) {Q : PairSetting hG S}
    {hn : n < S.k} {hmc : Q.mc ≤ S.mM} {hRS : 27 ≤ S.R} {W : Set (Site (SequenceAverages.N0 S))} {c : ℝ} {C : Finset (Tor (ellT S.L S.mT))}
    {q : PairOn (N := N) S (centreYc S n mw hmw' hC C)} (d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c C q) (b) :
    q.1 b ∈ G.complexified := by
  rw [d.hq1 b]
  exact G.complexified.mul_mem (expU_aC_mem_complexified hG S (d.hA'l _ _)) (hle (d.hU _ _))

/-- **The forms of the quadruple of a datum lie in `𝔤^c`.** -/
theorem LayerChoice.lieCQuad {G : GaugeGroup N} {S : SeqDom} {n mw : ℕ} {hmw' : mw ≤ (oldSeq S n).mM}
    {hC : RetainedBaseCells (oldSeq S n) mw} {hG : G.LieInput} (hle : G.carrier ≤ G.complexified) {Q : PairSetting hG S}
    {hn : n < S.k} {hmc : Q.mc ≤ S.mM} {hRS : 27 ≤ S.R} {W : Set (Site (SequenceAverages.N0 S))} {c : ℝ} {C : Finset (Tor (ellT S.L S.mT))}
    {q : PairOn (N := N) S (centreYc S n mw hmw' hC C)} (d : LayerChoice S n mw hmw' hC hG Q hn hmc hRS W c C q) :
    LieCQuad (S := WalkFamilies.walkSeq S n mw hmw' hC) G
      (formValue S (centreYc S n mw hmw' hC C) (fun b => d.A' b.val.1 b.val.2), d.K, d.ψ,
        (repQuad S n mw hmw' hC q (restrictSupport S (fineSet S (centreYc S n mw hmw' hC C)) d.U) d.K d.ψ d.p).p) := by
  have hUc : ∀ μ x, supportedConfigValue S (fineSet S (centreYc S n mw hmw' hC C))
      (restrictSupport S (fineSet S (centreYc S n mw hmw' hC C)) d.U) μ x ∈ G.complexified := fun μ x => by
    unfold supportedConfigValue
    split_ifs
    · exact hle (d.hU _ _)
    · exact G.complexified.one_mem
  have hPc : ∀ μ x, pairConfig S q μ x ∈ G.complexified := fun μ x => pairConfig_mem S (d.mem_complexified hle) μ x
  refine ⟨fun μ x => ?_, fun μ ν x => d.hKl μ ν x, fun x => d.hψl x, fun μ x => ?_⟩
  · show formValue S (centreYc S n mw hmw' hC C) (fun b => d.A' b.val.1 b.val.2) μ x ∈ G.lieC
    unfold formValue
    split_ifs with h
    · exact d.hA'l _ _
    · exact CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG
  · show (if IsInteriorBond S (fineSet S (centreYc S n mw hmw' hC C)) μ x then _ else 0) ∈ G.lieC
    split_ifs with hI
    · exact (G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem (d.hpl μ x)
        ((G.lieCSubmodule hG).sub_mem (Ds2_mem (aC S) hG hUc d.hKl μ x) (Ds2_mem (aC S) hG hPc d.hKl μ x)))
        ((G.lieCSubmodule hG).sub_mem (WalkFamilies.Dfw_mem_lieC hG (aC S) hUc d.hψl μ x)
          (WalkFamilies.Dfw_mem_lieC hG (aC S) hPc d.hψl μ x))
    · exact CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC
set_option hygiene false in
local notation "Yc" => centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)
set_option hygiene false in
local notation "Ud" => restrictSupport 𝒢.S (fineSet 𝒢.S Yc) d.U
set_option hygiene false in
local notation "UY" => chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc d.chart
set_option hygiene false in
local notation "U₀" => chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc d.chart
set_option hygiene false in
local notation "FY" => chartField 𝒢.S n 𝒢.Q hj hmc hRS Yc d.chart

/-- **The critical configuration of a pair in the layers of the step** (see the module documentation). -/
theorem layer_crit {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
    {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
        (baseSite 𝒢.S m k.1)}
    {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ cs c : ℝ}
    (H : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
    (W : LayerNums hG hGc hconn R₀ hR₀ P₀ hP₀ 𝒢.S 𝒢.Q mw F.RW cs mm γ cΓ αp₀ αp₁ c)
    (hFc : F.ccube ≤ 1 / 256) (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k)
    {Y : Set 𝒢.Tr} (hY : IsLocDomain 𝒢.S n Y) {q : PairOn (N := N) 𝒢.S Yc}
    (d : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y) q) :
    (∀ μ x, current (aC (TT)) hG UY μ x ∈ G.lieC) ∧
    WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((TT).ef ⁻¹' tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc) ⟨UY, 0, 0, critP (TT) hG ((TT).ef ⁻¹' (Yc ∩ latSupport 𝒢.S 𝒢.Wp)) UY⟩ ∧
    (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      cube0 𝒢.S m k.1 ⊆ tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc →
      ∀ γ' : List (Bond (SequenceAverages.N0 (TT))),
        (∀ b ∈ γ', b.site ∈ fineSet (TT) (cube4 𝒢.S m k.1) ∧ b.plus ∈ fineSet (TT) (cube4 𝒢.S m k.1)) →
        γ'.length ≤ (TT).L ^ (m : ℕ) → ∀ X : Mat, ‖Ad ((UY).hol γ') X‖ ≤ Real.exp (1 / 4) * ‖X‖) ∧
    (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      cube0 𝒢.S m k.1 ⊆ tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc →
      CubePairRep 𝒢.Q ((m : ℕ) + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) (cube0 𝒢.S m k.1)
          (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (restrictPair 𝒢.S (cube0 𝒢.S m k.1) UY (current (aC 𝒢.S) hG UY))
          (restrictSupport 𝒢.S (fineSet 𝒢.S (cube0 𝒢.S m k.1)) U₀) (restrictForm 𝒢.S (cube0 𝒢.S m k.1) FY) ∧
        ∃ g' : Site (SequenceAverages.N0 𝒢.S) → GLN,
          (∀ y : BPt (derivedSeq 𝒢.S hG 𝒢.Q.P 𝒢.Q.mc ((m : ℕ) + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj))
              𝒢.Q.mc_le (cube0 𝒢.S m k.1)), g' (crd 𝒢.S 0 y.val.2) = 1) ∧
          ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet 𝒢.S (cube0 𝒢.S m k.1)) μ →
            derivedMinimiser 𝒢.S hG 𝒢.Q.P 𝒢.Q.mc ((m : ℕ) + 1) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) 𝒢.Q.mc_le
              𝒢.Q.m₁_le (cube0 𝒢.S m k.1) U₀ UY μ x = ((UY).gauge g') μ x) ∧
    ∀ A : 𝒢.Fld, (∀ μ x, A μ x ∈ G.lieC) →
      (∀ μ x, transA 𝒢.S n (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc d.chart) A μ x ∈ G.lieC) ∧
      ‖transA 𝒢.S n (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc d.chart) A‖ ≤ 3 * ‖A‖ := by
  obtain ⟨-, hCL⟩ := LAc.choose1' (chart_lieC G hG hGc hconn R₀ P₀ hP₀) rfl
  obtain ⟨-, -, hLP⟩ := LAc.choose2' (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl
  obtain ⟨-, -, -, -, -, hDPA⟩ := LAc.choose6' (crit_pair_admissible G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl rfl rfl rfl rfl
  have hr := H.radii
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSN : 𝒢.Q.P.SameNumbers P₀ := 𝒢.numbers.P_eq
  have hΩ2 : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty (n + 2) (by omega)
  have hU : Yc = Y := cubesOf_cellsOf hmn hY.isCubeUnion
  have hcu : IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) Yc := by rw [hU]; exact hY.isCubeUnion
  -- the restriction of the datum to `Y`
  obtain ⟨hUG, hA'l, h3, h4⟩ := layer_hyps_vi
    (Yt := RetainedSmallField.tilde 𝒢.S (RetainedSmallField.gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) (Yc) ∩ latSupport 𝒢.S 𝒢.Wp)
    𝒢.S n 𝒢.Q hj hmc hRS (fun x (hx : x ∈ (Yc) ∩ latSupport 𝒢.S 𝒢.Wp) => ⟨Or.inl hx.1, hx.2⟩) d.hU d.ha d.hA'l d.hb
  have ht : d.t ≤ αp₀ := by linarith only [d.hsum, d.hn', d.hγ₀, W.le₀]
  have hn' : d.n' ≤ αp₁ := by linarith only [d.hsum, d.ht, d.hγ₀, W.le₁]
  have hPl := fun i hi μ ν x hμν hP => (h3 i hi μ ν x hμν hP).trans (mul_le_mul_of_nonneg_right ht (sq_nonneg _))
  have hA0 := fun i hi b hb => (h4 i hi b hb).trans hn'
  have hrepc := fun b : supportBondSet (retainedBaseReblock (localisedSeq 𝒢.S 𝒢.Q.P.m₁ 𝒢.Q.mc (n + 1) Yc hj hmc hRS)
      𝒢.Q.P.m₁ 𝒢.Q.m₁_le (retained_base_cells (S := localisedSeq 𝒢.S 𝒢.Q.P.m₁ 𝒢.Q.mc (n + 1) Yc hj hmc hRS) 𝒢.Q.m₁_le))
      (SeqDom.ef (retainedBaseReblock (localisedSeq 𝒢.S 𝒢.Q.P.m₁ 𝒢.Q.mc (n + 1) Yc hj hmc hRS) 𝒢.Q.P.m₁ 𝒢.Q.m₁_le
        (retained_base_cells (S := localisedSeq 𝒢.S 𝒢.Q.P.m₁ 𝒢.Q.mc (n + 1) Yc hj hmc hRS) 𝒢.Q.m₁_le)) ⁻¹' (Yc ∩ latSupport 𝒢.S 𝒢.Wp)) =>
    ((dite_eq_left (⟨b.2.1.1, b.2.2.1⟩ : _ ∧ _) : pairConfig 𝒢.S q b.val.1 b.val.2 = q.1 ⟨(b.val.1, b.val.2), ⟨b.2.1.1, b.2.2.1⟩⟩).trans
      (d.hq1 ⟨(b.val.1, b.val.2), ⟨b.2.1.1, b.2.2.1⟩⟩))
  obtain ⟨-, hcrit, htr⟩ := hCL 𝒢.S n 𝒢.Q hSL hSN H.ϱ_le hj hRS hmc H.M_ge Yc hcu _ (layerSupport_inter 𝒢.S 𝒢.nearP _) αp₀ αp₁ hr.pos₀ hr.pos₁ hr.smG
    _ _ _ hUG hA'l (funext hrepc) hPl hA0 d.chart
  obtain ⟨hI, -, -, hIV, -⟩ := hLP 𝒢.S n 𝒢.Q hSL hSN H.ϱ_le hj hΩ2 hRS hmc H.M_ge Yc hcu _ (layerSupport_inter 𝒢.S 𝒢.nearP _) αp₀ αp₁ hr.pos₀ hr.pos₁
    (hr.sm.trans (min_le_left _ _)) _ _ _ hUG hA'l (funext hrepc) hPl hA0
  obtain ⟨-, hadm, hAd⟩ := hDPA 𝒢.S n 𝒢.Q hSL hSN H.ϱ_le hj hΩ2 hRS hmc H.M_ge 𝒢.wide mw F.RW hmw' H.Mw_eq H.RW_eq
    W.ϱs hC O.hM O.hR O.hD F.ccube F.cE cΓ cΓ γ F.β F.RX H.cΓ_pos le_rfl H.cΓ_le F.cE_le (hFc.trans (by norm_num))
    H.γ_pos F.β_pos F.β_lt Yc hcu _ (layerSupport_inter 𝒢.S 𝒢.nearP _) 𝒢.Wp H.support Set.Subset.rfl αp₀ αp₁ hr.pos₀ hr.pos₁ W.dl _ _ _ hUG hrepc hA'l hPl hA0 d.chart (𝒢.S.L : ℝ)
    (Nat.cast_nonneg _) (fun _ hq _ _ _ hx0 hx1 => sp_le_L_bondUnit (RW := F.RW) O.hD H.RWM hq hx0 hx1) W.z1 W.z2 W.z3 W.Jγ
  refine ⟨fun μ x => current_mem _ hG hcrit μ x, ?_, ?_,
    fun m k h0 => ?_, fun A hA => ⟨?_, ?_⟩⟩
  · rw [GridMaps.gridSide_eq_piSide] at hadm
    exact hadm
  · -- `□^{∼4} ⊂ □₀ ⊂ Y^{∼−2} ⊂ Y^{∼−1}` and `□^{∼4} ⊂ Ω_{m+1}`
    intro m k h0 γ' hγ hlen
    have hm : (m : ℕ) ≤ 𝒢.S.k := (Nat.lt_succ_iff.1 m.2).trans hj.le
    have h40 := cube4_sub_cube0 𝒢.S hm k.1
    have hΩ := cube4_sub_Omega 𝒢.S hm k.1 k.2
    have h21 : tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc ⊆ tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 1 Yc :=
      cubeCompl_anti (TT) (tildeIter_mono (TT) (piSide (S := TT) 𝒢.S.mM n) _ (show 1 ≤ 2 by norm_num))
    have h1 : ∀ x ∈ fineSet (TT) (cube4 𝒢.S m k.1),
        (TT).ef x ∈ tildeNeg 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) 1 Yc := fun x hx => by
      rw [GridMaps.gridSide_eq_piSide]
      exact h21 (h0 (h40 hx))
    exact hAd ((m : ℕ) + 1) m (Nat.succ_le_succ (Nat.zero_le _)) (Nat.le_succ _) γ'
      (fun b hb => ⟨h1 _ (hγ b hb).1, h1 _ (hγ b hb).2, hΩ (hγ b hb).1, hΩ (hγ b hb).2⟩) hlen
  · have h5 : tildeIter 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) m) 5 (stepCube 𝒢.S m k.1) ⊆
        tildeNeg 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) 2 Yc := by
      rw [GridMaps.gridSide_eq_piSide]
      exact h0
    have hk := hIV ((m : ℕ) + 1) (by omega) (by omega) (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) _
      (isScaleCube_stepCube 𝒢.S m k.1) k.2 h5 d.chart
    exact ⟨hk.1, hk.2.1⟩
  · exact transA_mem_lieC hG 𝒢.S n htr hA
  · have h3 := (hI.2 d.chart).2.2.2.2.2.1
    have h0 : 0 ≤ 3 * ‖A‖ := by positivity
    refine (pi_norm_le_iff_of_nonneg h0).2 fun μ => (pi_norm_le_iff_of_nonneg h0).2 fun x => ?_
    exact (h3 _ _).1.trans (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (A μ) x).trans (norm_le_pi_norm A μ))
      (by norm_num))

/-- **The terms treated directly at a datum** (`vi_terms_data` at the step): the restrictions of the pair to the domains of
the terms `𝐄^{(j)}(X)` treated directly are representatives of their spaces, and on the cubes of the action terms the
transports are at most `2` and the plaquettes at most `L²α_b(a₀/a_j)²` with `α_b ≤ 1`. -/
theorem layer_terms {m₁ R₁ : ℕ} (hSize : 2 ≤ R₁ * R₀.L ^ m₁) (hBox : RetainedBoxGaugeTheorem hG R₀.L m₁ R₁) :
    ∃ cs' : ℝ, 0 < cs' ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
      {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ cs c : ℝ}
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
      (_ : LayerNums hG hGc hconn R₀ hR₀ P₀ hP₀ 𝒢.S 𝒢.Q mw F.RW cs mm γ cΓ αp₀ αp₁ c),
      cs ≤ cs' → 0 < mm → mm ≤ 1 → F.ccube ≤ 1 / 256 →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) {Y : Set 𝒢.Tr},
      IsLocDomain 𝒢.S n Y → ∀ (r₁ : PairOn (N := N) 𝒢.S Y), (∀ b, r₁.2 b ∈ G.lieC) →
    ∀ (d : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y) (restrictPairTo 𝒢.S Y Yc r₁))
      (β₀ β₁ : ℝ), mm ≤ β₀ → mm ≤ β₁ →
    ∃ αa : ℝ, 0 ≤ αa ∧ αa ≤ 1 ∧ Real.sqrt N * ((𝒢.S.L : ℝ) ^ 2 * αa) ≤ 1 / 512 ∧
      (∀ j X z, (OldTerm.triple j X z).Mem 𝒢.OD → hatCells 𝒢.S n mw hmw' hC hmn X ⊆ cellsOf 𝒢.S n hmn Y →
        X ⊆ Yc ∧ PairSpaceRep 𝒢.Q j X (β₀ / 2) (β₁ / 2) (β₀ / 2)
          (restrictPairTo 𝒢.S Yc X (restrictPairTo 𝒢.S Y Yc r₁)) (restrictRealTo 𝒢.S Yc X Ud)
          (restrictFormTo 𝒢.S Yc X fun b => d.A' b.val.1 b.val.2)) ∧
      ∀ j z, (OldTerm.pair j z).Mem 𝒢.OD → hatCells 𝒢.S n mw hmw' hC hmn (actCube 𝒢.S j z) ⊆ cellsOf 𝒢.S n hmn Y →
        (∀ μ y, y ∈ DirectAction.cubeX 𝒢.S.L j z → y + unit _ μ ∈ DirectAction.cubeX 𝒢.S.L j z →
          ∀ Z : Mat, ‖Ad (pairConfig 𝒢.S (restrictPairTo 𝒢.S Y Yc r₁) μ y) Z‖ ≤ 2 * ‖Z‖) ∧
        ∀ μ ν y, μ ≠ ν → LatticePaths.PlaqIn (DirectAction.cubeX 𝒢.S.L j z) μ ν y →
          hs (((plaq (pairConfig 𝒢.S (restrictPairTo 𝒢.S Y Yc r₁)) μ ν y : GLN) : Mat) - 1) ≤
            (𝒢.S.L : ℝ) ^ 2 * αa * (a0 𝒢.S / ((𝒢.S.L : ℝ) ^ j * a0 𝒢.S)) ^ 2 := by
  obtain ⟨c₅v, cdlv, Crm, hc₅v, hcdlv, hCrm, HT⟩ := vi_terms_data G hG hGc hconn R₀ hR₀ P₀ hP₀ hSize hBox
  obtain ⟨cs', hcs0, hcsa, hcsb, hcsc, hcsd, hcse, hcsf⟩ : ∃ x : ℝ, 0 < x ∧ 20 * (R₀.L : ℝ) ^ 4 * x ≤ c₅v ∧ x ≤ cdlv ∧
      Real.sqrt N * x ≤ 1 / 512 ∧ x ≤ 1 / 512 ∧ Crm * x ≤ 1 / 2 ∧
      Real.sqrt N * ((R₀.L : ℝ) ^ 2 * (Real.sqrt N + 10)) * x ≤ 1 / 512 := by
    have key : ∀ K b : ℝ, 0 ≤ K → 0 < b → 0 < b / (K + 1) ∧ ∀ x, 0 ≤ x → x ≤ b / (K + 1) → K * x ≤ b := fun K b hK hb => by
      have h0 : 0 < K + 1 := by linarith only [hK]
      refine ⟨div_pos hb h0, fun x hx0 hx => ?_⟩
      have h1 := (le_div_iff₀ h0).1 hx
      linarith only [h1, hx0]
    have hsN := Real.sqrt_nonneg (N : ℝ)
    obtain ⟨p1, k1⟩ := key (20 * (R₀.L : ℝ) ^ 4) c₅v (by positivity) hc₅v
    obtain ⟨p2, k2⟩ := key (Real.sqrt N) (1 / 512) hsN (by norm_num)
    obtain ⟨p3, k3⟩ := key Crm (1 / 2) hCrm.le (by norm_num)
    obtain ⟨p4, k4⟩ := key (Real.sqrt N * ((R₀.L : ℝ) ^ 2 * (Real.sqrt N + 10))) (1 / 512) (by positivity) (by norm_num)
    obtain ⟨x, hx0, hx⟩ : ∃ x : ℝ, 0 < x ∧ x ≤ c₅v / (20 * (R₀.L : ℝ) ^ 4 + 1) ∧ x ≤ 1 / 512 / (Real.sqrt N + 1) ∧
        x ≤ 1 / 2 / (Crm + 1) ∧ x ≤ 1 / 512 / (Real.sqrt N * ((R₀.L : ℝ) ^ 2 * (Real.sqrt N + 10)) + 1) ∧ x ≤ cdlv ∧
        x ≤ 1 / 512 :=
      ⟨min (min _ _) (min (min _ _) (min cdlv (1 / 512))),
        lt_min (lt_min p1 p2) (lt_min (lt_min p3 p4) (lt_min hcdlv (by norm_num))),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
        (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
    exact ⟨x, hx0, k1 x hx0.le hx.1, hx.2.2.2.2.1, k2 x hx0.le hx.2.1, hx.2.2.2.2.2, k3 x hx0.le hx.2.2.1,
      k4 x hx0.le hx.2.2.2.1⟩
  refine ⟨cs', hcs0, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 F mw hmw' hC hj γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ ΩD hWD O gp CS δ₀ cQ crl cΓ c₁₁ cdp am
    α₀ α₁ cs c H W hcsm hmm hmm1 hFc hmc hRS hmn Y hY r₁ hr₁ d β₀ β₁ hmA hmB
  have hsz := H.sizes
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSLr : (𝒢.S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  have hL1 : (1 : ℝ) ≤ (R₀.L : ℝ) := by exact_mod_cast (show 1 ≤ R₀.L by omega)
  have hMe : (𝒢.S.L : ℝ) ^ 𝒢.S.mM = (R₀.L : ℝ) ^ mM := by rw [hSLr, 𝒢.mM_eq]
  have hM1 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ mM := one_le_pow₀ hL1
  have hSN : 𝒢.Q.P.SameNumbers P₀ := 𝒢.numbers.P_eq
  have hYL := Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)
  -- the numbers of (a)–(c) against `𝗆`
  have hMc : (R₀.L : ℝ) ^ mM * c ≤ cs' * mm := hMe ▸ W.sm.trans (mul_le_mul_of_nonneg_right hcsm hmm.le)
  have hcM : c ≤ (R₀.L : ℝ) ^ mM * c := le_mul_of_one_le_left W.pos.le hM1
  have hcm : c ≤ cs' * mm := hcM.trans hMc
  have hcs1 : cs' * mm ≤ cs' := mul_le_of_le_one_right hcs0.le hmm1
  have ht0 := d.ht
  have hn0 := d.hn'
  have hg0 := d.hγ₀
  have hsum := d.hsum
  have htc : d.t + d.n' ≤ c := by linarith only [hsum, hg0]
  have hMt : ∀ y : ℝ, y ≤ c → (𝒢.S.L : ℝ) ^ 𝒢.S.mM * y ≤ cs' := fun y hy => by
    rw [hMe]; exact (mul_le_mul_of_nonneg_left hy (zero_le_one.trans hM1)).trans (hMc.trans hcs1)
  have hsN := Real.sqrt_nonneg (N : ℝ)
  obtain ⟨αb', hαb'⟩ : ∃ x, x = Real.sqrt N * d.t + 10 * d.n' := ⟨_, rfl⟩
  have hαb0 : 0 ≤ αb' := by rw [hαb']; positivity
  have hαbc : αb' ≤ (Real.sqrt N + 10) * cs' := by
    have h1 := mul_le_mul_of_nonneg_left (show d.t ≤ cs' by linarith only [htc, hn0, hcm, hcs1]) hsN
    rw [hαb']; linarith only [h1, htc, ht0, hcm, hcs1]
  have hαb1 : αb' ≤ 1 := by linarith only [hαbc, hcsc, hcsd]
  obtain ⟨hTX, hTA⟩ := HT 𝒢.S 𝒢.Q hSL hSN H.ϱ_le hRS hmc H.M_ge hsz.m₁_le hsz.R₁_le hsz.L2M hj mw hmw' hC hmn 𝒢.OD
    (cellsOf 𝒢.S n hmn Y) hYL _ 𝒢.nearP ht0 hn0 hg0.le
    (by
      have h0 := hMt d.t (by linarith only [htc, hn0])
      rw [hSLr] at h0 ⊢
      have h1 := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 20 * (R₀.L : ℝ) ^ 4)
      linarith only [h1, hcsa])
    ((hMt _ htc).trans hcsb)
    ((mul_le_mul_of_nonneg_left (show d.t ≤ cs' by linarith only [htc, hn0, hcm, hcs1]) hsN).trans hcsc)
    (by linarith only [htc, ht0, hcm, hcs1, hcsd])
    d.U d.A' d.J d.K d.ψ d.p d.hU d.ha d.hA'l d.hb d.hKl d.skew d.hψl d.hpl d.hJ d.hc (restrictPairTo 𝒢.S Y Yc r₁)
    (restrictSupport 𝒢.S (fineSet 𝒢.S Yc) d.U) (fun b => d.A' b.val.1 b.val.2) (fun _ => rfl) (fun _ => rfl) d.hq2
    (fun b => by
      show formValue 𝒢.S Y r₁.2 b.val.1 b.val.2 ∈ G.lieC
      unfold formValue
      split_ifs with h
      · exact hr₁ _
      · exact CoreLean.RetainedSmallField.SignedPerm.lieC_zero hG) d.hq1 β₀ β₁
    (by
      have h1 := mul_le_mul_of_nonneg_left (htc.trans hcm) hCrm.le
      have h2 := mul_le_mul_of_nonneg_right hcse hmm.le
      linarith only [h1, h2, hmA])
    (by
      have h2 := mul_le_mul_of_nonneg_right hcsd hmm.le
      linarith only [h2, htc, ht0, hcm, hmB, hmm])
    (by
      have h2 := mul_le_mul_of_nonneg_right hcsd hmm.le
      linarith only [h2, hsum, ht0, hn0, hcm, hmA, hmm])
  rw [← hαb'] at hTA
  refine ⟨αb', hαb0, hαb1, ?_, hTX, hTA⟩
  rw [hSLr]
  have h1 := mul_le_mul_of_nonneg_left hαbc (by positivity : 0 ≤ Real.sqrt N * (R₀.L : ℝ) ^ 2)
  linarith only [h1, hcsf]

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

/-- **The quadruple of a datum is admissible on `Y`** (`layer_hall_named`). -/
theorem layer_adm {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
    {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
        (baseSite 𝒢.S m k.1)}
    {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ cs c : ℝ}
    (H : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
    (W : LayerNums hG hGc hconn R₀ hR₀ P₀ hP₀ 𝒢.S 𝒢.Q mw F.RW cs mm γ cΓ αp₀ αp₁ c)
    (hFc : F.ccube ≤ 1 / 256) (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k)
    {Y : Set 𝒢.Tr} (hY : IsLocDomain 𝒢.S n Y) {q : PairOn (N := N) 𝒢.S Yc}
    (d : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y) q) :
    WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((TT).ef ⁻¹' Yc) (repQuad 𝒢.S n mw hmw' hC q Ud d.K d.ψ d.p) := by
  have hsz := H.sizes
  have hβ : 𝒢.Q.βd = F.β := H.βF.symm
  have h := (layer_hall_named G hG hGc hconn R₀ hR₀ P₀ hP₀).2.2.2 𝒢.S n mw hmw' hC 𝒢.Q 𝒢.L_eq 𝒢.numbers.P_eq H.ϱ_le hj
    (𝒢.step.empty (n + 2) (by omega)) hRS hmc H.M_ge 𝒢.wide (le_trans (by have := 𝒢.S.Lpos; omega) hsz.RM2) F.RW H.RWM W.m1
    O.hD F.ccube F.cE cΓ cΓ γ F.RX H.cΓ_pos le_rfl H.cΓ_le F.cE_le (hFc.trans (by norm_num)) H.γ_pos (hβ ▸ F.β_pos)
    (hβ ▸ F.β_lt) hmn (cellsOf 𝒢.S n hmn Y) H.support 𝒢.nearP
    (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) c W.lct W.c5 W.cG W.cγ q
    rM 0 0 0 0 le_rfl 0 (by simp [gFormNorm, (a7_pos hrM).le]) (by simp [gFormNorm]) d
  rw [hβ] at h
  exact h.1

/-- **The potential at a datum** `d` of the pair `q` in the layers is the sum of its terms at `d`. -/
theorem LV_eq {F : WalkNums} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
    {hj : n < 𝒢.S.k} {γ B c₁₂ C₁₉ a₃ a₅ αb C₁₇ αp₀ αp₁ cs c : ℝ}
    {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
    {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
      CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
        (baseSite 𝒢.S m k.1)}
    {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ : ℝ}
    (H : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁)
    (W : LayerNums hG hGc hconn R₀ hR₀ P₀ hP₀ 𝒢.S 𝒢.Q mw F.RW cs mm γ cΓ αp₀ αp₁ c)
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
    {Y : Set 𝒢.Tr} (hY : IsLocDomain 𝒢.S n Y) {q : PairOn (N := N) 𝒢.S Yc}
    (d : LayerChoice 𝒢.S n mw hmw' hC hG 𝒢.Q hj hmc hRS 𝒢.Wp c (cellsOf 𝒢.S n hmn Y) q) :
    O.LV gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ c (cellsOf 𝒢.S n hmn Y) q A =
      VpairQ 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM 𝒞.g
        (repQuad 𝒢.S n mw hmw' hC q Ud d.K d.ψ d.p)
        (Quad.move UY
          ((0 : Form1 N (SequenceAverages.N0 (TT))), (0 : Form2 N (SequenceAverages.N0 (TT))),
            (0 : Form0 N (SequenceAverages.N0 (TT))),
            critP (TT) hG ((TT).ef ⁻¹' (Yc ∩ latSupport 𝒢.S 𝒢.Wp)) UY))
        (consK12 𝒢.OD (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset) (consK3 𝒢.S n)
        (consCc 𝒢.S n mw hmw' hC hmn)
        (consKfP hG 𝒢.Q 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ (fun X => restrictPairTo 𝒢.S Yc X q)
          (pairConfig 𝒢.S q) (fun _ _ => 0) (fun _ _ _ => 1))
        (critKf hj 𝒢.Q 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ gp
          UY U₀
          FY)
        (cellsOf 𝒢.S n hmn Y) A (transA 𝒢.S n (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc d.chart) A) := by
  refine Classical.byContradiction fun hcon => ?_
  have hr := H.radii
  have hsz := H.sizes
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hL28 : 28 ≤ 𝒢.S.L := hSL ▸ hR₀
  have hFc : F.ccube ≤ 1 / 256 := H.ccube_le.trans hQ2
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  have hκp : (0 : ℝ) < 2 ^ (10 : ℕ) * κ + 1 / 2 := by have := H.κ_ge; positivity
  have hmw3 : 3 ≤ mw := (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 hsz.L3w
  have hqG := d.mem_complexified (carrier_le_complexified G hGc hconn)
  have hgn : ‖((𝒞.g : ℝ) : ℂ)‖ = 𝒞.g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos 𝒞.g_pos]
  have hgN : gFormNorm 𝒢.S n 𝒞.g A = 𝒞.g * ‖A‖ := by unfold gFormNorm; rw [norm_smul, hgn]
  obtain ⟨x, hx⟩ : ∃ x, x = 𝒞.g * ‖A‖ := ⟨_, rfl⟩
  rw [← hx] at hF hgN
  have hc1T : (TT).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) = R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) := c1_eq hSL _ _
  -- the transported field is at most `3x`
  obtain ⟨-, -, -, -, hCbr, -, hCbd, -⟩ := LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨-, -, -, -, hcF⟩ := layer_crit G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H W hFc hmc hRS hmn hY d
  obtain ⟨y, hy⟩ : ∃ y, y = gFormNorm 𝒢.S n 𝒞.g (transA 𝒢.S n (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc d.chart) A) :=
    ⟨_, rfl⟩
  have hy0 : 0 ≤ y := by rw [hy]; exact norm_nonneg _
  have hyx : y ≤ 3 * x := by
    rw [hy, hx]
    unfold gFormNorm
    rw [norm_smul, hgn]
    have h1 := mul_le_mul_of_nonneg_left (hcF A hAl).2 𝒞.g_pos.le
    linarith only [h1]
  have hrow := rowF_mono hG (hS R₀) hrM hCbd hy0 hyx
  have hLr : 0 ≤ Lr (hS R₀) := (Lr_pos (hS R₀)).le
  have hCul : 0 ≤ Cul (hS R₀) rM := by unfold Cul; positivity
  have hbr0 : 0 ≤ 1 + 2 * Lr (hS R₀) ^ (3 : ℕ) *
      LAc.Cbr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM :=
    add_nonneg zero_le_one (mul_nonneg (by positivity) hCbr)
  have hbd0 : 0 ≤ 1 + 2 * Lr (hS R₀) ^ (3 : ℕ) *
      LAc.Cbd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM :=
    add_nonneg zero_le_one (mul_nonneg (by positivity) hCbd)
  have hbr := mul_le_mul_of_nonneg_left hyx hbr0
  have hbd := mul_le_mul_of_nonneg_left hyx hbd0
  have hc1 := (CoreLean.WalkFamilies.c1_pos R₀ (α := 1 / 2) (δ := F.δ / 4 / 2) (by norm_num) (by positivity)).le
  have hα₀m : 0 < min α₀ am := lt_min H.α₀_pos ham0
  have hα₁m : 0 < min α₁ am := lt_min H.α₁_pos ham0
  have hNtm : 1 ≤ (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt * min (min α₀ am) (min α₁ am) := by
    have h0 : (0 : ℝ) < (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt := pow_pos (by exact_mod_cast 𝒢.S.Lpos) _
    have h := mul_le_mul_of_nonneg_left (𝒢.Nt_least.1 : ((𝒢.S.L : ℝ) ^ 𝒢.OD.Nt)⁻¹ ≤ mm) h0.le
    rw [mul_inv_cancel₀ h0.ne'] at h
    rw [min_min_min_comm, min_self, H.min_eq, min_eq_left H.mm_le]; exact h
  have k1 := (VlayerDef_eq G hG hGc hconn hN R₀ hR₀ P₀ hP₀ (hS R₀) h28 rM hrM _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl).2.2.2.2.2
    _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have k2 := k1 𝒢.S n mw hmw' hC hSh (αl₀ := αp₀) (αl₁ := αp₁) O.hD wH fH w0 f0 wT fT a₃ a₅ hmn O.σ.cset O.σ.bset 𝒞.g hj hsz.lev hsz.threeL
    (by omega) (fun c hc => (O.σ_c c).1 hc) hκp H.c₁₂_pos.le (fun C => O.pf _) (cellsOf 𝒢.S n hmn Y) (W := 𝒢.Wp) (UY) (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc d.chart) A _ rfl
    (consK12 𝒢.OD (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset)
  clear k1
  have k3 := k2 𝒢.Q hSL 𝒢.numbers.P_eq H.ϱ_le H.M_ge H.βd_le 𝒢.wide hsz.M6 hRS (𝒢.step.empty (n + 2) (by omega)) (by omega) hsz.mM1
  clear k2
  have k4 := k3 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ hr.cube C₁₇ H.C₁₇_nonneg hr.h16 O.cc gp H.gp_w
    (fun m k => (H.gp_of m k).choose_spec.2.1) (fun m k => (H.gp_of m k).choose_spec.2.2) (U₀) (FY) hα₀m hα₁m
    ((min_le_right _ _).trans ham) ((min_le_right _ _).trans ham)
    (fun j => (𝒞.cutT hE₀ j).mono (min_le_left _ _) (min_le_left _ _)) (fun _ => rfl) η hη
    (by have := hr.ct1; linarith only [this, hηC]) hNtm H.βF H.C₁₉_nonneg (show 2 ≤ 𝒢.S.L by omega) hsz.R27T hθ hsz.r12
    hsz.c1nn (show 9 ≤ 𝒢.S.L by omega) F.β_pos.le
    (show 4 * 𝒢.S.L ^ n < SequenceAverages.N0 𝒢.S by have := hsz.N4; omega) hsz.N4
  clear k3
  have k5 := k4 hsz.RM2 hsz.RMT (fun b hb => (O.σ_b b).1 hb) (by
      rw [← hy, hc1T, hSh]
      exact (mul_le_mul_of_nonneg_left hrow (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) H.C₁₉_nonneg) hc1)
        (Real.exp_pos _).le)).trans hF.ηB) hsz.RT2 hsz.RTw hsz.L3w
    (H.ccube_le.trans hQ1) (by rw [← hy, hSh]; exact (mul_le_mul_of_nonneg_left hbr (by norm_num)).trans hF.s1)
    (by
      rw [← hy, hSh]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hbr0 hy0) hbr 2) hCul)
        (by norm_num)).trans hF.s2)
    (by rw [← hy, hSh]; exact hbd.trans hF.d1)
    (by
      rw [← hy, hSh]
      exact (mul_le_mul_of_nonneg_left hrow (mul_nonneg (by norm_num) (Real.exp_pos _).le)).trans hF.d2) 
  clear k4
  have k6 := k5 hmc H.support 𝒢.nearP (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) H.RWM H.Mw_eq H.RW_eq W.ϱs
    cΓ cΓ H.cΓ_pos le_rfl H.cΓ_le F.cE_le (hFc.trans (by norm_num)) H.γ_pos F.β_pos F.β_lt hr.pos₀ hr.pos₁
    (le_min (hr.sm.trans (min_le_left _ _)) W.dl) hr.h6
  clear k5
  have k7 := k6 c W.le₀ W.le₁ q d W.z1 W.z2 W.z3 W.Jγ rfl rfl rfl rfl hAl hr.smG
    (𝔔 := QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
    (seProper_tKH _ _ _ _ _ _ _ _ _) (seProper_tKH0 _ _ _ _ _ _ _ _ _) (seProper_tKGt _ _ _ _ _ _ _ _ _) hmw3 hqG
    (fun i hi hiK => by
      obtain ⟨τ, -, rfl⟩ := Finset.mem_map.1 hiK
      simp [consK3] at hi)
  clear k6
  have k9 := k7 rfl W.m1 W.lct W.c5 W.cG W.cγ (by rw [hgN, hSh]; exact hF.d1)
    (by
      rw [hgN, hSh]
      have h1 : Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * rowF hG (hS R₀) rM
          (LAc.Cbd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) (3 * x) ≤ c₁₂ := by
        have h2 := hF.d2
        have h3 := H.c₁₂_pos
        rw [mul_assoc] at h2
        linarith only [h2, h3]
      exact h1)
  clear k7
  unfold StepObjs.LV layerValue at hcon
  exact hcon (by with_unfolding_none exact k9)

end RetainedUnit
end CoreLean

end
