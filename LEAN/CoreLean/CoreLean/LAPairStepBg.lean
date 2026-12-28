module

public import CoreLean.LAPairCrit
public import CoreLean.LAPairBg
public import CoreLean.LAPairBgCube
public import CoreLean.LAStepRep
public import CoreLean.LAVIl
public import CoreLean.LAK3Top

@[expose] public section

/-! # The potentials of the pairs of the step at the background

BALABAN_CORE.tex, `prop:localised-action`(ii), the background: if the restriction of the background to `Z`, with its real
part and the form `A' = 0`, is a representative of the space, then the potential of `Y` at the restriction of the
background to `Y` is the potential `eq:potential-background` of `Y`.
* `pair_bg`. -/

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

/-- **The potentials of the pairs of the step at the background** (see the module documentation). -/
theorem pair_bg :
    ∃ cu a₀ cdp' c₁₅ Cbc Cb Cb' : ℝ, 0 < cu ∧ 0 < a₀ ∧ 0 < cdp' ∧ 0 < c₁₅ ∧ 0 ≤ Cbc ∧ 0 ≤ Cb ∧ 0 ≤ Cb' ∧
    ∀ (F : WalkNums) (c₁₂ C₁₉ : ℝ), 0 < c₁₂ → 0 ≤ C₁₉ → ∃ crl' : ℝ, 0 < crl' ∧
    ∀ {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
      {hj : n < 𝒢.S.k} {γ B a₃ a₅ αb C₁₇ αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {m₁ R₁ : ℕ} {CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁ : ℝ}
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am α₀ α₁),
      cQ ≤ cu → am ≤ a₀ → 0 < am → cdp ≤ cdp' → crl ≤ crl' →
      RegularOn 𝒢.S hG 𝒢.W 𝒢.D.U 𝒢.Q.P.aV0 →
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k})
        (q q' : PairOn (N := N) 𝒢.S (cube0 𝒢.S m k.1)) U A', q.1 = q'.1 →
        (gp m k).h q U A' = (gp m k).h q' U A' ∧ (gp m k).w q U A' = (gp m k).w q' U A') →
      (∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}) q U A',
        (gp m k).h q U A' = (O.gg m k).h q U A' ∧ (gp m k).w q U A' = (O.gg m k).w q U A') →
    ∀ {ρ : RefNumbers} {E₀ : ℝ} (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀),
      ∀ (η : ℝ), 0 < η → 6 * η < c₁₅ * mm →
      LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM * η ≤ 1 / 2 →
    ∀ (A : 𝒢.Fld), (∀ μ x, A μ x ∈ G.lieC) →
      (∀ x, 0 ≤ x → x ≤ 3 * (𝒞.g * ‖A‖) → ∀ C ∈ ({Cb, Cb'} : Set ℝ),
        StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (F.δ / 4) c₁₂ C₁₉ (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc C η
          (crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ)))) x) →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (Y Z : Set 𝒢.Tr), 𝒢.ZCond Z →
      𝒢.YIn Y Z → ∀ U K ψ p, 𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z αp₀ αp₁ (𝒢.bg Z) U 0 K ψ p →
      𝒞.args Y Z (𝒢.bg Z) U →
      (pairPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y (𝒢.bg Y)).V A =
        (bgPot O hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ Y).V A := by
  obtain ⟨cQ₁, Kf, cmf, am₁, c₁₅, Cbc, Cb, hcQ₁, hKf, hcmf, ham₁, hc₁₅, hCbc, hCb, HREP⟩ :=
    pairPot_rep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  obtain ⟨cdp', hcdp', HC⟩ := exists_stepChoice G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  obtain ⟨cq, Cb', hcq, hCb', HD⟩ := rows_bound G hGc hN (hS R₀) h28 rM hrM
  obtain ⟨c₀q, Kq, cmq, cQq, CJ₁q, CJ₂q, CdJq, hc₀q, hcmq, -, -, -, -, -, hKq, HR⟩ :=
    remainder_local G hG hGc hconn hN (hS R₀) h28 rM hrM
  obtain ⟨-, haL, -, hcrL, -, hcdL, -⟩ := LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) rfl rfl rfl rfl rfl rfl rfl
  change 0 < LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at haL
  change 0 < LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at hcrL
  change 0 < LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at hcdL
  obtain ⟨-, -, hLP⟩ := LAc.choose2' (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl
  obtain ⟨-, hCL⟩ := LAc.choose1' (chart_lieC G hG hGc hconn R₀ P₀ hP₀) rfl
  obtain ⟨cu, hcu0, hcu1, hcu2, hcu3, hcu4, hcu5⟩ : ∃ cu : ℝ, 0 < cu ∧ cu ≤ cQ₁ ∧ cu ≤ c₀q ∧ cu ≤ cq ∧
      cu ≤ min (LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM)
        (LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) ∧
      cu ≤ 1 / 256 :=
    ⟨min (min cQ₁ c₀q) (min cq (min (min _ _) (1 / 256))),
      lt_min (lt_min hcQ₁ hc₀q) (lt_min hcq (lt_min (lt_min hcrL hcdL) (by norm_num))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  refine ⟨cu, min am₁ _, cdp', c₁₅, Cbc, Cb, Cb', hcu0, lt_min ham₁ haL, hcdp', hc₁₅, hCbc, hCb, hCb', ?_⟩
  intro F c₁₂ C₁₉ hc₁₂ hC₁₉
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  obtain ⟨crq, hcrqE⟩ : ∃ x, x = crl₀ Kq cmq hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 := ⟨_, rfl⟩
  have hcrq : 0 < crq := hcrqE ▸ crl₀_pos (zero_le_one.trans hKq) hcmq hG hrM R₀ hc₁₂ hC₁₉ hθ one_pos le_rfl
  refine ⟨min (crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0) crq,
    lt_min (crl₀_pos (zero_le_one.trans hKf) hcmf hG hrM R₀ hc₁₂ hC₁₉ hθ one_pos le_rfl) hcrq, ?_⟩
  intro ν κ mm aV0 aV1 B₃ εBF cloc k n mM 𝒢 mw hmw' hC hj γ B a₃ a₅ αb C₁₇ αp₀ αp₁ ΩD hWD O gp m₁ R₁ CS δ₀ cQ crl cΓ c₁₁ cdp am
    α₀ α₁ H hcQ ham ham0 hcdp hcrl hreg hgJ hgb ρ E₀ 𝒞 hE₀ η hη hη6 hηC A hAl hF hmc hRS hmn Y Z hZ hY Ur K ψ p hrep hargs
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
  have hF256 : F.ccube ≤ 1 / 256 := hFu.trans hcu5
  have hmw3 : 3 ≤ mw := (Nat.pow_le_pow_iff_right (by omega : 1 < 𝒢.S.L)).1 hsz.L3w
  have hle := carrier_le_complexified G hGc hconn
  have hx0 : 0 ≤ 𝒞.g * ‖A‖ := mul_nonneg 𝒞.g_pos.le (norm_nonneg _)
  have hgn : ‖((𝒞.g : ℝ) : ℂ)‖ = 𝒞.g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos 𝒞.g_pos]
  have hgA : ‖((𝒞.g : ℝ) : ℂ) • A‖ = 𝒞.g * ‖A‖ := by rw [norm_smul, hgn]
  have hcO := fun c hc => (O.σ_c c).1 hc
  have hbO := fun b hb => (O.σ_b b).1 hb
  have hU : Yc = Y := cubesOf_cellsOf hmn hY.1.isCubeUnion
  have hcu : IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) Yc := by rw [hU]; exact hY.1.isCubeUnion
  have hYZ : Yc ⊆ Z := hU.le.trans (Set.subset_union_left.trans hY.2)
  have hF1 := hF _ hx0 (by linarith only [hx0])
  -- the potential at the representative
  obtain ⟨c, hcU, hcA, hcK, hcψ, hcp, hlie⟩ := HC (H.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM le_rfl hcdp le_rfl)
    hmc hRS hmn hZ hY hrep
  have h1 := (HREP (H.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (hcQ.trans hcu1) le_rfl (ham.trans (min_le_left _ _)))
    (hcrl.trans (min_le_left _ _)) 𝒞 hE₀ η hη hη6 hηC A hAl (hF1 _ (Or.inl rfl)) hmc hRS hmn Y Z hZ hY (𝒢.bg Z) c hlie (hcU ▸ hargs)
    (fun _ => 1) (fun _ => G.carrier.one_mem) (Or.inr (Or.inl fun _ => rfl))).1
  rw [gaugePair_one, adField_one] at h1
  have hbg : restrictPairTo 𝒢.S Z Y (𝒢.bg Z) = 𝒢.bg Y :=
    restrictPairTo_currentPair hG (Set.subset_union_left.trans hY.2) 𝒢.D.U
  rw [hbg] at h1
  have h2 := PV_eq G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H (hcQ.trans hcu4) (hcQ.trans hcu5) ham0
    (ham.trans (min_le_right _ _)) 𝒞 hE₀ hη hηC hAl (hF1 _ (Or.inl rfl)) hmc hRS hmn hZ hY c
  refine h1.trans (h2.trans ?_)
  -- the critical configuration at the background (`lem:layer-pair`(iii))
  have hq1 := rep_layer_hyps_S 𝒢.S 𝒢.Q n hj hmc hRS hYZ hr.pos₀.le c.rep
  obtain ⟨hUG, hA'l, hPl, hA0, hrepc⟩ := hq1
  have hq2 := hCL 𝒢.S n 𝒢.Q hSL hSN H.ϱ_le hj hRS hmc H.M_ge Yc hcu _ (RetainedSmallField.layerSupport_self _ _) αp₀ αp₁ hr.pos₀ hr.pos₁ hr.smG
    _ _ _ hUG hA'l (funext fun b => (hrepc b).symm) hPl hA0 c.chart
  obtain ⟨-, hUYG, -⟩ := hq2
  have hq3 := hLP 𝒢.S n 𝒢.Q hSL hSN H.ϱ_le hj hΩ2 hRS hmc H.M_ge Yc hcu _ (RetainedSmallField.layerSupport_self _ _) αp₀ αp₁ hr.pos₀ hr.pos₁
    (hr.sm.trans (min_le_left _ _)) _ _ _ hUG hA'l (funext fun b => (hrepc b).symm) hPl hA0
  obtain ⟨-, -, hIII, -⟩ := hq3
  have hcA0 : ∀ b, c.A'X b = 0 := fun b => by rw [hcA]; rfl
  have hUxb : ∀ b, c.Ux b = 𝒢.D.U b.val.1 b.val.2 := fun b => by
    have h := c.rep.rep b
    rw [hcA0 b, smul_zero, expU_zero, one_mul] at h
    exact h.symm
  have hax : IsAxialGauge 𝒢.S 𝒢.D.U := WalkFamilies.isAxialGauge_of_inAxialGauge_oneC 𝒢.S
    (RetainedVariational.inAxialGauge_oneC_of_axialOnBlock 𝒢.S 𝒢.D.U 𝒢.D.axial)
  have hfm : formValue 𝒢.S Z c.A'X = 0 := by
    funext μ x; unfold formValue; split_ifs
    · exact hcA0 _
    · rfl
  have hUr : ∀ b, restrictSupport _ _ (supportedConfigValue 𝒢.S (fineSet 𝒢.S Z) c.Ux) b =
      restrictSupport _ (SeqDom.ef (retainedBaseReblock (localisedSeq 𝒢.S 𝒢.Q.P.m₁ 𝒢.Q.mc (n + 1) Yc hj hmc hRS) 𝒢.Q.P.m₁
        𝒢.Q.m₁_le (retained_base_cells 𝒢.Q.m₁_le)) ⁻¹' Yc) 𝒢.D.U b := fun b => by
    have hb : b.val ∈ supportBondSet 𝒢.S (fineSet 𝒢.S Z) := ⟨hYZ b.2.1, hYZ b.2.2⟩
    show supportedConfigValue 𝒢.S (fineSet 𝒢.S Z) c.Ux b.val.1 b.val.2 = 𝒢.D.U b.val.1 b.val.2
    unfold supportedConfigValue
    exact (dite_eq_left hb).trans (hUxb ⟨b.val, hb⟩)
  have hYW : (SeqDom.ef (retainedBaseReblock (localisedSeq 𝒢.S 𝒢.Q.P.m₁ 𝒢.Q.mc (n + 1) Yc hj hmc hRS) 𝒢.Q.P.m₁
      𝒢.Q.m₁_le (retained_base_cells 𝒢.Q.m₁_le)) ⁻¹' Yc) ⊆ 𝒢.W := fun x hx =>
    𝒢.near x (𝒢.S.ef x) (𝒢.S.Ω_anti (Nat.succ_le_succ (Nat.zero_le n)) (hZ.2.2.sub (hYZ hx)))
      ((dist_self _).trans_le (gridSide_pos (S := 𝒢.S) 𝒢.S.mM 1).le)
  have hq4 := hIII 𝒢.D.U 𝒢.W 𝒢.near hYW hreg (𝒢.critical (by have := hsz.M6; omega) hsz.RM2) hax (funext hUr)
    (fun b => congrFun (congrFun hfm b.val.1) b.val.2) c.chart
  obtain ⟨hcr, htr⟩ := hq4
  have hVU := chart_facts_of_eq c.chart ((funext fun b => (hrepc b).symm : _ = supportMove _ _).trans
    ((congrArg (supportMove _) (funext fun b : supportBondSet _ _ =>
    (congrFun (congrFun hfm b.val.1) b.val.2 : _ = (0 : Mat)))).trans (supportMove_zero _)))
  have hside : gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n = piSide (S := TT) 𝒢.S.mM n := GridMaps.gridSide_eq_piSide ..
  rw [hside] at hcr htr
  -- the background quadruple and the pair of `q₁`
  have hq5 := pair_crit G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H hF256 hmc hRS hmn hZ hY c
  obtain ⟨hcJ, hcA2, hcT, -, hcF⟩ := hq5
  have hcA3 : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      ((TT).ef ⁻¹' tildeNeg (TT) (piSide (S := TT) 𝒢.S.mM n) 2 Yc)
      (Quad.move (S := TT) (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart) (0, 0, 0,
        critP (TT) hG ((TT).ef ⁻¹' Yc) (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart))) := by
    rw [show Quad.move (S := TT) (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart) (0, 0, 0,
      critP (TT) hG ((TT).ef ⁻¹' Yc) (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart)) = _ from
      quad_eq_move (T := TT) ⟨chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart, 0, 0, critP (TT) hG
        ((TT).ef ⁻¹' Yc) (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart)⟩]
    exact hcA2
  have hadm := pair_adm G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H hF256 hmc hRS hmn hZ hY c
  have hpU : ∀ μ x, x ∈ (TT).ef ⁻¹' Yc → x + unit _ μ ∈ (TT).ef ⁻¹' Yc →
      pairConfig 𝒢.S (𝒢.bg Z) μ x = 𝒢.D.U μ x := fun μ x h1 h2 =>
    support_config_value_on 𝒢.S (fineSet 𝒢.S Z) 𝒢.D.U μ x ⟨hYZ h1, hYZ h2⟩
  have hbU : Quad.move (S := TT) 𝒢.D.U (bgV hG (TT) 𝒢.D.U) = ⟨𝒢.D.U, 0, 0, current (aC (TT)) hG 𝒢.D.U⟩ := move_bgV hG (TT) _
  have hbS : Quad.move (S := TT) (pairConfig 𝒢.S (𝒢.bg Z)) (bgV hG (TT) 𝒢.D.U) =
      ⟨pairConfig 𝒢.S (𝒢.bg Z), 0, 0, current (aC (TT)) hG 𝒢.D.U⟩ :=
    quad_eq_move (T := TT) ⟨pairConfig 𝒢.S (𝒢.bg Z), 0, 0, current (aC (TT)) hG 𝒢.D.U⟩
  have hadmb := O.bg.adm.mono (Set.subset_univ ((TT).ef ⁻¹' Yc))
  have hEq : (Quad.move (S := TT) (pairConfig 𝒢.S (𝒢.bg Z)) (bgV hG (TT) 𝒢.D.U)).EqOn
      (Quad.move (S := TT) 𝒢.D.U (bgV hG (TT) 𝒢.D.U)) ((TT).ef ⁻¹' Yc) := quad_move_eqOn _ hpU
  have hadmS := admissible_QXT_eqOn G F.ccube F.cE F.RX γ F.β hadmb hEq
  -- the first two terms
  have hrsB : rStarRL Kq cmq hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0 (2 ^ (10 : ℕ) * κ) =
      crq * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) := by
    unfold rStarRL; rw [crlRL_eq Kq cmq hG rM 𝒢.L_eq, hcrqE]
  have hcm := mul_le_mul_of_nonneg_right (hcrl.trans (min_le_right _ _))
    (Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))).le
  have hq6 := HR 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) hsz.w22
    (fun q => qXT_zero_sub (hFu.trans hcu2) q) (qXT_localDomains hG (F.cE_le.trans hF256) F.cE_le hF256 F.RX γ F.β) O.pf
    hκp0 (by omega) hsz.RM2 hsz.RMT hθ hsz.r14 hC₁₉ hsz.M6 hsz.w66 hsz.mM1 hsz.LRM hsz.RM1 hsz.exp8 hκ2 rfl hc₁₂ one_pos
    (le_refl (0 : ℝ)) (hrsB ▸ H.γ_le.trans hcm) hmn 𝒞.g 𝒞.g_pos
  obtain ⟨-, -, -, hloc, -⟩ := hq6
  have hgr : ‖((𝒞.g : ℝ) : ℂ) • A‖ < rStarRL Kq cmq hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0
      (2 ^ (10 : ℕ) * κ) := by
    rw [hrsB, hgA]; exact (hF1 _ (Or.inl rfl)).lt.trans_le hcm
  have hq7 := hloc (pairConfig 𝒢.S (𝒢.bg Z)) 𝒢.D.U (bgV hG (TT) 𝒢.D.U) (bgV hG (TT) 𝒢.D.U) O.bg.lie O.bg.lie
    O.bg.skew O.bg.skew O.σ.cset O.σ.bset hcO hbO (cellsOf 𝒢.S n hmn Y) hadmS hadmb (hEq.mono Set.inter_subset_left) A A hgr hgr
    (fun _ _ _ _ => rfl)
  obtain ⟨e1, e2⟩ := hq7
  -- the rows at the background and at the critical quadruple
  have hrow : ∀ (W : Set (Site (SequenceAverages.N0 (TT)))) (U : Config N (SequenceAverages.N0 (TT))) v,
      WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β) W
        (Quad.move (S := TT) U v) → ∀ X : 𝒢.Fld, ‖X‖ ≤ 3 * ‖A‖ → ∀ C σ : Finset (Tor (ellT (TT).L (TT).mT)),
      YSigma (S := TT) 𝒢.S.mM n (centreYc 𝒢.S n mw hmw' hC C) ↑σ ⊆ W →
      16 * Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * retainedTripleSetLayerNorm (S := TT)
        (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n mw hmw' hC C) ↑σ) (fun _ => 1)
        (rowsOf (ZSigma O.hD 𝒢.S.mM n (centreYc 𝒢.S n mw hmw' hC C) ↑σ)
          (rowsQ 𝒢.S n mw hmw' hC hG O.σ.cset O.σ.bset rM 𝒞.g (Quad.move (S := TT) U v) X)) ≤ c₁₂ := by
    intro W U v had X hX C σ hσ
    have hgX : ‖((𝒞.g : ℝ) : ℂ) • X‖ = 𝒞.g * ‖X‖ := by rw [norm_smul, hgn]
    have hf := hF (𝒞.g * ‖X‖) (mul_nonneg 𝒞.g_pos.le (norm_nonneg _))
      (by have := mul_le_mul_of_nonneg_left hX 𝒞.g_pos.le; linarith only [this]) Cb' (Or.inr rfl)
    obtain ⟨y, hy⟩ : ∃ y, y = 𝒞.g * ‖X‖ := ⟨_, rfl⟩
    rw [← hy] at hf hgX
    have hb2 := hf.b2
    have h := HD 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) _
      (fun q => qXT_zero_sub (hFu.trans hcu3) q) U v (had.mono hσ) O.σ.cset O.σ.bset hcO hG 𝒞.g
      (2 ^ (10 : ℕ) * κ + 1 / 2) (c₁₂ / 16) X (by rw [hgX, hSh]; exact hf.b1)
      (by rw [hgX, hSh]; linarith only [hb2])
    linarith only [h]
  -- the constituents
  refine Eq.trans (VpairQ_background 𝒢.S n mw hmw' hC O.hD (seProper_tKH _ _ _ _ _ _ _ _ _)
    (seProper_tKH0 _ _ _ _ _ _ _ _ _) (seProper_tKGt _ _ _ _ _ _ _ _ _) hmw3 a₃ a₅ hG hmn O.σ.cset O.σ.bset rM 𝒞.g _ _
    (Quad.move (S := TT) 𝒢.D.U (bgV hG (TT) 𝒢.D.U)) _ _ (consK3 𝒢.S n) ?_ _ _ _
    (consKf (S := 𝒢.S) hG 𝒢.Q 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ 𝒢.D.U
      (bgHc 𝒢.Q (Nat.succ_le_of_lt hj) O.gg 𝒢.D.U) (bgΘc 𝒢.Q (Nat.succ_le_of_lt hj) O.gg 𝒢.D.U)) _ A _ ?_ ?_ ?_ ?_
    (W := (TT).ef ⁻¹' Yc) (Wa := (TT).ef ⁻¹' Yc) ?_ hadm ?_ (fun _ _ _ _ h => h) subset_rfl ?_ ?_ ?_ ?_) (add_assoc _ _ _)
  · -- `K₃` and `K₁₂` are disjoint
    intro i hi
    obtain ⟨x, -, rfl⟩ := Finset.mem_map.1 hi
    exact GridMaps.WGrid.not_inr_mem_consK12 _ _ _
  · -- the constituents of the third kind
    intro Y₀ hY₀ hYe
    have hYsub : Y₀ ⊆ cellsOf 𝒢.S n hmn Y := hYe ▸ sub_enl2Cells 𝒢.S n mw hmw' hC hmn (Finset.mem_powerset.2 hY₀)
    have hstep : StepCubes.stepSide 𝒢.S n = 𝒢.side := by
      show (𝒢.S.L : ℝ) ^ 𝒢.S.mM * _ = ((𝒢.S.L ^ 𝒢.S.mM : ℕ) : ℝ) * _
      rw [Nat.cast_pow]
    refine Finset.ext fun i => ?_
    rw [Finset.mem_filter, Finset.mem_filter]
    refine and_congr_left fun hi => ⟨fun h => (Finset.mem_filter.1 h).1, fun h => ?_⟩
    refine consK3_top_of_sub 𝒢.S n mw hmw' hC hj hRS hΩ2 𝒢.wide hmn (Λs := Z) (fun y x hx hyx w hw => ?_) i h
      fun c hc x hx => hYZ (Set.mem_iUnion₂.2 ⟨c, hYsub (hi hc), hx⟩)
    rw [hstep] at hyx ⊢
    exact hZ.2.2.margin x hx y hyx w hw
  · -- the fourth terms
    refine hcube_bg 𝒢.S n mw hmw' hC O.hD _ _ _ _ _ _ a₃ a₅ hG hmn O.σ.cset O.σ.bset rM 𝒞.g hj hsz.lev hsz.threeL
      (by omega) hcO hκp0 hc₁₂.le (seProper_tKH _ _ _ _ _ _ _ _ _) (seProper_tKH0 _ _ _ _ _ _ _ _ _)
      (seProper_tKGt _ _ _ _ _ _ _ _ _) hmw3 (fun C => O.pf _) 𝒢.Q hRS hΩ2 (by omega) 𝒢.OD _ _ O.cZ gp O.gg hgJ hgb
      (cellsOf 𝒢.S n hmn Y) (critRegion_self 𝒢.S n mw hmw' hC O.hD F.RW hj.le hsz.mM1 hmn _) _ _ 𝒢.D.U _ hUYG
      (fun μ x h1 h2 => hcr μ x ⟨h1, h2⟩)
      (fun μ x h1 h2 => ?_) (fun μ x _ _ => congrFun (congrFun hVU.1 μ) x) _ ?_ ?_ ?_ ?_ ?_ A _ ?_ ?_ _
    · have e : chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc c.chart = chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart :=
        hVU.2.symm
      rw [e]; exact hcr μ x ⟨h1, h2⟩
    · rw [hbU]
      exact ⟨fun μ x => hle (hreg.1 μ x), fun μ ν x => (neg_zero : -(0 : Mat) = 0).symm⟩
    · rw [hbU]
    · intro μ x _
      exact congrFun (congrFun O.bg.curr μ) x |>.trans (by rw [O.bg.conf])
    · exact hcA3
    · exact O.bg.adm.mono (Set.subset_univ _)
    · intro μ z hz
      have e : 𝒢.S.ef (SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n z) = levelPoint 𝒢.S n z := levelPoint_ups 𝒢.S hj.le z
      show Ad (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart (SFCov.ups (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k n z)) (A μ z) =
        A μ z
      exact (congrArg (fun T : GLN => Ad T (A μ z)) (htr _ (show 𝒢.S.ef _ ∈ _ by rw [e]; exact hz))).trans (Ad_one _)
    · intro C σ' hσ
      exact hrow _ _ _ hcA3 _ (hcF A hAl).2 C (finT σ') hσ
  · -- `q₁` has values in `G^c`
    refine ⟨fun μ x => ?_, c.skew⟩
    show pairConfig 𝒢.S (𝒢.bg Z) μ x ∈ G.complexified
    unfold pairConfig supportedConfigValue
    split_ifs with h
    · exact hle (hreg.1 μ x)
    · exact G.complexified.one_mem
  · exact fun μ ν x => (neg_zero : -(0 : Mat) = 0).symm
  · exact hbS ▸ hadmS
  · -- the second entries
    intro μ x hx
    have hx' : RetainedSmallField.IsInteriorBond 𝒢.S (fineSet 𝒢.S Z) μ x :=
      CoreLean.RetainedSmallField.interior_mono 𝒢.S (fun y hy => hYZ hy) hx
    have h3 := WalkFamilies.q1_current_interior hG 𝒢.S (𝒢.bg Z) c.Ux c.K c.ψ c.p c.div μ x hx'
    have h4 : formValue 𝒢.S Z (𝒢.bg Z).2 μ x = current (aC 𝒢.S) hG 𝒢.D.U μ x := dite_eq_left hx'.1
    have h5 : Ds2 (aC 𝒢.S) (pairConfig 𝒢.S (𝒢.bg Z)) 0 μ x = 0 :=
      congrFun (congrFun (WalkFamilies.Ds2_zero _ _) μ) x
    have h6 : D0 (aC 𝒢.S) (pairConfig 𝒢.S (𝒢.bg Z)) 0 μ x = 0 :=
      congrFun (congrFun (WalkFamilies.D0_zero _ _) μ) x
    refine h3.trans (h4.trans ?_)
    show _ = Ds2 (aC 𝒢.S) (pairConfig 𝒢.S (𝒢.bg Z)) 0 μ x + D0 (aC 𝒢.S) (pairConfig 𝒢.S (𝒢.bg Z)) 0 μ x +
      current (aC 𝒢.S) hG 𝒢.D.U μ x
    rw [h5, h6, add_zero, zero_add]
  · -- the functions of the constituents of the first two kinds
    intro i hi hiY
    refine (consKfP_congr_restrict 𝒢.S n mw hmw' hC hG 𝒢.Q 𝒢.OD _ _ O.cZ hmn (Z := Set.univ) (q := 𝒢.bg Set.univ)
      ((restrictPairTo_currentPair hG (Set.subset_univ _) 𝒢.D.U).trans (restrictPairTo_currentPair hG hYZ 𝒢.D.U).symm)
      i hiY).trans ?_
    refine consKfP_bg hG 𝒢.Q 𝒢.OD _ _ O.cZ (Z := Set.univ) 𝒢.D.U _ _ _ _ i (fun m kk h => ?_)
      (fun _ _ _ _ _ => Set.subset_univ _) (fun _ _ _ _ _ _ _ => ⟨trivial, trivial⟩)
    exact GridMaps.WGrid.not_inr_mem_consK12 _ _ _ (h ▸ hi)
  · exact (congrArg (fun Φ => O.PVg hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) Φ A) hbS.symm).trans e1
  · exact (congrArg (fun Φ => VJQ 𝒢.S n mw hmw' hC hG O.σ.cset O.σ.bset rM 𝒞.g (rUnion 𝒢.S n) Φ (cellsOf 𝒢.S n hmn Y) A)
      hbS.symm).trans e2
  · -- the terms of the constituents of the first two kinds
    intro i hi hiY
    have hKi := fun X => consKfP_formP 𝒢.S n mw hmw' hC hG 𝒢.Q 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ
      (fun X => currentPair 𝒢.S hG X 𝒢.D.U) 𝒢.D.U (bgHc 𝒢.Q (Nat.succ_le_of_lt hj) O.gg 𝒢.D.U)
      (bgΘc 𝒢.Q (Nat.succ_le_of_lt hj) O.gg 𝒢.D.U) hj hRS hΩ2 (by omega) hmn i X
    rw [← consKf_eq_consKfP] at hKi
    refine (congrArg (fun Φ => consTQ 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn (consCc 𝒢.S n mw hmw' hC hmn i)
      O.σ.cset O.σ.bset rM 𝒞.g Φ _ (cellsOf 𝒢.S n hmn Y \ consCc 𝒢.S n mw hmw' hC hmn i) A) hbS.symm).trans ?_
    exact consTQ_U_loc 𝒢.S n mw hmw' hC O.hD _ _ _ _ _ _ a₃ a₅ hG hmn O.σ.cset O.σ.bset rM 𝒞.g hj hsz.lev hsz.threeL
      (by omega) hcO hκp0 hc₁₂.le _ (cellsOf 𝒢.S n hmn Y) _ hiY Finset.sdiff_subset (O.pf _) _ _ _ O.bg.lie O.bg.skew Yc
      subset_rfl hpU hadmb A
      (fun _ => hrow _ _ _ hadmb A (by linarith only [norm_nonneg A]) _ _
        (GridMaps.ySigma_sub_cells (T := TT) 𝒢.S.mM n hiY (GridMaps.finT_liftF_sub.trans Finset.sdiff_subset)))
      (Set.biUnion_subset_biUnion_left fun x hx => hiY hx) _ hKi

end RetainedUnit
end CoreLean

end
