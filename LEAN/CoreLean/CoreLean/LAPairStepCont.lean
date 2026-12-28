module

public import CoreLean.LAStepRep
public import CoreLean.LAPairBounds
public import CoreLean.LAIVPair

@[expose] public section

/-! # The continuity in the couplings of the potentials of the pairs of the step

BALABAN_CORE.tex, `prop:localised-action`(iv) at the real representatives of (ii): the potential of `Y` at a pair with a
real representative is continuous in the couplings. The pair is fixed, so that the potential is the function `PV` of the
given representative (`pairPot_rep`) for all couplings near the given ones, and this function is continuous
(`localised_action_iv_pair`).
* `pair_cont`. -/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
  (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (hR₀ : 28 ≤ R₀.L)
  (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (h28 : 28 ≤ 2 * hS R₀ + 1) (rM : ℝ) (hrM : 0 < rM)

local notation "Cdl" => LAc.Cdl G hG hGc hconn R₀ hR₀ P₀ hP₀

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

/-- **The continuity in the couplings of the potential of a pair** (see the module documentation). -/
theorem pair_cont (hsimple : SimpleLie hG) (ρ : RefNumbers) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀) (hρδ : 0 < ρ.δ₆)
    (hρt : 0 < ρ.Ct) (hρs : 1 ≤ ρ.Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct) {βd : ℝ}
    (hβ0 : 0 < βd) (hβb : βd ≤ P₀.βb) (hβ1 : βd ≤ 1) :
    ∃ cu a CS' CE δE cdp' c₁₅r Cbc Cbr : ℝ, 0 < cu ∧ 0 < a ∧ a ≤ 1 ∧ 0 < CE ∧ 0 < δE ∧ 0 < cdp' ∧ 0 < c₁₅r ∧ 0 ≤ Cbc ∧
      0 ≤ Cbr ∧
    ∀ F : WalkNums, F.β = βd → ∀ c₁₂ C₁₉ C₁₇ : ℝ, 0 < c₁₂ → 0 ≤ C₁₉ → 0 ≤ C₁₇ →
    ∃ crl' c₁₁' : ℝ, 0 < crl' ∧ 0 < c₁₁' ∧ ∀ κ : ℝ, kappaL ≤ κ → ∀ mm : ℝ, 0 < mm → mm ≤ a →
    ∃ εf₀ : ℝ, 0 < εf₀ ∧ ∀ εf : ℝ, 0 < εf → εf ≤ εf₀ →
    ∀ mM : ℕ, CE * Real.exp (-(δE * (R₀.L : ℝ) ^ mM)) ≤ mm → ∀ α₀ α₁ E₀ : ℝ, 1 ≤ E₀ →
    ∀ {ν : SettingNumbers} {aV0 aV1 B₃ εBF cloc : ℝ} {k n : ℕ}
      {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM}
      {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw}
      {hj : n < 𝒢.S.k} {γ B a₃ a₅ αb αp₀ αp₁ : ℝ}
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇}
      {gp : ∀ (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S m) // IsGood 𝒢.S m k}),
        CubeGauge 𝒢.Q m (Nat.lt_of_lt_of_le m.2 (Nat.succ_le_of_lt hj)) k.1 (2 * Cdl * (αp₀ + αp₁)) (Cdl * αp₁)
          (baseSite 𝒢.S m k.1)}
      {m₁ R₁ : ℕ} {CS cQ crl cΓ c₁₁ cdp am : ℝ}
      (_ : PairStep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM O gp m₁ R₁ CS P₀.δ cQ crl cΓ c₁₁ cdp am α₀ α₁),
      CS' ≤ CS → cQ ≤ cu → crl ≤ crl' → c₁₁ ≤ c₁₁' → cdp ≤ cdp' → 0 < am → am ≤ a →
    ∀ {Pm : Type} [TopologicalSpace Pm] (𝒞 : Pm → StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀), Couplings.Cont 𝒢 𝒞 →
      ∀ (x₀ : Pm) (η : ℝ), 0 < η → 6 * η < c₁₅r * mm →
      LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM * η ≤ 1 / 2 →
      (∀ x : ℝ, 0 ≤ x → x ≤ εf → StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (F.δ / 4) c₁₂ C₁₉
        (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc Cbr η (crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ)))) x) →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (Y : Set 𝒢.Tr), Y.Nonempty →
    ∀ Z : Set 𝒢.Tr, 𝒢.ZCond Z → 𝒢.YIn Y Z →
    ∀ (q' : PairOn (N := N) 𝒢.S Z) (U : SupportedConfig 𝒢.S (fineSet 𝒢.S Z) N)
      (A' : XBonds 𝒢.S Z → Mat) (K : Form2 N (SequenceAverages.N0 𝒢.S)) (ψ : Form0 N (SequenceAverages.N0 𝒢.S))
      (p : Form1 N (SequenceAverages.N0 𝒢.S)),
      𝒢.StepRep 𝒢.Q.Br 𝒢.Q.one_le_Br Z αp₀ αp₁ q' U A' K ψ p →
      (∀ x, (𝒞 x).args Y Z q' U) →
    ∀ A : 𝒢.Fld, (∀ μ x, A μ x ∈ G.lieC) → (𝒞 x₀).g * ‖A‖ < εf →
      ((∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) →
      ContinuousAt (fun x => (pairPot O gp hmc hRS hmn (𝒞 x).g (fun j => ((𝒞 x).cutT hE₀ j).E) (𝒞 x).cutβ αp₀ αp₁ ((𝒞 x).args Y) Y
        (restrictPairTo 𝒢.S Z Y q')).V A) x₀) ∧
      -- the linearity in the old terms and the coefficients
      ∀ (s : Finset Pm) (c : Pm → ℂ), (∀ x ∈ s, (𝒞 x).g = (𝒞 x₀).g) → ∑ x ∈ s, c x = 0 →
        (∀ j, 1 ≤ j → j ≤ n → ∀ X, ∀ q, ∀ z ∈ 𝒢.S.TL j ∩ X, ∑ x ∈ s, c x * ((𝒞 x).T j).E X q z = 0) →
        (∀ j, 1 ≤ j → j ≤ n → ∑ x ∈ s, c x * ((𝒞 x).β j : ℂ) = 0) →
        ∑ x ∈ s, c x * (pairPot O gp hmc hRS hmn (𝒞 x).g (fun j => ((𝒞 x).cutT hE₀ j).E) (𝒞 x).cutβ αp₀ αp₁ ((𝒞 x).args Y) Y
        (restrictPairTo 𝒢.S Z Y q')).V A = 0 := by
  have hLp := R₀.Lpos
  have hL1 : (1 : ℝ) < (R₀.L : ℝ) := by exact_mod_cast (show 1 < R₀.L by omega)
  have hP₀δ : 0 < P₀.δ := P₀.δ_pos
  obtain ⟨-, haL, -, hcrL, -, hcdL, -⟩ := LAc.choose7' (VpairQ_fourth_concrete4 G hG hGc hconn hN R₀
    (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) rfl rfl rfl rfl rfl rfl rfl
  change 0 < LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at haL
  change 0 < LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at hcrL
  change 0 < LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM at hcdL
  obtain ⟨-, hCdl0, -⟩ := LAc.choose2' (layerPair_ItoV_R G hG hGc hconn R₀ hR₀ P₀ hP₀) rfl rfl
  change 0 < Cdl at hCdl0
  obtain ⟨cQ₁, Kf, cmf, am₁, c₁₅a, Cbc, Cbr, hcQ₁, hKf, hcmf, ham₁, hc₁₅a, hCbc, hCbr, HREP⟩ :=
    pairPot_rep G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  obtain ⟨cdpa, hcdpa, HC⟩ := exists_stepChoice G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM
  obtain ⟨c₀r, Krl, cm, cQ₀, CJ₁, CJ₂, CdJ, cr, Cb₀, a₆, c₁₅, cζ, a₆', c₁₅', cζ', c₀, a, Cct, C, C₂₀, c₁₅'', CM, pns, hc₀r, hcm,
    hcQ, hCJ₁, hCJ₂, hCdJ, hK1, hcr, hCb₀, ha₆, hc₁₅, hcζ, ha₆', hc₁₅', hcζ', hc₀, ha, hCct, hCp, hC₂₀, hc₁₅'', hCM, HB⟩ :=
    localised_action_iv_pair G hG hGc hconn hN (hS R₀) h28 rM hrM R₀ (by omega) P₀ hP₀ hsimple hρ₆ hρC hρδ hρt hρs hPol
      βd hβ0 hβ1
  obtain ⟨cu, hcu0, hcu⟩ : ∃ cu : ℝ, 0 < cu ∧ cu ≤ cQ₁ ∧ cu ≤ c₀r ∧ cu ≤ cr ∧
      cu ≤ min (LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM)
        (LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) ∧
      cu ≤ 1 / 256 :=
    ⟨min (min cQ₁ c₀r) (min cr (min (min _ _) (1 / 256))),
      lt_min (lt_min hcQ₁ hc₀r) (lt_min hcr (lt_min (lt_min hcrL hcdL) (by norm_num))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨hcu1, hcu2, hcu3, hcu4, hcu5⟩ := hcu
  obtain ⟨as, has0, has⟩ : ∃ as : ℝ, 0 < as ∧ as ≤ a₆ ∧ as ≤ a₆' ∧ as ≤ a ∧ as ≤ ρ.a₆ ∧ as ≤ 1 / 44 ∧
      as ≤ LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM ∧ as ≤ am₁ :=
    ⟨min (min a₆ a₆') (min (min a ρ.a₆) (min (1 / 44) (min _ am₁))),
      lt_min (lt_min ha₆ ha₆') (lt_min (lt_min ha hρ₆) (lt_min (by norm_num) (lt_min haL ham₁))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))⟩
  obtain ⟨has1, has2, has3, has4, has5, has6, has7⟩ := has
  refine ⟨cu, as, C, CM, 1 / 2 * (P₀.δ / 2), cdpa, c₁₅a, Cbc, Cbr, hcu0, has0, has5.trans (by norm_num), hCM, by positivity,
    hcdpa, hc₁₅a, hCbc, hCbr, ?_⟩
  intro F hFβ c₁₂ C₁₉ C₁₇ hc₁₂ hC₁₉ hC₁₇
  subst hFβ
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  obtain ⟨crl', hcrlE⟩ : ∃ x, x = crl₀ Krl cm hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 := ⟨_, rfl⟩
  have hcrl : 0 < crl' := hcrlE ▸ crl₀_pos (zero_le_one.trans hK1) hcm hG hrM R₀ hc₁₂ hC₁₉ hθ one_pos le_rfl
  obtain ⟨crq, hcrqE⟩ : ∃ x, x = crl₀ Kf cmf hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 := ⟨_, rfl⟩
  have hcrq : 0 < crq := hcrqE ▸ crl₀_pos (zero_le_one.trans hKf) hcmf hG hrM R₀ hc₁₂ hC₁₉ hθ one_pos le_rfl
  obtain ⟨c₁₁', hc₁₁'0, hc₁₁c, hc₁₁s⟩ : ∃ c : ℝ, 0 < c ∧ c ≤ c₀ ∧ ((Cct + C) * C₁₇ + 1) * c ≤ 1 / 2 := by
    have h0 : 0 < (Cct + C) * C₁₇ + 1 := by positivity
    refine ⟨min c₀ (1 / 2 / ((Cct + C) * C₁₇ + 1)), lt_min hc₀ (by positivity), min_le_left _ _, ?_⟩
    calc _ ≤ ((Cct + C) * C₁₇ + 1) * (1 / 2 / ((Cct + C) * C₁₇ + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) h0.le
      _ = 1 / 2 := mul_div_cancel₀ _ h0.ne'
  refine ⟨min crl' crq, c₁₁', lt_min hcrl hcrq, hc₁₁'0, fun κ hκ mm hmm hmma => ?_⟩
  -- the numbers `κ`
  have hκ15 : (32768 : ℝ) ≤ κ := by unfold kappaL at hκ; norm_num at hκ; exact hκ
  have hlog1 := Real.log_two_lt_d9
  have hlog0 := Real.log_two_gt_d9
  have hmm1 : mm ≤ 1 := (hmma.trans has5).trans (by norm_num)
  obtain ⟨Nt, hNt, hLNt⟩ := exists_Nt R₀.L (by omega) hmm hmm1
  have hκB : 0 ≤ κ - 2 ^ 9 * (6 * Real.log 2 + 1) := by linarith only [hκ15, hlog1]
  -- the numbers of the rows
  have hCul : 0 ≤ Cul (hS R₀) rM := by unfold Cul; positivity
  have hLr : 0 ≤ Lr (hS R₀) := (Lr_pos (hS R₀)).le
  have ha7 : 0 < a7 (hS R₀) rM := a7_pos hrM
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ‖(G.lieCSubmodule hG).subtypeL.comp (lieCProj hG)‖ * (1 + 2 * Lr (hS R₀) ^ 3 * Cb₀) *
    (1 + 2 * Lr (hS R₀) ^ 3 * Cul (hS R₀) rM * a7 (hS R₀) rM) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hc1 := CoreLean.WalkFamilies.c1_pos R₀ (α := 1 / 2) (δ := F.δ / 4 / 2) (by norm_num) (by positivity)
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 20 * C₁₉ * R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) *
    Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  obtain ⟨Kη, hKη⟩ : ∃ K : ℝ, K = 2 * (X * W) + 1 := ⟨_, rfl⟩
  have hKη0 : 0 < Kη := by rw [hKη]; positivity
  have hrs : 0 < min crl' crq * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) := mul_pos (lt_min hcrl hcrq) (Real.exp_pos _)
  obtain ⟨εe, hεe, HE⟩ := exists_eps (K := 1 + 2 * Lr (hS R₀) ^ 3 * Cb₀)
    (P := Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * W) (b' := 2 + cζ') (L₂ := (R₀.L : ℝ) ^ 2)
    hrs ha7 (by positivity) (by positivity) hc₁₂ hKη0 (lt_min hc₁₅ hc₁₅') hCct.le hCp.le (by positivity) (sq_nonneg _) hmm
  have hCb := refCb_nonneg (C₂₀ := ρ.C₂₀) (mm := mm) hρδ hρt.le (zero_le_one.trans hρs)
  refine ⟨εe / 3, by positivity, ?_⟩
  intro εf hεf hεfle mM hmM α₀ α₁ E₀ hE₀1 ν aV0 aV1 B₃ εBF cloc k n 𝒢 mw hmw' hC hj γ B a₃ a₅ αb αp₀ αp₁ ΩD hWD O gp m₁ R₁ CS cQ crl
    cΓ c₁₁ cdp am H hCS hcQu hcrl1 hc₁₁ hcdp ham0 hama Pm _ 𝒞 hE₀ hCont x₀ η hη hη6 hηC hF hmc hRS hmn Y hYne Z hZ hYI q' U A'
    K ψ p hrep hargs A hAl hA
  obtain ⟨ε, hεE⟩ : ∃ ε, ε = 3 * εf := ⟨_, rfl⟩
  have hε : 0 < ε := by rw [hεE]; positivity
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := HE ε hε (by rw [hεE]; linarith only [hεfle])
  have hsz := H.sizes
  have hr := H.radii
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSLr : (𝒢.S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hMe : (𝒢.S.L : ℝ) ^ 𝒢.S.mM = (R₀.L : ℝ) ^ mM := by rw [hSLr, 𝒢.mM_eq]
  have hM1 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ mM := one_le_pow₀ hL1.le
  have hNtE : 𝒢.OD.Nt = Nt := by
    have h := 𝒢.Nt_least; rw [hSLr] at h; exact h.unique hNt
  have hrsA : rStarRL Krl cm hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0 (2 ^ (10 : ℕ) * κ) =
      crl' * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) := by
    unfold rStarRL; rw [crlRL_eq Krl cm hG rM 𝒢.L_eq, hcrlE]
  have he0 := (Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))).le
  have hminA := mul_le_mul_of_nonneg_right (min_le_left crl' crq) he0
  have hγm := H.γ_le.trans (mul_le_mul_of_nonneg_right hcrl1 he0)
  have hSN : 𝒢.Q.P.SameNumbers P₀ := 𝒢.numbers.P_eq
  have hΩ2 : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty (n + 2) (by omega)
  have hL28 : 28 ≤ 𝒢.S.L := hSL ▸ hR₀
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hκp0 : (0 : ℝ) < 2 ^ (10 : ℕ) * κ + 1 / 2 := by linarith only [hκ15]
  have hκ2 : (2 : ℝ) ≤ 2 ^ (10 : ℕ) * κ := by linarith only [hκ15]
  have hFu : F.ccube ≤ cu := H.ccube_le.trans hcQu
  have hF256 : F.ccube ≤ 1 / 256 := hFu.trans hcu5
  -- the old terms
  have hsmall := fun x => (𝒞 x).exists_small hGc hP₀ hsimple hρδ hρt (zero_le_one.trans hρs) hE₀1
    hPol H.ϱ_le H.M_ge hR₀ H.βd_le H.α₀_pos H.α₁_pos H.min_eq has0 has4 hmma (by linarith only [hκ15, hlog1])
  have hm1' := (hsmall x₀).1
  choose T c_u ℓr hTE hTd hcuR hℓr hβw using fun x => (hsmall x).2
  have hNtm : 1 ≤ (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt * min (min α₀ as) (min α₁ as) := by
    have h0 : (0 : ℝ) < (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt := pow_pos (by exact_mod_cast 𝒢.S.Lpos) _
    have h := mul_le_mul_of_nonneg_left (𝒢.Nt_least.1 : ((𝒢.S.L : ℝ) ^ 𝒢.OD.Nt)⁻¹ ≤ mm) h0.le
    rw [mul_inv_cancel₀ h0.ne'] at h
    rw [hm1']; exact h
  have hBβ : ∀ x j, 1 ≤ j → j ≤ n → |(𝒞 x).cutβ j| ≤ N * refCb ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs mm * ((R₀.L : ℝ) ^ mM) ^ 10 * E₀ :=
    fun x j h1 h2 => by have h := hβw x j h1 h2; rwa [hMe] at h
  -- the continuity of the cut terms and coefficients
  have hTc : ∀ j X, IsLocDomain 𝒢.S j X → ∀ z, ∀ q', (∀ x, q' ∈ (T x j).dom.set X) →
      (∀ b, q'.1 b ∈ G.carrier) → (∀ b, q'.2 b ∈ G.lie) → Continuous fun x => (T x j).E X q' z := by
    intro j X hX z q' hq' h1 h2
    have e : (fun x => (T x j).E X q' z) = fun x => ((𝒞 x).cutT hE₀ j).E X q' z := funext fun x => by rw [hTE x j]
    rw [e]
    by_cases hp : (1 ≤ j ∧ j ≤ n) ∧ z ∈ 𝒢.S.TL j ∩ X
    · have e2 : (fun x => ((𝒞 x).cutT hE₀ j).E X q' z) = fun x => ((𝒞 x).T j).E X q' z := funext fun x => ite_eq_left hp
      rw [e2]
      exact hCont.2.2.1 j hp.1.1 hp.1.2 X hX z hp.2 q' (fun x => ((hTd x j) ▸ hq' x : q' ∈ (((𝒞 x).T j).dom.mono (min_le_left α₀ as) (min_le_left α₁ as)).set X).1) h1 h2
    · have e2 : (fun x => ((𝒞 x).cutT hE₀ j).E X q' z) = fun _ => 0 := funext fun x => ite_eq_right hp
      rw [e2]; exact continuous_const
  have hdom : ∀ x x' j, (T x j).dom = (T x' j).dom := fun x x' j => by rw [hTd x j, hTd x' j, hCont.2.2.2 x x' j]
  have hβc : ∀ j, Continuous fun x => (𝒞 x).cutβ j := by
    intro j
    by_cases hp : 1 ≤ j ∧ j ≤ n
    · have e2 : (fun x => (𝒞 x).cutβ j) = fun x => (𝒞 x).β j := funext fun x => ite_eq_left hp
      rw [e2]; exact hCont.2.1 j hp.1 hp.2
    · have e2 : (fun x => (𝒞 x).cutβ j) = fun _ => 0 := funext fun x => ite_eq_right hp
      rw [e2]; exact continuous_const
  -- the radii
  have hLa := mul_le_mul_of_nonneg_left hama (Nat.cast_nonneg R₀.L : (0 : ℝ) ≤ R₀.L)
  have h6r : 6 * αp₀ ≤ 𝒢.S.L * min α₀ as := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact le_min H.six (hSLr ▸ hr.le₀.trans hLa)
  have h2r : 2 * αp₁ ≤ 𝒢.S.L * min α₁ as := by
    rw [mul_min_of_nonneg _ _ (Nat.cast_nonneg _)]
    exact le_min H.two (hSLr ▸ hr.le₁.trans hLa)
  have hαg₀ : 0 ≤ 2 * Cdl * (αp₀ + αp₁) := by have := hr.pos₀; have := hr.pos₁; positivity
  have hαg₁ : 0 ≤ Cdl * αp₁ := by have := hr.pos₁; positivity
  obtain ⟨w, hw⟩ : ∃ w, w = C₁₇ * (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁)) := ⟨_, rfl⟩
  have hw0 : 0 ≤ w := by rw [hw]; exact mul_nonneg (mul_nonneg hC₁₇ (pow_nonneg (Nat.cast_nonneg _) _)) hαg₀
  have hwc : w ≤ C₁₇ * c₁₁' := by
    have h1 : (𝒢.S.L : ℝ) ^ 𝒢.S.mM * (2 * Cdl * (αp₀ + αp₁)) ≤ c₁₁' :=
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hαg₁) (by positivity)).trans (hr.cube₁₁.trans hc₁₁)
    rw [hw, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 hC₁₇
  have hw1 : Cct * w ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hwc hCct.le
    have h2 := mul_nonneg hCp.le (mul_nonneg hC₁₇ hc₁₁'0.le)
    linarith only [h1, h2, hc₁₁s, hc₁₁'0]
  have hw2 : C * w ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hwc hCp.le
    have h2 := mul_nonneg hCct.le (mul_nonneg hC₁₇ hc₁₁'0.le)
    linarith only [h1, h2, hc₁₁s, hc₁₁'0]
  have t2 : C * (Kη * ε + w) ≤ 1 := by linarith only [q7, hw2, hmm1]
  -- the choice of the representative
  obtain ⟨c, rfl, -, -, -, -, hcl⟩ := HC (H.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM le_rfl hcdp le_rfl) hmc hRS hmn hZ hYI
    hrep
  obtain ⟨hcJ, hcA, hcT, hcC, hcF⟩ := pair_crit G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H hF256 hmc hRS hmn hZ hYI c
  have hadm := pair_adm G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H hF256 hmc hRS hmn hZ hYI c
  have hU : Yc = Y := cubesOf_cellsOf hmn hYI.1.isCubeUnion
  have hPA : ∀ x, PairArgs 𝒢.OD (T x) Yc q' c.Ux := fun x j X z hτ hX => by
    rw [hTd x j]; exact hargs x j X z hτ (hX.trans hU.le)
  have hYO : Yc ⊆ 𝒢.S.Ω (n + 1) := hU.le.trans ((Set.subset_union_left.trans hYI.2).trans hZ.2.2.sub)
  have hcO := fun c hc => (O.σ_c c).1 hc
  have hbO := fun b hb => (O.σ_b b).1 hb
  have hgn : ‖(((𝒞 x₀).g : ℝ) : ℂ)‖ = (𝒞 x₀).g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (𝒞 x₀).g_pos]
  have hCne : (cellsOf 𝒢.S n hmn Y).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h2 := cubesOf_cellsOf hmn hYI.1.isCubeUnion
    rw [h] at h2
    obtain ⟨y, hy⟩ := hYne
    rw [← h2] at hy
    simp at hy
  -- the arithmetic of the size
  have hη1 : 0 < Kη * ε := mul_pos hKη0 hε
  have hrow := rowF_le hG (hS R₀) hrM hCb₀ hε.le q2
  rw [← hW] at hrow
  have hr12 : Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * rowF hG (hS R₀) rM Cb₀ ε ≤ c₁₂ :=
    (mul_le_mul_of_nonneg_left hrow (Real.exp_pos _).le).trans (by rw [← mul_assoc]; exact q3)
  have hrη : 2 * (20 * C₁₉ * R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) * Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) *
      rowF hG (hS R₀) rM Cb₀ ε) ≤ Kη * ε := by
    rw [← hX, hKη]
    have h := mul_le_mul_of_nonneg_left hrow hX0
    linarith only [h, hε]
  have hc1T : (TT).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) = R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) := c1_eq hSL _ _
  have hq4 : ∀ c : ℝ, min c₁₅ c₁₅' ≤ c → Kη * ε < c * min (min α₀ as) (min α₁ as) / 3 := fun c hc => by
    rw [hm1']
    exact q4.trans_le (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc hmm.le) (by norm_num))
  have hfε : εf ≤ ε := by rw [hεE]; linarith only [hεf]
  have hXg : ‖(((𝒞 x₀).g : ℝ) : ℂ) • A‖ < ε := by rw [norm_smul, hgn]; exact hA.trans_le hfε
  have hXT : ‖(((𝒞 x₀).g : ℝ) : ℂ) • transA 𝒢.S n (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart) A‖ < ε := by
    rw [norm_smul, hgn, hεE]
    have h1 := mul_le_mul_of_nonneg_left (hcF A hAl).2 (𝒞 x₀).g_pos.le
    linarith only [h1, hA]
  have h3 := HB 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) hsz.w22
      (fun q => qXT_zero_sub (hFu.trans hcu2) q) (fun q => qXT_zero_sub (hFu.trans hcu3) q)
      (qXT_localDomains hG (F.cE_le.trans hF256) F.cE_le hF256 F.RX γ F.β) O.pf hκp0
      (show 2 ≤ 𝒢.S.L by omega) hsz.RM2 hsz.RMT hθ hsz.r14 hC₁₉ hsz.M6 hsz.w66 hsz.mM1 hsz.LRM hsz.RM1 hsz.exp8
      (κ₁ := 2 ^ (10 : ℕ) * κ) hκ2 rfl hc₁₂ one_pos (le_refl (0 : ℝ))
      (hrsA ▸ hγm.trans hminA) hmn (fun x => (𝒞 x).g) hCont.1 (fun x => (𝒞 x).g_pos) O.σ.cset O.σ.bset hcO hbO (cellsOf 𝒢.S n hmn Y)
      (show 2 ≤ 𝒢.S.L by omega) hsz.R27T hsz.r12 hsz.c1nn (show 9 ≤ 𝒢.S.L by omega)
      (show 4 * 𝒢.S.L ^ n < SequenceAverages.N0 𝒢.S by have := hsz.N4; omega) hsz.N4 hsz.N4 hRS hΩ2 (by omega) hsz.L2M
      hsz.L3M 𝒢.wide hsz.M6 𝒢.Q hSL hSN H.ϱ_le H.M_ge H.βF hβb 𝒢.OD (fun x j => ((𝒞 x).cutT hE₀ j).E) (fun x => (𝒞 x).cutβ) O.cZ
      (lt_min H.α₀_pos has0) (lt_min H.α₁_pos has0) ((min_le_right _ _).trans has1) ((min_le_right _ _).trans has1)
      ((min_le_right _ _).trans has2) ((min_le_right _ _).trans has2) ((min_le_right _ _).trans has3)
      ((min_le_right _ _).trans has3) (one_pos.trans_le hE₀1)
      (by have := (min_le_right α₁ as).trans has5; linarith only [this]) T hTE hdom hβc hTc
      (Bβ := N * refCb ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs mm * ((R₀.L : ℝ) ^ mM) ^ 10 * E₀) (by positivity) hBβ
      hZ.2.1.isCubeUnion (hU.le.trans (Set.subset_union_left.trans hYI.2)) q' c.Ux c.A'X c.K c.ψ c.p
      hr.pos₀.le hr.pos₁.le h6r h2r hr.le1 hr.sq c.rep (fun x => (hPA x).hat hmn) hcl (fun μ ν x => c.skew ν μ x) hadm
      (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart) hcJ hcA
      (fun hn1 x hx => by
        have h := le_sc_walk 𝒢.S n mw hmw' hC le_rfl (𝒢.S.Ω_anti (Nat.le_succ n) (hYO hx))
        exact ⟨h, hn1.trans h⟩)
      hcT hαg₀ hαg₁ (hr.cube₁₁.trans (hc₁₁.trans hc₁₁c)) C₁₇ hC₁₇ hr.h16 gp (fun k => H.gp_of (Fin.last n) k)
      (chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc c.chart) (chartField 𝒢.S n 𝒢.Q hj hmc hRS Yc c.chart) rfl hcC
      (fun k => O.c₀ (Fin.last n) k) c_u (hCS.trans hsz.C_le) hsz.rate (hsz.ng (Fin.last n)) (hsz.half (Fin.last n))
      (by linarith only [hκ15, hlog1]) (by rw [hm1', hMe]; refine le_trans (le_of_eq ?_) hmM; ring_nf)
      (fun x j => (𝒞 x).cutβ j / N) ℓr hcuR (fun x => hℓr x (Fin.last n)) (fun x j => (mul_div_cancel₀ _ hNpos.ne').symm)
      (by linarith only [hκ15]) (by linarith only [hκ15]) (by linarith only [hκ15])
      (by linarith only [hκ15, hlog1]) (by linarith only [hκ15, hlog1]) hsz.exp4 4 le_rfl ε (Kη * ε) hε
      (by rw [hrsA]; exact q1.trans (div_le_div_of_nonneg_right hminA (by norm_num)))
      (by rw [hSh]; exact q2) (by rw [hSh]; exact hr12) (by rw [hSh, hc1T]; exact hrη) hη1
      (hq4 _ (min_le_left _ _)) (hq4 _ (min_le_right _ _)) (by rw [hSLr]; exact q8)
      (by rw [← hw]; linarith only [q6, hw1, hmm1]) hNtm (by rw [← hw]; exact t2)
      (fun j _ hjn => by rw [← hw]; exact box_scale_small 𝒢.S hjn (hm1'.symm ▸ hmm) hNtm t2)
      (by rw [hNtE, hm1', hSLr]; exact hLNt) A
      (transA 𝒢.S n (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc c.chart) A) x₀ hXg hXT
      (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) hCne (hU.symm ▸ hYI.1) _ (Finset.Subset.refl _)
  -- the potential for the couplings with a small field
  have hval := fun x (hx : (𝒞 x).g * ‖A‖ < εf) => by
    have hx0 : 0 ≤ (𝒞 x).g * ‖A‖ := mul_nonneg (𝒞 x).g_pos.le (norm_nonneg _)
    have h4 := HREP (H.mono G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (hcQu.trans hcu1) le_rfl (hama.trans has7))
      (hcrl1.trans ((min_le_right _ _).trans hcrqE.le)) (𝒞 x) hE₀ η hη hη6 hηC A hAl (hF _ hx0 hx.le) hmc hRS hmn Y Z hZ hYI q' c hcl
      (hargs x)
      (fun _ => 1) (fun _ => G.carrier.one_mem) (Or.inr (Or.inl fun _ => rfl))
    rw [gaugePair_one, adField_one] at h4
    exact (h4.1).trans (PV_eq G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H (hcQu.trans hcu4) (hcQu.trans hcu5) ham0
      (hama.trans has6) (𝒞 x) hE₀ hη hηC hAl (hF _ hx0 hx.le) hmc hRS hmn hZ hYI c)
  refine ⟨fun hq₁r hq₂r => ?_, fun s cs hgs hc hrE hrβ => ?_⟩
  · have hnear : ∀ᶠ x in nhds x₀, (𝒞 x).g * ‖A‖ < εf :=
      (hCont.1.mul continuous_const).continuousAt.eventually_lt continuousAt_const hA
    exact (h3.1 hq₁r hq₂r).congr (hnear.mono fun x hx => (hval x hx).symm)
  · refine (Finset.sum_congr rfl fun x hx => congrArg (cs x * ·) (hval x (by rw [hgs x hx]; exact hA))).trans
      (h3.2 s cs hgs hc (fun j X q z => ?_) fun j => ?_)
    · by_cases hp : (1 ≤ j ∧ j ≤ n) ∧ z ∈ 𝒢.S.TL j ∩ X
      · have e : ∀ x, ((𝒞 x).cutT hE₀ j).E X q z = ((𝒞 x).T j).E X q z := fun x => ite_eq_left hp
        exact (Finset.sum_congr rfl fun x _ => congrArg (cs x * ·) (e x)).trans (hrE j hp.1.1 hp.1.2 X q z hp.2)
      · have e : ∀ x, ((𝒞 x).cutT hE₀ j).E X q z = 0 := fun x => ite_eq_right hp
        exact Finset.sum_eq_zero fun x _ => (congrArg (cs x * ·) (e x)).trans (mul_zero _)
    · by_cases hp : 1 ≤ j ∧ j ≤ n
      · have e : ∀ x, (𝒞 x).cutβ j = (𝒞 x).β j := fun x => ite_eq_left hp
        exact (Finset.sum_congr rfl fun x _ => congrArg (fun a : ℝ => cs x * (a : ℂ)) (e x)).trans (hrβ j hp.1 hp.2)
      · have e : ∀ x, (𝒞 x).cutβ j = 0 := fun x => ite_eq_right hp
        refine Finset.sum_eq_zero fun x _ => (congrArg (fun a : ℝ => cs x * (a : ℂ)) (e x)).trans ?_
        rw [Complex.ofReal_zero, mul_zero]

end RetainedUnit
end CoreLean

end
