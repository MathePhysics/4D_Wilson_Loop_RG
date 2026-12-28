module

public import CoreLean.LAScaleSmall
public import CoreLean.RemLocalWrap
public import CoreLean.LAPairCrit
public import CoreLean.LAIIF28
public import CoreLean.LABgTerms
public import CoreLean.LABgSmall
public import CoreLean.LAIII47

@[expose] public section

/-! # The potential of a pair of the step: the bounds and the dependence on `A`

BALABAN_CORE.tex, `prop:localised-action`(ii) and (iii): the potential `pairPot` of `Y` at a pair with a representative has
the decomposition `𝐕 = ½⟨A, 𝒬(A)A⟩ + 𝐕''` with the bounds `eq:localised-action-bounds`, and its three functions depend on
`A` in `Y` only. The potential is formed with the data `PairData` of the pair, and both statements are proved at these data
(`localised_action_iii_pair`, `VpairQ_congr_A`); the gauge transformation of the data changes neither (`rotate_bounds`).
* `rowF_le` : the bound of the rows is linear in the size of the field.
* `pair_bounds`. -/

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

/-- **The bound of the rows is linear in the size `x`** for `(1 + 2L³C_b)x ≤ a₇`. -/
theorem rowF_le {G : GaugeGroup N} (hG : G.LieInput) (h : ℕ) {rM Cb x : ℝ} (hrM : 0 < rM) (hCb : 0 ≤ Cb) (hx : 0 ≤ x)
    (h1 : (1 + 2 * Lr h ^ 3 * Cb) * x ≤ a7 h rM) :
    rowF hG h rM Cb x ≤ ‖(G.lieCSubmodule hG).subtypeL.comp (lieCProj hG)‖ * (1 + 2 * Lr h ^ 3 * Cb) *
      (1 + 2 * Lr h ^ 3 * Cul h rM * a7 h rM) * x := by
  have hL := (Lr_pos h).le
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  obtain ⟨u, hu⟩ : ∃ u, u = (1 + 2 * Lr h ^ 3 * Cb) * x := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have h2 : u ^ 2 ≤ a7 h rM * u := by rw [sq]; exact mul_le_mul_of_nonneg_right (hu ▸ h1) hu0
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * Lr h ^ 3 * Cul h rM by positivity)
  have h4 : u + 2 * Lr h ^ 3 * (Cul h rM * u ^ 2) ≤ (1 + 2 * Lr h ^ 3 * Cul h rM * a7 h rM) * u := by
    linarith only [h3]
  have h5 := mul_le_mul_of_nonneg_left h4
    (norm_nonneg ((G.lieCSubmodule hG).subtypeL.comp (lieCProj hG)))
  unfold rowF
  rw [← hu]
  refine h5.trans (le_of_eq ?_)
  rw [hu]; ring

/-- **The constituents of the step are not of the first two kinds.** -/
theorem notMem_consK12_of_top {S : SeqDom} {n : ℕ} {OD : OldTermData S n} {T : Finset (OldTerm S)} {i : ConsIdx S n}
    (hi : i ∈ consK3top S n) : i ∉ consK12 OD T := by
  obtain ⟨k, rfl⟩ := mem_consK3top hi
  exact GridMaps.WGrid.not_inr_mem_consK12 _ _ _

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

/-- **The bounds and the dependence on `A` of the potential of a pair** (see the module documentation). -/
theorem pair_bounds (hsimple : SimpleLie hG) (ρ : RefNumbers) (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀) (hρδ : 0 < ρ.δ₆)
    (hρt : 0 < ρ.Ct) (hρs : 1 ≤ ρ.Cs) (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct) {βd : ℝ}
    (hβ0 : 0 < βd) (hβb : βd ≤ P₀.βb) (hβ1 : βd ≤ 1) :
    ∃ (cu a CS' CE δE : ℝ) (pq : ℕ), 0 < cu ∧ 0 < a ∧ a ≤ 1 ∧ 0 < CE ∧ 0 < δE ∧
    ∀ F : WalkNums, F.β = βd → ∀ c₁₂ C₁₉ C₁₇ : ℝ, 0 < c₁₂ → 0 ≤ C₁₉ → 0 ≤ C₁₇ →
    ∃ crl' c₁₁' : ℝ, 0 < crl' ∧ 0 < c₁₁' ∧ ∀ κ : ℝ, kappaL ≤ κ → ∀ mm : ℝ, 0 < mm → mm ≤ a →
    ∃ C₁₀ εf₀ : ℝ, 0 < C₁₀ ∧ 0 < εf₀ ∧ ∀ εf : ℝ, 0 < εf → εf ≤ εf₀ →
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
      CS' ≤ CS → cQ ≤ cu → crl ≤ crl' → c₁₁ ≤ c₁₁' → 0 < am → am ≤ a →
    ∀ (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (η Cbc Cb r : ℝ), 0 < η →
      LAc.Cct G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM * η ≤ 1 / 2 →
      (∀ x : ℝ, 0 ≤ x → x ≤ εf → StepField G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM (F.δ / 4) c₁₂ C₁₉
        (2 ^ (10 : ℕ) * κ + 1 / 2) Cbc Cb η r x) →
    ∀ (hmc : 𝒢.Q.mc ≤ 𝒢.S.mM) (hRS : 27 ≤ 𝒢.S.R) (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (Y : Set 𝒢.Tr), Y.Nonempty →
    ∀ (r₁ : PairOn (N := N) 𝒢.S Y),
      Nonempty (PairData hG 𝒢.S n 𝒢.Q hj hmc hRS mw hmw' hC (fun Z => 𝒢.ZCond Z ∧ 𝒢.YIn Y Z) (𝒞.args Y) (cellsOf 𝒢.S n hmn Y) Y r₁
        αp₀ αp₁) →
    ∀ A : 𝒢.Fld, 𝒢.IsField 𝒞.g εf A →
      (pairPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y r₁).Bounds Y C₁₀ E₀ εf pq A ∧
      ∀ A₁ : 𝒢.Fld, 𝒢.IsField 𝒞.g εf A₁ → 𝒢.AgreeOn Y A A₁ →
        (pairPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y r₁).Each fun f => f A = f A₁ := by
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
  obtain ⟨c₀q, Kq, cmq, cQq, CJ₁q, CJ₂q, CdJq, hc₀q, hcmq, -, -, -, -, -, hKq, HR⟩ :=
    remainder_local G hG hGc hconn hN (hS R₀) h28 rM hrM
  obtain ⟨c₀r, Krl, cm, cQ₀, CJ₁, CJ₂, CdJ, cr, Cb₀, a₆, c₁₅, cζ, a₆', c₁₅', cζ', c₀, a, Cct, C, C₂₀, c₁₅'', CM, pns, hc₀r, hcm,
    hcQ, hCJ₁, hCJ₂, hCdJ, hK1, hcr, hCb₀, ha₆, hc₁₅, hcζ, ha₆', hc₁₅', hcζ', hc₀, ha, hCct, hCp, hC₂₀, hc₁₅'', hCM, HB⟩ :=
    localised_action_iii_pair G hG hGc hconn hN (hS R₀) h28 rM hrM R₀ (by omega) P₀ hP₀ hsimple hρ₆ hρC hρδ hρt hρs hPol
      βd hβ0 hβ1
  -- one bound of the constants of the walks, and one of the radii of the old terms
  obtain ⟨cu, hcu0, hcu⟩ : ∃ cu : ℝ, 0 < cu ∧ cu ≤ c₀q ∧ cu ≤ c₀r ∧ cu ≤ cr ∧
      cu ≤ min (LAc.cr G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM)
        (LAc.cd G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM) ∧
      cu ≤ 1 / 256 :=
    ⟨min (min c₀q c₀r) (min cr (min (min _ _) (1 / 256))),
      lt_min (lt_min hc₀q hc₀r) (lt_min hcr (lt_min (lt_min hcrL hcdL) (by norm_num))),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨hcu1, hcu2, hcu3, hcu4, hcu5⟩ := hcu
  obtain ⟨as, has0, has⟩ : ∃ as : ℝ, 0 < as ∧ as ≤ a₆ ∧ as ≤ a₆' ∧ as ≤ a ∧ as ≤ ρ.a₆ ∧ as ≤ 1 / 44 ∧
      as ≤ LAc.a G hG hGc hconn hN R₀ (Nat.le_trans (Nat.le_of_ble_eq_true rfl) hR₀) P₀ hP₀ (hS R₀) h28 rM hrM :=
    ⟨min (min a₆ a₆') (min (min a ρ.a₆) (min (1 / 44) _)),
      lt_min (lt_min ha₆ ha₆') (lt_min (lt_min ha hρ₆) (lt_min (by norm_num) haL)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))⟩
  obtain ⟨has1, has2, has3, has4, has5, has6⟩ := has
  refine ⟨cu, as, C, CM, 1 / 2 * (P₀.δ / 2), pns + 14, hcu0, has0, has5.trans (by norm_num), hCM, by positivity, ?_⟩
  intro F hFβ c₁₂ C₁₉ C₁₇ hc₁₂ hC₁₉ hC₁₇
  subst hFβ
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  obtain ⟨crl', hcrlE⟩ : ∃ x, x = crl₀ Krl cm hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 := ⟨_, rfl⟩
  have hcrl : 0 < crl' := hcrlE ▸ crl₀_pos (zero_le_one.trans hK1) hcm hG hrM R₀ hc₁₂ hC₁₉ hθ one_pos le_rfl
  obtain ⟨crq, hcrqE⟩ : ∃ x, x = crl₀ Kq cmq hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 := ⟨_, rfl⟩
  have hcrq : 0 < crq := hcrqE ▸ crl₀_pos (zero_le_one.trans hKq) hcmq hG hrM R₀ hc₁₂ hC₁₉ hθ one_pos le_rfl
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
  -- the constant
  have hCb := refCb_nonneg (C₂₀ := ρ.C₂₀) (mm := mm) hρδ hρt.le (zero_le_one.trans hρs)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 3 / 2 * detK hG * 2 * Lr (hS R₀) ^ 3 * 4 * Cul (hS R₀) rM *
    (1 + 2 * Lr (hS R₀) ^ 3 * CJ₁) + CdJ * ((1 + 2 * Lr (hS R₀) ^ 3 * CJ₂) +
      2 * Lr (hS R₀) ^ 3 * Cul (hS R₀) rM * (1 + 2 * Lr (hS R₀) ^ 3 * CJ₂) ^ 2) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by
    have h1 := (detK_pos hG).le
    have h2 : 0 ≤ Lr (hS R₀) ^ 3 := pow_nonneg hLr 3
    have h3 : 0 ≤ 1 + 2 * Lr (hS R₀) ^ 3 * CJ₁ := add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two h2) hCJ₁)
    have h4 : 0 ≤ 1 + 2 * Lr (hS R₀) ^ 3 * CJ₂ := add_nonneg zero_le_one (mul_nonneg (mul_nonneg zero_le_two h2) hCJ₂)
    rw [hD]
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) h1) zero_le_two)
      h2) zero_le_four) hCul) h3) (mul_nonneg hCdJ (add_nonneg h4 (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two h2) hCul)
        (sq_nonneg _))))
  obtain ⟨CV, hCV, HV⟩ := rest_const_le (D := D) (X₁ := ((2 * (2 * R₀.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ))
    (X₂ := ((4 ^ 4 * (2 * (R₀.L ^ 3 + 3) ^ 4 + 1) : ℕ) : ℝ)) (cζ := cζ) (s := Real.sqrt N) (b' := 2 + cζ') (c₁₅ := c₁₅)
    (κ₁ := 2 ^ (10 : ℕ) * κ) (C := C) (C₂₀ := C₂₀) (c₁₅' := c₁₅'') (δ := P₀.δ) (β := F.β) (Kη := Kη)
    (Cb := (N : ℝ) * refCb ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs mm) Nt pns hD0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hL1 hcζ.le
    (Real.sqrt_nonneg _) (by positivity) hc₁₅ hmm hCp.le hC₂₀.le hP₀δ hβ0 hκB (by linarith only [hκ15]) hKη0.le
    (by positivity)
  obtain ⟨CQ, hCQ⟩ : ∃ CQ : ℝ, CQ = 243 * crl'⁻¹ ^ 3 *
    (16 * (252 * 16 * (Real.sqrt N * (10 * cQ₀) + 10 * (1 / 512)) * (1 / 512 / 5) * (R₀.L : ℝ) ^ 12) * Real.exp 256 +
      1 * (3 * (2 * (hS R₀ : ℝ) + 1) ^ 4) * Real.exp 32) * Real.exp (640 * (2 ^ (10 : ℕ) * κ)) := ⟨_, rfl⟩
  have hCQ0 : 0 < CQ := by rw [hCQ]; positivity
  refine ⟨3 * (CQ + CV), εe / 3, by positivity, by positivity, ?_⟩
  intro εf hεf hεfle mM hmM α₀ α₁ E₀ hE₀1 ν aV0 aV1 B₃ εBF cloc k n 𝒢 mw hmw' hC hj γ B a₃ a₅ αb αp₀ αp₁ ΩD hWD O gp m₁ R₁ CS cQ crl
    cΓ c₁₁ cdp am H hCS hcQu hcrl1 hc₁₁ ham0 hama 𝒞 hE₀ η Cbc Cb r hη hηC hF hmc hRS hmn Y hYne r₁ hne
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
  have hrsB : rStarRL Kq cmq hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0 (2 ^ (10 : ℕ) * κ) =
      crq * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) := by
    unfold rStarRL; rw [crlRL_eq Kq cmq hG rM 𝒢.L_eq, hcrqE]
  have he0 := (Real.exp_pos (-(128 * (2 ^ (10 : ℕ) * κ)))).le
  have hminA := mul_le_mul_of_nonneg_right (min_le_left crl' crq) he0
  have hminB := mul_le_mul_of_nonneg_right (min_le_right crl' crq) he0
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
  obtain ⟨hm1', T, c_u, ℓr, hTE, hTd, hcuR, hℓr, hβw⟩ := 𝒞.exists_small hGc hP₀ hsimple hρδ hρt (zero_le_one.trans hρs) hE₀1
    hPol H.ϱ_le H.M_ge hR₀ H.βd_le H.α₀_pos H.α₁_pos H.min_eq has0 has4 hmma (by linarith only [hκ15, hlog1])
  have hNtm : 1 ≤ (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt * min (min α₀ as) (min α₁ as) := by
    have h0 : (0 : ℝ) < (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt := pow_pos (by exact_mod_cast 𝒢.S.Lpos) _
    have h := mul_le_mul_of_nonneg_left (𝒢.Nt_least.1 : ((𝒢.S.L : ℝ) ^ 𝒢.OD.Nt)⁻¹ ≤ mm) h0.le
    rw [mul_inv_cancel₀ h0.ne'] at h
    rw [hm1']; exact h
  have hBβ : ∀ j, 1 ≤ j → j ≤ n → |𝒞.cutβ j| ≤ N * refCb ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs mm * ((R₀.L : ℝ) ^ mM) ^ 10 * E₀ :=
    fun j h1 h2 => by have h := hβw j h1 h2; rwa [hMe] at h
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
  -- the data of the pair
  obtain ⟨Dt, hDt⟩ : ∃ Dt, Dt = PairData.pick hne := ⟨_, rfl⟩
  have hZ := Dt.hZ.1
  have hYI := Dt.hZ.2
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, q₀ = Dt.q := ⟨_, rfl⟩
  obtain ⟨hcJ, hcA, hcT, hcC, hcF⟩ := pair_crit G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H hF256 hmc hRS hmn hZ hYI Dt.c
  have hadm := pair_adm G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H hF256 hmc hRS hmn hZ hYI Dt.c
  have hU : Yc = Y := cubesOf_cellsOf hmn hYI.1.isCubeUnion
  have hYO : Yc ⊆ 𝒢.S.Ω (n + 1) := hU.le.trans ((Set.subset_union_left.trans hYI.2).trans hZ.2.2.sub)
  have hcO := fun c hc => (O.σ_c c).1 hc
  have hbO := fun b hb => (O.σ_b b).1 hb
  have hgn : ‖((𝒞.g : ℝ) : ℂ)‖ = 𝒞.g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos 𝒞.g_pos]
  have hcard0 : (cellsOf 𝒢.S n hmn Y).card = 𝒢.card Y := by
    have h := coe_cellsOf hmn Y
    unfold StepGeometry.card
    rw [← h, Set.ncard_coe_finset]
  have hcard : Finset.card (α := Tor (ellT (TT).L (TT).mT)) (cellsOf 𝒢.S n hmn Y) = 𝒢.card Y := hcard0
  have hCne : (cellsOf 𝒢.S n hmn Y).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h2 := cubesOf_cellsOf hmn hYI.1.isCubeUnion
    rw [h] at h2
    obtain ⟨y, hy⟩ := hYne
    rw [← h2] at hy
    simp at hy
  have hPA : PairArgs 𝒢.OD T Yc Dt.q Dt.c.Ux := fun j X z hτ hX => by
    rw [hTd j]; exact Dt.arg j X z hτ (hX.trans hU.le)
  -- the quadruple of the representative as a moved quadruple
  obtain ⟨U, v, e, hvl, hvs⟩ : ∃ (U : Config N (SequenceAverages.N0 (TT))) (v : Form1 N (SequenceAverages.N0 (TT)) ×
      Form2 N (SequenceAverages.N0 (TT)) × Form0 N (SequenceAverages.N0 (TT)) × Form1 N (SequenceAverages.N0 (TT))),
      repQuad 𝒢.S n mw hmw' hC Dt.q Dt.c.Ux Dt.c.K Dt.c.ψ Dt.c.p = Quad.move (S := TT) U v ∧ LieCQuad G v ∧
        ∀ μ ν x, v.2.1 μ ν x = -v.2.1 ν μ x :=
    ⟨_, _, repQuad_eq_move 𝒢.S n mw hmw' hC Dt.q Dt.c.Ux Dt.c.A'X Dt.c.rep.rep Dt.c.K Dt.c.ψ Dt.c.p, Dt.lie,
      fun μ ν x => Dt.c.skew ν μ x⟩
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
  have hXg : ∀ X : 𝒢.Fld, 𝒢.IsField 𝒞.g εf X → ‖((𝒞.g : ℝ) : ℂ) • X‖ ≤ εf := fun X hX => by
    rw [norm_smul, hgn]; exact hX.small.le
  have hXT : ∀ X : 𝒢.Fld, 𝒢.IsField 𝒞.g εf X → ‖((𝒞.g : ℝ) : ℂ) •
      transA 𝒢.S n (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc Dt.c.chart) X‖ ≤ ε := fun X hX => by
    rw [norm_smul, hgn, hεE]
    have h1 := mul_le_mul_of_nonneg_left (hcF X hX.lieC).2 𝒞.g_pos.le
    linarith only [h1, hX.small]
  have hfε : εf ≤ ε := by rw [hεE]; linarith only [hεf]
  -- the bounds and the data of the terms
  have h3 := fun (X : 𝒢.Fld) (hX : 𝒢.IsField 𝒞.g εf X) =>
    HB 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) hsz.w22
      (fun q => qXT_zero_sub (hFu.trans hcu2) q) (fun q => qXT_zero_sub (hFu.trans hcu3) q)
      (qXT_localDomains hG (F.cE_le.trans hF256) F.cE_le hF256 F.RX γ F.β) O.pf hκp0
      (show 2 ≤ 𝒢.S.L by omega) hsz.RM2 hsz.RMT hθ hsz.r14 hC₁₉ hsz.M6 hsz.w66 hsz.mM1 hsz.LRM hsz.RM1 hsz.exp8
      (κ₁ := 2 ^ (10 : ℕ) * κ) hκ2 rfl hc₁₂ one_pos (le_refl (0 : ℝ))
      (hrsA ▸ hγm.trans hminA) hmn 𝒞.g 𝒞.g_pos O.σ.cset O.σ.bset hcO hbO (cellsOf 𝒢.S n hmn Y)
      (show 2 ≤ 𝒢.S.L by omega) hsz.R27T hsz.r12 hsz.c1nn (show 9 ≤ 𝒢.S.L by omega)
      (show 4 * 𝒢.S.L ^ n < SequenceAverages.N0 𝒢.S by have := hsz.N4; omega) hsz.N4 hsz.N4 hRS hΩ2 (by omega) hsz.L2M
      hsz.L3M 𝒢.wide hsz.M6 𝒢.Q hSL hSN H.ϱ_le H.M_ge H.βF hβb 𝒢.OD (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ O.cZ
      (lt_min H.α₀_pos has0) (lt_min H.α₁_pos has0) ((min_le_right _ _).trans has1) ((min_le_right _ _).trans has1)
      ((min_le_right _ _).trans has2) ((min_le_right _ _).trans has2) ((min_le_right _ _).trans has3)
      ((min_le_right _ _).trans has3) (one_pos.trans_le hE₀1)
      (by have := (min_le_right α₁ as).trans has5; linarith only [this]) T hTE
      (Bβ := N * refCb ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs mm * ((R₀.L : ℝ) ^ mM) ^ 10 * E₀) (by positivity) hBβ
      hZ.2.1.isCubeUnion (hU.le.trans (Set.subset_union_left.trans hYI.2)) Dt.q Dt.c.Ux Dt.c.A'X Dt.c.K Dt.c.ψ Dt.c.p
      hr.pos₀.le hr.pos₁.le h6r h2r hr.le1 hr.sq Dt.c.rep (hPA.hat hmn) Dt.lie (fun μ ν x => Dt.c.skew ν μ x) hadm
      (chartCritical 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc Dt.c.chart) hcJ hcA
      (fun hn1 x hx => by
        have h := le_sc_walk 𝒢.S n mw hmw' hC le_rfl (𝒢.S.Ω_anti (Nat.le_succ n) (hYO hx))
        exact ⟨h, hn1.trans h⟩)
      hcT hαg₀ hαg₁ (hr.cube₁₁.trans (hc₁₁.trans hc₁₁c)) C₁₇ hC₁₇ hr.h16 gp (fun k => H.gp_of (Fin.last n) k)
      (chartReal 𝒢.S n 𝒢.Q hj hmc hRS Yc Dt.c.chart) (chartField 𝒢.S n 𝒢.Q hj hmc hRS Yc Dt.c.chart) rfl hcC
      (fun k => O.c₀ (Fin.last n) k) c_u (hCS.trans hsz.C_le) hsz.rate (hsz.ng (Fin.last n)) (hsz.half (Fin.last n))
      (by linarith only [hκ15, hlog1]) (by rw [hm1', hMe]; refine le_trans (le_of_eq ?_) hmM; ring_nf)
      (fun j => 𝒞.cutβ j / N) ℓr hcuR (hℓr (Fin.last n)) (fun j => (mul_div_cancel₀ _ hNpos.ne').symm)
      (by linarith only [hκ15]) (by linarith only [hκ15]) (by linarith only [hκ15])
      (by linarith only [hκ15, hlog1]) (by linarith only [hκ15, hlog1]) hsz.exp4 (pns + 14) (by omega) ε (Kη * ε) hε
      (by rw [hrsA]; exact q1.trans (div_le_div_of_nonneg_right hminA (by norm_num)))
      (by rw [hSh]; exact q2) (by rw [hSh]; exact hr12) (by rw [hSh, hc1T]; exact hrη) hη1
      (hq4 _ (min_le_left _ _)) (hq4 _ (min_le_right _ _)) (by rw [hSLr]; exact q8)
      (by rw [← hw]; linarith only [q6, hw1, hmm1]) hNtm (by rw [← hw]; exact t2)
      (fun j _ hjn => by rw [← hw]; exact box_scale_small 𝒢.S hjn (hm1'.symm ▸ hmm) hNtm t2)
      (by rw [hNtE, hm1', hSLr]; exact hLNt) X
      (transA 𝒢.S n (chartTransport 𝒢.S n mw hmw' hC 𝒢.Q hj hmc hRS Yc Dt.c.chart) X) ((hXg X hX).trans hfε) (hXT X hX)
      (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) hCne (hU.symm ▸ hYI.1) _ (Finset.Subset.refl _)
  -- the potential at the representative
  obtain ⟨P, hP⟩ : ∃ P, P = pairPotAt O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ (cellsOf 𝒢.S n hmn Y) Dt.q
    Dt.c := ⟨_, rfl⟩
  have hPV := fun (X : 𝒢.Fld) (hX : 𝒢.IsField 𝒞.g εf X) =>
    PV_eq G hG hGc hconn hN R₀ hR₀ P₀ hP₀ h28 rM hrM H (hcQu.trans hcu4) (hcQu.trans hcu5) ham0 (hama.trans has6) 𝒞 hE₀
      hη hηC hX.lieC (hF _ (mul_nonneg 𝒞.g_pos.le (norm_nonneg X)) hX.small.le) hmc hRS hmn hZ hYI Dt.c
  obtain ⟨-, -, hquad, hloc, -⟩ := HR 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) hsz.w22
    (fun q => qXT_zero_sub (hFu.trans hcu1) q) (qXT_localDomains hG (F.cE_le.trans hF256) F.cE_le hF256 F.RX γ F.β) O.pf
    hκp0 (by omega) hsz.RM2 hsz.RMT hθ hsz.r14 hC₁₉ hsz.M6 hsz.w66 hsz.mM1 hsz.LRM hsz.RM1 hsz.exp8 hκ2 rfl hc₁₂ one_pos
    (le_refl (0 : ℝ)) (hrsB ▸ hγm.trans hminB) hmn 𝒞.g 𝒞.g_pos
  have hsm : ∀ X : 𝒢.Fld, 𝒢.IsField 𝒞.g εf X → ‖((𝒞.g : ℝ) : ℂ) • X‖ <
      rStarRL Kq cmq hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0 (2 ^ (10 : ℕ) * κ) := fun X hX => by
    rw [hrsB]
    exact ((hXg X hX).trans (hfε.trans q1)).trans_lt ((half_lt_self hrs).trans_le hminB)
  have hadm' : WalkFamilies.Admissible O.hD F.RW (QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β)
      (YSet 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y)) (Quad.move (S := TT) U v) := e ▸ hadm
  have hball : ∀ X : 𝒢.Fld, 𝒢.IsField 𝒞.g εf X → X ∈ Metric.ball (0 : 𝒢.Fld)
      (rStarRL Kq cmq hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0 (2 ^ (10 : ℕ) * κ) / ‖((𝒞.g : ℝ) : ℂ)‖) := fun X hX => by
    rw [Metric.mem_ball, dist_zero_right, hgn, lt_div_iff₀ 𝒞.g_pos, mul_comm, ← hgn, ← norm_smul]
    exact hsm X hX
  have hsy : ∀ X : 𝒢.Fld, 𝒢.IsField 𝒞.g εf X → ∀ b b' X₁ X₂, P.Qf X b b' X₁ X₂ = P.Qf X b' b X₂ X₁ := by
    intro X hX b b' X₁ X₂
    have eF : O.PVgF hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) (repQuad 𝒢.S n mw hmw' hC Dt.q Dt.c.Ux Dt.c.K Dt.c.ψ Dt.c.p) X =
        O.PVgF hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) (Quad.move (S := TT) U v) X :=
      congrArg (fun Φ => O.PVgF hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) Φ X) e
    have hq0 := hquad U v hvl hvs O.σ.cset O.σ.bset hcO hbO (cellsOf 𝒢.S n hmn Y) hadm'
    have hq1 := hq0.2.1 X (hball X hX)
    have hq2 := bondForm_symm hq1 b b' X₁ X₂
    rw [hP]
    exact (congrArg (fun Q => bondForm Q b b' X₁ X₂) eF).trans (hq2.trans (congrArg (fun Q => bondForm Q b' b X₂ X₁) eF.symm))
  have hεM : 0 ≤ ε * ((R₀.L : ℝ) ^ mM) ^ (pns + 14) := by positivity
  have hbd : ∀ X : 𝒢.Fld, 𝒢.IsField 𝒞.g εf X → P.Bounds Y (3 * (CQ + CV)) E₀ εf (pns + 14) X := fun X hX => by
    obtain ⟨heq, hform, hrest, -⟩ := h3 X hX
    have hV2 := (congrArg norm (sub_eq_iff_eq_add'.2 ((hPV X hX).trans (add_assoc _ _ _)))).trans_le hrest
    have hq : P.quad X = VgQ 𝒢.S n mw hmw' hC O.hD wH fH w0 f0 wT fT a₃ a₅ hG hmn O.σ.cset O.σ.bset rM 𝒞.g (yUnion 𝒢.S n)
        (repQuad 𝒢.S n mw hmw' hC Dt.q Dt.c.Ux Dt.c.K Dt.c.ψ Dt.c.p) (cellsOf 𝒢.S n hmn Y) X := by
      have hq0 := (congrArg (fun z : ℂ => 1 / 2 * z) (sum_bondForm _ X)).trans heq.symm
      rw [hP]
      exact hq0
    refine ⟨?_, hsy X hX, fun b b' => ?_, ?_⟩
    · rw [hq, hP]; exact (add_sub_cancel _ _).symm
    · -- the form
      rw [hP]
      refine (norm_bondForm_le (O.PVgF hmn 𝒞.g (cellsOf 𝒢.S n hmn Y)
        (repQuad 𝒢.S n mw hmw' hC Dt.q Dt.c.Ux Dt.c.K Dt.c.ψ Dt.c.p) X) b b').trans ((hform b.1 b'.1).trans ?_)
      rw [hU, hcard, crlRL_eq Krl cm hG rM 𝒢.L_eq, ← hcrlE, hSh, hMe, hSLr, ← hCQ]
      have e1 : Real.exp (-(2 * κ * (linearSize 𝒢.S n Y + (𝒢.card Y : ℝ)))) =
          Real.exp (-2 * κ * (linearSize 𝒢.S n Y + 𝒢.card Y)) := congrArg Real.exp (by ring)
      rw [e1]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCV : CQ ≤ CQ + CV) hεM
      rw [hεE] at h ⊢
      linarith only [h]
    · -- `𝐕''`
      have hL2 : (0 : ℝ) < (R₀.L : ℝ) ^ 2 := by positivity
      have hα88 : αp₀ / (R₀.L : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one hL2]
        have h1 := hr.le₀
        have h2 := mul_le_mul_of_nonneg_left (hama.trans has5) (zero_le_one.trans hL1.le)
        have h4 : (R₀.L : ℝ) ≤ (R₀.L : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans hL1.le) hL1.le
        linarith only [h1, h2, h4, hL1]
      have hv := HV mM E₀ ε (Kη * ε) (αp₀ / (R₀.L : ℝ) ^ 2) (N * refCb ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs mm * ((R₀.L : ℝ) ^ mM) ^ 10 * E₀)
        hE₀1 hε.le rfl q5 (div_nonneg hr.pos₀.le hL2.le) hα88 le_rfl
      rw [mul_div_cancel₀ _ hL2.ne'] at hv
      have hcast : (((𝒢.S.L ^ 𝒢.S.mM + 1) ^ 4 : ℕ) : ℝ) = ((R₀.L : ℝ) ^ mM + 1) ^ 4 := by
        rw [hSL, 𝒢.mM_eq]; push_cast; rfl
      rw [hP]
      refine le_trans hV2 ?_
      rw [hU, hcast, hm1', hNtE, hSh, hSL, 𝒢.mM_eq, ← hD]
      have e1 : Real.exp (-(4 / 5 * κ * linearSize 𝒢.S n Y)) = Real.exp (-(4 / 5) * κ * linearSize 𝒢.S n Y) :=
        congrArg Real.exp (by ring)
      rw [e1]
      refine mul_le_mul_of_nonneg_right (hv.trans ?_) (Real.exp_pos _).le
      have h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCQ0.le : CV ≤ CQ + CV)
        (mul_nonneg (zero_le_one.trans hE₀1) hεM)
      rw [hεE] at h ⊢
      linarith only [h]
  -- the dependence on the field
  have hlc : ∀ X X₁ : 𝒢.Fld, 𝒢.IsField 𝒞.g εf X → 𝒢.IsField 𝒞.g εf X₁ → 𝒢.AgreeOn Y X X₁ → P.Each fun f => f X = f X₁ := by
    intro X X₁ hX hX₁ hAA
    obtain ⟨-, -, -, -, hr1, hr3⟩ := h3 X hX
    obtain ⟨-, -, -, -, hs1, hs3⟩ := h3 X₁ hX₁
    have hAY : ∀ μ z, levelPoint 𝒢.S n z ∈ Yc → levelPoint 𝒢.S n (z + unit _ μ) ∈ Yc → X μ z = X₁ μ z :=
      fun μ z h1 h2 => hAA μ z (hU ▸ h1) (hU ▸ h2)
    obtain ⟨e1, e2⟩ := hloc U U v v hvl hvl hvs hvs O.σ.cset O.σ.bset hcO hbO (cellsOf 𝒢.S n hmn Y) hadm' hadm'
      ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩ X X₁ (hsm X hX) (hsm X₁ hX₁) hAY
    have eg : ∀ X₂ : 𝒢.Fld, O.PVg hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) (repQuad 𝒢.S n mw hmw' hC Dt.q Dt.c.Ux Dt.c.K Dt.c.ψ Dt.c.p) X₂ =
        O.PVg hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) (Quad.move (S := TT) U v) X₂ :=
      fun X₂ => congrArg (fun Φ => O.PVg hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) Φ X₂) e
    have eJ : ∀ X₂ : 𝒢.Fld, VJQ 𝒢.S n mw hmw' hC hG O.σ.cset O.σ.bset rM 𝒞.g (rUnion 𝒢.S n)
        (repQuad 𝒢.S n mw hmw' hC Dt.q Dt.c.Ux Dt.c.K Dt.c.ψ Dt.c.p) (cellsOf 𝒢.S n hmn Y) X₂ =
        VJQ 𝒢.S n mw hmw' hC hG O.σ.cset O.σ.bset rM 𝒞.g (rUnion 𝒢.S n) (Quad.move (S := TT) U v) (cellsOf 𝒢.S n hmn Y) X₂ :=
      fun X₂ => congrArg (fun Φ => VJQ 𝒢.S n mw hmw' hC hG O.σ.cset O.σ.bset rM 𝒞.g (rUnion 𝒢.S n) Φ
        (cellsOf 𝒢.S n hmn Y) X₂) e
    have e1' : O.PVg hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) (repQuad 𝒢.S n mw hmw' hC Dt.q Dt.c.Ux Dt.c.K Dt.c.ψ Dt.c.p) X =
        O.PVg hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) (repQuad 𝒢.S n mw hmw' hC Dt.q Dt.c.Ux Dt.c.K Dt.c.ψ Dt.c.p) X₁ :=
      (eg X).trans (Eq.trans e1 (eg X₁).symm)
    have hVV : P.V X = P.V X₁ := by
      rw [hP]
      refine (hPV X hX).trans (Eq.trans ?_ (hPV X₁ hX₁).symm)
      exact VpairQ_congr_A 𝒢.S n mw hmw' hC O.hD hG hj hsz.lev hsz.threeL (by omega) O.pf hmn hκp0 O.σ.cset O.σ.bset hcO rM
        𝒞.g _ U _ v _ e hvl hvs (critQuad_lieCQuad hG _ _ hcJ) (fun _ _ _ => neg_zero.symm) _ _
        (fun i hi => notMem_consK12_of_top hi) _ _ _
        (fun i _ X => consKfP_formP 𝒢.S n mw hmw' hC hG 𝒢.Q 𝒢.OD _ _ O.cZ _ _ _ _ (Nat.succ_le_of_lt hj) hRS hΩ2 (by omega) hmn i X)
        (fun i _ X => critKf_formP 𝒢.S n mw hmw' hC hj 𝒢.Q 𝒢.OD _ _ O.cZ gp _ _ _ hRS hΩ2 (by omega) hmn i X)
        (cellsOf 𝒢.S n hmn Y) X X₁ _ _ e1' ((eJ X).trans (e2.trans (eJ X₁).symm)) hAY (transA_agree 𝒢.S n _ hAY)
        (fun A hA i hi => by
          rcases hA with rfl | rfl
          · exact ⟨(hr1 i hi).2.1, (hr1 i hi).2.2.1, (hr1 i hi).2.2.2.1⟩
          · exact ⟨(hs1 i hi).2.1, (hs1 i hi).2.2.1, (hs1 i hi).2.2.2.1⟩)
        (fun A hA Y₀ hY₀ i hi => by
          rcases hA with rfl | rfl
          · exact ⟨(hr3 Y₀ hY₀ i hi).2.1, (hr3 Y₀ hY₀ i hi).2.2.1, (hr3 Y₀ hY₀ i hi).2.2.2.1⟩
          · exact ⟨(hs3 Y₀ hY₀ i hi).2.1, (hs3 Y₀ hY₀ i hi).2.2.1, (hs3 Y₀ hY₀ i hi).2.2.2.1⟩)
    have hVr : P.V'' X = P.V'' X₁ := by
      have h1 := congrArg₂ (· - ·) hVV e1'
      rw [hP] at h1 ⊢
      exact h1
    refine ⟨hVV, ?_, hVr⟩
    have h1 := (hbd X hX).eq
    have h2 := (hbd X₁ hX₁).eq
    rw [hVV, hVr] at h1
    exact add_right_cancel (h1.symm.trans h2)
  -- the potential of the pair is the rotated one
  intro A hA
  have hPE : pairPot O gp hmc hRS hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ αp₀ αp₁ (𝒞.args Y) Y r₁ =
      P.rotate (fun x => (Dt.u x)⁻¹) := by
    rw [hP, hDt]; exact dite_eq_left hne
  have huG : ∀ x, (Dt.u x)⁻¹ ∈ G.carrier := fun x => G.carrier.inv_mem (Dt.hu x)
  have hAu := hA.adField huG (carrier_le_complexified G hGc hconn)
  rw [hPE]
  exact ⟨Potential.rotate_bounds huG (hbd _ hAu), fun A₁ hA₁ hAA =>
    hlc _ _ hAu (hA₁.adField huG (carrier_le_complexified G hGc hconn)) (fun μ x h1 h2 => congrArg (Ad _) (hAA μ x h1 h2))⟩

end RetainedUnit
end CoreLean

end
