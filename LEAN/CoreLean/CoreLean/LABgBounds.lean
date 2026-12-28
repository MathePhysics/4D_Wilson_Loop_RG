module

public import CoreLean.LAIII38
public import CoreLean.LABgDefs
public import CoreLean.LABgNumbers
public import CoreLean.LABgTerms
public import CoreLean.LABgSmall

@[expose] public section

/-! # The background potential: the bounds `eq:localised-action-bounds`

BALABAN_CORE.tex, `prop:localised-action`(iii) at the background, for the potential `bgPot` of the objects of a step:
`localised_action_iii_bg` with the numbers of `LABgSmall`. The rows of `𝔟(A)` and the constituents have the properties
which (i), (iv), and the locality in `A` use. -/

open Set Filter Topology
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq 𝒢.S n mw hmw' hC

/-- **The bounds at the background** (see the module documentation). -/
theorem bg_bounds (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) (hsimple : SimpleLie hG) {rM : ℝ} (hrM : 0 < rM) (ρ : RefNumbers)
    (hρ₆ : 0 < ρ.a₆) (hρC : 0 < ρ.C₂₀) (hρδ : 0 < ρ.δ₆) (hρt : 0 < ρ.Ct) (hρs : 1 ≤ ρ.Cs)
    (hPol : Cover.PolarisationProperty G hG R₀ P₀ ρ.a₆ ρ.C₂₀ ρ.δ₆ ρ.Ct) {βd : ℝ} (hβ0 : 0 < βd) (hβb : βd ≤ P₀.βb)
    (hβ1 : βd ≤ 1) :
    ∃ (cu : ℝ) (m₁ R₁ : ℕ) (CS a CE δE : ℝ) (q : ℕ), 0 < cu ∧ 0 < a ∧ a ≤ 1 ∧ 0 < CE ∧ 0 < δE ∧
    ∀ F : WalkNums, F.β = βd → F.ccube ≤ cu → F.ccube ≤ 1 / 256 → ∀ c₁₂ C₁₉ C₁₇ : ℝ, 0 < c₁₂ → 0 ≤ C₁₉ → 0 ≤ C₁₇ →
    ∃ crl cα : ℝ, 0 < crl ∧ 0 < cα ∧ ∀ κ : ℝ, kappaL ≤ κ → ∀ mm : ℝ, 0 < mm → mm ≤ a →
    ∃ C₁₀ εf₀ : ℝ, 0 < C₁₀ ∧ 0 < εf₀ ∧ ∀ εf : ℝ, 0 < εf → εf ≤ εf₀ →
    ∀ γ : ℝ, γ ≤ crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) → ∀ mM : ℕ, CE * Real.exp (-(δE * (R₀.L : ℝ) ^ mM)) ≤ mm →
    ∀ α₀ α₁ E₀ : ℝ, 0 < α₀ → 0 < α₁ → min α₀ α₁ = mm → 1 ≤ E₀ →
    ∀ (ν : SettingNumbers), ν.βd = βd → P₀.ϱ ≤ ν.layer.ϱb →
    ∀ (aV0 aV1 B₃ εBF cloc : ℝ) (k n : ℕ) (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM) (αb : ℝ),
      0 < αb → (R₀.L : ℝ) ^ mM * αb ≤ cα * mm → RegularOn 𝒢.S hG 𝒢.W 𝒢.D.U αb → αb ≤ P₀.aV0 →
      2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM →
    ∀ (hj : n < 𝒢.S.k) (mw : ℕ) (hmw' : mw ≤ (oldSeq 𝒢.S n).mM) (hC : RetainedBaseCells (oldSeq 𝒢.S n) mw) (B a₃ a₅ : ℝ)
      {ΩD : Set (Tor (ellT (TT).L (TT).mT))} [Fact (𝒢.S.IsWide ΩD)] (O : StepObjs hG rM F hj hmw' hC ΩD 𝒢.Q 𝒢.D.U γ B (2 ^ (10 : ℕ) * κ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇),
      StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS P₀.δ →
    ∀ (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀) (A : 𝒢.Fld),
      𝒞.g * ‖A‖ < εf → BgArgs 𝒢.OD 𝒞.T 𝒢.D.U → ∀ Y : Set 𝒢.Tr, IsLocDomain 𝒢.S n Y → Y.Nonempty →
      O.RowsLe 𝒞.g A ∧ O.TermsGood 𝒢.OD hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ (2 ^ (10 : ℕ) * κ) A ∧
      (∀ b b', ‖(bgPot O hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ Y).Qf A b b'‖ ≤
        C₁₀ * εf * ((R₀.L : ℝ) ^ mM) ^ q * Real.exp (-2 * κ * (linearSize 𝒢.S n Y + 𝒢.card Y))) ∧
      ‖(bgPot O hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ Y).V'' A‖ ≤
        C₁₀ * E₀ * εf * ((R₀.L : ℝ) ^ mM) ^ q * Real.exp (-(4 / 5) * κ * linearSize 𝒢.S n Y) := by
  have hLp := R₀.Lpos
  have hL1 : (1 : ℝ) < (R₀.L : ℝ) := by exact_mod_cast (show 1 < R₀.L by omega)
  have hh28 : 28 ≤ 2 * hS R₀ + 1 := by change 28 ≤ 2 * ((R₀.L - 1) / 2) + 1; obtain ⟨r, hr⟩ := R₀.L_odd; omega
  have hP₀δ : 0 < P₀.δ := P₀.δ_pos
  obtain ⟨m₁, hBox⟩ := retained_landau_box R₀ G hG hGc hconn
  have hSize : 2 ≤ 21 * R₀.L * R₀.L ^ m₁ := by
    have h1 : 1 ≤ R₀.L ^ m₁ := Nat.one_le_pow _ _ hLp
    calc 2 ≤ 21 * R₀.L * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  obtain ⟨c₀r, Krl, cm, cQ, CJ₁, CJ₂, CdJ, c₅, B₂, cbt, a₆, c₁₅, cζ, cζ', c₀, a, C, C₂₀, c₁₅', CM, pns, c₀₂, a₂, Cct,
    hc₀r, hcm, hcQ, hCJ₁, hCJ₂, hCdJ, hK1, hc₅, hB₂, hcbt, ha₆, hc₁₅, hcζ, hcζ', hc₀, ha, hCp, hC₂₀, hc₁₅', hCM, hc₀₂, ha₂,
    hCct, HB⟩ := localised_action_iii_bg G hG hGc hconn hN (hS R₀) hh28 rM hrM R₀ (by omega) P₀ hP₀ hSize hBox hsimple
      hρ₆ hρC hρδ hρt hρs hPol βd hβ0 hβ1
  obtain ⟨am, ham⟩ : ∃ x, x = min (min (min a₆ a) (min a₂ ρ.a₆)) 1 := ⟨_, rfl⟩
  have ham0 : 0 < am := by rw [ham]; exact lt_min (lt_min (lt_min ha₆ ha) (lt_min ha₂ hρ₆)) one_pos
  have hama : am ≤ a₆ ∧ am ≤ a ∧ am ≤ a₂ ∧ am ≤ ρ.a₆ ∧ am ≤ 1 := by
    have h := ham.le
    obtain ⟨h1, h2⟩ := le_min_iff.1 h
    obtain ⟨h3, h4⟩ := le_min_iff.1 h1
    exact ⟨(le_min_iff.1 h3).1, (le_min_iff.1 h3).2, (le_min_iff.1 h4).1, (le_min_iff.1 h4).2, h2⟩
  clear ham
  obtain ⟨hm₆, hma, hm₂, hmρ, hm1⟩ := hama
  refine ⟨c₀r, m₁, 21 * R₀.L, C, am, CM, 1 / 2 * (P₀.δ / 2), pns + 14, hc₀r, ham0, hm1, hCM, by positivity, ?_⟩
  intro F hFβ hFc hF256 c₁₂ C₁₉ C₁₇ hc₁₂ hC₁₉ hC₁₇
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  have hcrl := crl₀_pos (c₁₂ := c₁₂) (C₁₉ := C₁₉) (β := F.β) (zero_le_one.trans hK1) hcm hG hrM R₀ hc₁₂ hC₁₉ hθ
    (one_pos : (0 : ℝ) < 1) (le_refl (0 : ℝ))
  obtain ⟨crl, hcrlE⟩ : ∃ x, x = crl₀ Krl cm hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β 1 0 := ⟨_, rfl⟩
  rw [← hcrlE] at hcrl
  obtain ⟨cA, hcA, HA⟩ := exists_alphaCond P₀ hP₀ (B₂ := B₂) hc₀ hc₅ hcbt hC₁₇
  obtain ⟨cB, hcB, HA'⟩ := exists_alpha hc₀₂ (Real.sqrt_nonneg (N : ℝ)) (sq_nonneg (R₀.L : ℝ)) hCct.le hCp.le hC₁₇
  refine ⟨crl, min cA cB, hcrl, lt_min hcA hcB, fun κ hκ mm hmm hmma => ?_⟩
  -- the numbers `κ`
  have hκ15 : (32768 : ℝ) ≤ κ := by unfold kappaL at hκ; norm_num at hκ; exact hκ
  have hlog1 := Real.log_two_lt_d9
  have hlog0 := Real.log_two_gt_d9
  have hmm1 : mm ≤ 1 := hmma.trans hm1
  obtain ⟨Nt, hNt, hLNt⟩ := exists_Nt R₀.L (by omega) hmm hmm1
  have hκB : 0 ≤ κ - 2 ^ 9 * (6 * Real.log 2 + 1) := by linarith only [hκ15, hlog1]
  -- the numbers of the rows
  have hCul : 0 ≤ Cul (hS R₀) rM := by unfold Cul; positivity
  have hLr : 0 ≤ Lr (hS R₀) := (Lr_pos (hS R₀)).le
  have ha7 : 0 < a7 (hS R₀) rM := a7_pos hrM
  obtain ⟨W, hW⟩ : ∃ W : ℝ, W = ‖(G.lieCSubmodule hG).subtypeL.comp (lieCProj hG)‖ *
    (1 + 2 * Lr (hS R₀) ^ 3 * Cul (hS R₀) rM) * (1 + 2 * Lr (hS R₀) ^ 3 * Cul (hS R₀) rM * a7 (hS R₀) rM) := ⟨_, rfl⟩
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have hc1 := CoreLean.WalkFamilies.c1_pos R₀ (α := 1 / 2) (δ := F.δ / 4 / 2) (by norm_num) (by positivity)
  obtain ⟨Kη, hKη⟩ : ∃ K : ℝ, K = 20 * C₁₉ * R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) *
    Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * W + 1 := ⟨_, rfl⟩
  have hKη0 : 0 < Kη := by rw [hKη]; positivity
  have hrs : 0 < crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) := mul_pos hcrl (Real.exp_pos _)
  obtain ⟨εf₀, hεf₀, HE⟩ := exists_eps (K := 1 + 2 * Lr (hS R₀) ^ 3 * Cul (hS R₀) rM)
    (P := Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * W) (b' := 2 + cζ') (L₂ := (R₀.L : ℝ) ^ 2)
    hrs ha7 (by positivity) (by positivity) hc₁₂ hKη0 hc₁₅ hCct.le hCp.le (by positivity) (sq_nonneg _) hmm
  -- the constant
  have hCb := refCb_nonneg (C₂₀ := ρ.C₂₀) (mm := mm) hρδ hρt.le (zero_le_one.trans hρs)
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = 3 / 2 * detK hG * 2 * Lr (hS R₀) ^ 3 * 4 * Cul (hS R₀) rM *
    (1 + 2 * Lr (hS R₀) ^ 3 * CJ₁) + CdJ * ((1 + 2 * Lr (hS R₀) ^ 3 * CJ₂) +
      2 * Lr (hS R₀) ^ 3 * Cul (hS R₀) rM * (1 + 2 * Lr (hS R₀) ^ 3 * CJ₂) ^ 2) := ⟨_, rfl⟩
  have hD0 : 0 ≤ D := by have := (detK_pos hG).le; rw [hD]; positivity
  obtain ⟨CV, hCV, HV⟩ := rest_const_le (D := D) (X₁ := ((2 * (2 * R₀.L ^ 2 + 3) ^ 4 + 1 : ℕ) : ℝ))
    (X₂ := ((4 ^ 4 * (2 * (R₀.L ^ 3 + 3) ^ 4 + 1) : ℕ) : ℝ)) (cζ := cζ) (s := Real.sqrt N) (b' := 2 + cζ') (c₁₅ := c₁₅)
    (κ₁ := 2 ^ (10 : ℕ) * κ) (C := C) (C₂₀ := C₂₀) (c₁₅' := c₁₅') (δ := P₀.δ) (β := βd) (Kη := Kη)
    (Cb := (N : ℝ) * refCb ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs mm) Nt pns hD0 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hL1 hcζ.le
    (Real.sqrt_nonneg _) (by positivity) hc₁₅ hmm hCp.le hC₂₀.le hP₀δ hβ0 hκB (by linarith only [hκ15]) hKη0.le
    (by positivity)
  obtain ⟨CQ, hCQ⟩ : ∃ CQ : ℝ, CQ = 243 * crl⁻¹ ^ 3 *
    (16 * (252 * 16 * (Real.sqrt N * (10 * cQ) + 10 * (1 / 512)) * (1 / 512 / 5) * (R₀.L : ℝ) ^ 12) * Real.exp 256 +
      1 * (3 * (2 * (hS R₀ : ℝ) + 1) ^ 4) * Real.exp 32) * Real.exp (640 * (2 ^ (10 : ℕ) * κ)) := ⟨_, rfl⟩
  have hCQ0 : 0 < CQ := by rw [hCQ]; positivity
  refine ⟨CQ + CV, εf₀, by positivity, hεf₀, ?_⟩
  intro εf hεf hεfle γ hγ mM hmM α₀ α₁ E₀ hα₀ hα₁ hmin hE₀1 ν hνβ hνϱ aV0 aV1 B₃ εBF cloc k n 𝒢 αb hαb hαM hreg hαaV hMQ
    hj mw hmw' hC B a₃ a₅ ΩD hWD O hsz hmn 𝒞 hE₀ A hA hargs Y hY hYne
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, q8⟩ := HE εf hεf hεfle
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSLr : (𝒢.S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hMe : (𝒢.S.L : ℝ) ^ 𝒢.S.mM = (R₀.L : ℝ) ^ mM := by rw [hSLr, 𝒢.mM_eq]
  have hM1 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ mM := one_le_pow₀ hL1.le
  have hNtE : 𝒢.OD.Nt = Nt := by
    have h := 𝒢.Nt_least; rw [hSLr] at h; exact h.unique hNt
  have hsep : 27 ≤ 𝒢.S.R := 𝒢.step.sep
  have hr : rStarRL Krl cm hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β 1 0 (2 ^ (10 : ℕ) * κ) =
      crl * Real.exp (-(128 * (2 ^ (10 : ℕ) * κ))) := by
    unfold rStarRL; rw [crlRL_eq Krl cm hG rM 𝒢.L_eq, hcrlE]
  -- the background
  have hSN : 𝒢.Q.P.SameNumbers P₀ := 𝒢.numbers.P_eq
  have hPg : 𝒢.Q.P.Good := DerivedConstants.good_of_sameNumbers hSL hSN hP₀
  have hβQ : 𝒢.Q.βd = βd := 𝒢.numbers.βd_eq.trans hνβ
  obtain ⟨-, -, -, haV0Q, -, -, -, -, -, -, -, -, -, -, hϱQ, hβbE⟩ := id hSN
  have hϱ : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb := by rw [hϱQ, 𝒢.numbers.layer_eq]; exact hνϱ
  have hβbQ : 𝒢.Q.βd ≤ 𝒢.Q.P.βb := by rw [hβbE, hβQ]; exact hβb
  have hα' : (R₀.L : ℝ) ^ mM * αb ≤ cA * mm ∧ (R₀.L : ℝ) ^ mM * αb ≤ cB * mm :=
    ⟨hαM.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmm.le),
      hαM.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmm.le)⟩
  obtain ⟨p1, p2, p3, p4, p5⟩ := HA' _ mm αb hM1 hmm hmm1 hαb hα'.2
  -- the old terms
  obtain ⟨hm1', T, c_u, ℓr, hTE, hTd, hcu, hℓr, hβw⟩ := 𝒞.exists_small hGc hP₀ hsimple hρδ hρt (zero_le_one.trans hρs) hE₀1
    hPol hϱ hMQ h28 hβbQ hα₀ hα₁ hmin ham0 hmρ hmma (by linarith only [hκ15, hlog1])
  have hα₀m : mm ≤ min α₀ am := hm1' ▸ min_le_left _ _
  have hAC := HA 𝒢.S 𝒢.Q hSL hSN αb mm (min α₀ am) hαb hmm hmm1 hα₀m (by rw [hMe]; exact hα'.1)
  -- the cells of `Y`
  have hU : centreYc 𝒢.S n mw hmw' hC (cellsOf 𝒢.S n hmn Y) = Y := cubesOf_cellsOf hmn hY.isCubeUnion
  have hcard : (cellsOf 𝒢.S n hmn Y).card = 𝒢.card Y := by
    have h := coe_cellsOf hmn Y
    unfold StepGeometry.card
    rw [← h, Set.ncard_coe_finset]
  have hcard' : Finset.card (α := Tor (ellT (TT).L (TT).mT)) (cellsOf 𝒢.S n hmn Y) = 𝒢.card Y := hcard
  have hCne : (cellsOf 𝒢.S n hmn Y).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h2 := cubesOf_cellsOf hmn hY.isCubeUnion
    rw [h] at h2
    obtain ⟨y, hy⟩ := hYne
    rw [← h2] at hy
    simp at hy
  have hgn : ‖((𝒞.g : ℝ) : ℂ)‖ = 𝒞.g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos 𝒞.g_pos]
  have hgA : ‖((𝒞.g : ℝ) : ℂ) • A‖ ≤ εf := by rw [norm_smul, hgn]; exact hA.le
  have hmT : 1 ≤ 𝒢.S.mT := by
    by_contra h
    have h1 := 𝒢.wide
    have h2 : 1 ≤ 𝒢.S.L ^ 𝒢.S.mM := Nat.one_le_pow _ _ 𝒢.S.Lpos
    rw [show 𝒢.S.mT = 0 by omega, pow_zero] at h1
    omega
  have hL28 : 28 ≤ 𝒢.S.L := hSL ▸ h28
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hη : 0 < Kη * εf := mul_pos hKη0 hεf
  have hKηW : 20 * C₁₉ * R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) * Real.exp (112 * (2 ^ (10 : ℕ) * κ + 1 / 2)) * (W * εf) ≤
      Kη * εf := by rw [hKη, add_mul, one_mul, mul_assoc _ W εf]; exact le_add_of_nonneg_right hεf.le
  have hspj : ∀ m : Fin (n + 1), ∀ j, j ≤ (m : ℕ) → sp 𝒢.S.L 𝒢.S.k j / sp 𝒢.S.L 𝒢.S.k m ≤ 1 := fun m j h =>
    (div_le_one (Lattices.sp_pos (k := 𝒢.S.k) 𝒢.S.Lpos m)).2 (sp_mono (S := 𝒢.S) h)
  have t1 : Cct * (Kη * εf + Kη * εf + C₁₇ * (R₀.L : ℝ) ^ mM * αb) ≤ mm := by linarith only [q6, p3, hmm]
  have t2 : C * (Kη * εf + C₁₇ * (R₀.L : ℝ) ^ mM * αb) ≤ mm := by linarith only [q7, p4, hmm]
  have t3 : 0 ≤ Kη * εf + C₁₇ * (R₀.L : ℝ) ^ mM * αb := by positivity
  have hNtm : 1 ≤ (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt * min (min α₀ am) (min α₁ am) := by
    have h0 : (0 : ℝ) < (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt := pow_pos (by exact_mod_cast 𝒢.S.Lpos) _
    have h := mul_le_mul_of_nonneg_left (𝒢.Nt_least.1 : ((𝒢.S.L : ℝ) ^ 𝒢.OD.Nt)⁻¹ ≤ mm) h0.le
    rw [mul_inv_cancel₀ h0.ne'] at h
    rw [hm1']; exact h
  have hBβ : ∀ j, 1 ≤ j → j ≤ n → |𝒞.cutβ j| ≤ N * refCb ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs mm * ((R₀.L : ℝ) ^ mM) ^ 10 * E₀ :=
    fun j h1 h2 => by have h := hβw j h1 h2; rwa [hMe] at h
  have h3 := HB 𝒢.S hSh hj mw hmw' hC O.hD hsz.lev hsz.RT2 hsz.RTw hsz.L3w (by omega) hsz.w22
    (fun q => qXT_zero_sub hFc q) (qXT_localDomains hG (F.cE_le.trans hF256) F.cE_le hF256 F.RX γ F.β) O.pf O.loc O.mono
    (by linarith only [hκ15]) (by omega) hsz.RM2 hsz.RMT hθ hsz.r14 hC₁₉ hsz.M6 hsz.w66 hsz.mM1 hsz.LRM hsz.RM1 hsz.exp8
    (κ₁ := 2 ^ (10 : ℕ) * κ) (by linarith only [hκ15]) rfl hc₁₂ one_pos (le_refl (0 : ℝ)) (hr ▸ hγ) hmn 𝒞.g 𝒞.g_pos
    𝒢.D.U (bgV hG (TT) 𝒢.D.U) O.bg.lie O.bg.skew O.bg.adm O.σ (by rw [hSh]; omega) hmT
    (O.σ_ref.trans (by rw [O.bg.conf]; rfl)) (fun c hc => (O.σ_c c).1 hc) (fun b hb => (O.σ_b b).1 hb) 𝒢.D.U O.bg.conf
    (show 2 ≤ 𝒢.S.L by omega) hsz.R27T hsz.r12 hsz.c1nn (show 9 ≤ 𝒢.S.L by omega) hsz.N4 hsep
    (𝒢.step.empty (n + 2) (by omega)) (by omega) hsz.L2M hsz.L3M 𝒢.wide hsz.M6 hsz.m₁_le hsz.R₁_le
    𝒢.Q hSL hSN hϱ hMQ hPg hβQ hβb hβbQ (hFβ.trans hβQ.symm) 𝒢.OD
    (lt_min hα₀ ham0) (lt_min hα₁ ham0) ((min_le_right _ _).trans hm₆) ((min_le_right _ _).trans hm₆)
    ((min_le_right _ _).trans hma) ((min_le_right _ _).trans hma) ((min_le_right _ _).trans hm₂)
    ((min_le_right _ _).trans hm₂) (one_pos.trans_le hE₀1) T (fun j => (𝒞.cutT hE₀ j).E) hTE 𝒞.cutβ O.cZ
    𝒢.near (hreg.mono (haV0Q ▸ hαaV)) (𝒢.critical (by have := hsz.M6; omega) hsz.RM2)
    (fun j X z hτ => by rw [hTd j]; exact hargs j X z hτ) hαb hC₁₇ hreg hAC.sm (by rw [hMe]; exact p1) hAC.h16 hAC.h20 hAC.c
    hAC.Lc hAC.Bc hAC.adm hAC.aV1 hAC.α (by rw [hSLr]; exact p2) O.cc O.gg (fun m k _ => O.cube m k) O.c₀ c_u hsz.C_le
    hsz.rate hsz.ng hsz.half (by linarith only [hκ15, hlog1])
    (by rw [hm1', hMe]; refine le_trans (le_of_eq ?_) hmM; ring_nf) (fun j => 𝒞.cutβ j / N) ℓr hcu hℓr
    (fun j => (mul_div_cancel₀ _ hNpos.ne').symm) (Bβ := N * refCb ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs mm * ((R₀.L : ℝ) ^ mM) ^ 10 * E₀)
    (by positivity) hBβ (by linarith only [hκ15]) (by linarith only [hκ15]) (by linarith only [hκ15])
    (by linarith only [hκ15, hlog1]) (by linarith only [hκ15, hlog1]) hsz.exp4 (pns + 14) (by omega) εf (Kη * εf) hεf
    (hr ▸ q1) (by rw [hSh]; exact q2) (by rw [hSh, ← hW, ← mul_assoc]; exact q3)
    (by rw [hSh, ← hW, c1_eq (T := TT) (R₀ := R₀) hSL]; exact hKηW) hη (by rw [hm1']; exact q4)
    (by rw [hMe]; exact t1.trans hmm1) hNtm (by rw [hMe]; exact t2.trans hmm1)
    (fun m j _ hjm => by
      rw [hMe, hm1', mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hCp.le) t2
      exact mul_le_of_le_one_left t3 (hspj m j (by omega)))
    (by rw [hNtE, hm1', hSLr]; exact hLNt) (by rw [hSLr]; exact q8) A hgA (cellsOf 𝒢.S n hmn Y)
    (Finset.mem_powerset.1 (cellsOf_mem_powerset hmn Y)) hCne (hU.symm ▸ hY)
  obtain ⟨-, hform, hrest, -, -, hrows, hgood⟩ := h3
  have hTG : ∀ i ∈ consK12 𝒢.OD (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD).toFinset ∪ consK3 𝒢.S n, _ :=
    fun i hi => (hgood i hi).1
  have hεM : 0 ≤ εf * ((R₀.L : ℝ) ^ mM) ^ (pns + 14) := by positivity
  refine ⟨hrows, hTG, fun b b' => ?_, ?_⟩
  · -- the form
    refine (norm_bondForm_le (O.VgF hmn 𝒞.g (cellsOf 𝒢.S n hmn Y) A) b b').trans ((hform b.1 b'.1).trans ?_)
    rw [hU, hcard', crlRL_eq Krl cm hG rM 𝒢.L_eq, ← hcrlE, hSh, hMe, hSLr, ← hCQ]
    have e : Real.exp (-(2 * κ * (linearSize 𝒢.S n Y + (𝒢.card Y : ℝ)))) =
        Real.exp (-2 * κ * (linearSize 𝒢.S n Y + 𝒢.card Y)) := congrArg Real.exp (by ring)
    rw [e]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    have h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCV : CQ ≤ CQ + CV) hεM
    linarith only [h]
  · -- `𝐕''`
    have hv := HV mM E₀ εf (Kη * εf) αb (N * refCb ρ.C₂₀ ρ.δ₆ ρ.Ct ρ.Cs mm * ((R₀.L : ℝ) ^ mM) ^ 10 * E₀) hE₀1 hεf.le rfl q5
      hαb.le p5 le_rfl
    have hcast : (((𝒢.S.L ^ 𝒢.S.mM + 1) ^ 4 : ℕ) : ℝ) = ((R₀.L : ℝ) ^ mM + 1) ^ 4 := by
      rw [hSL, 𝒢.mM_eq]; push_cast; rfl
    refine hrest.trans ?_
    rw [hU, hcast, hm1', hNtE, hSh, hSL, 𝒢.mM_eq, ← hD]
    have e : Real.exp (-(4 / 5 * κ * linearSize 𝒢.S n Y)) = Real.exp (-(4 / 5) * κ * linearSize 𝒢.S n Y) :=
      congrArg Real.exp (by ring)
    rw [e]
    refine mul_le_mul_of_nonneg_right (hv.trans ?_) (Real.exp_pos _).le
    have h := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCQ0.le : CV ≤ CQ + CV)
      (mul_nonneg (zero_le_one.trans hE₀1) hεM)
    linarith only [h]

end RetainedUnit
end CoreLean

end
