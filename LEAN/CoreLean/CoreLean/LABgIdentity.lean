module

public import CoreLean.LABgPot
public import CoreLean.LABgDefs
public import CoreLean.LABgNumbers
public import CoreLean.LABgSmall
public import CoreLean.LAStepSupport
public import CoreLean.LAStepIdentityAt
public import CoreLean.StepFieldsExist

@[expose] public section

/-! # The identity (i) of `prop:localised-action` at the background of a step

BALABAN_CORE.tex, `prop:localised-action`(i): `IdentityAt` for the potential `bgPot` of the objects of a step. The chart
is the one of `prop:action-fluctuation` (`action_fluctuation`) for the coordinate setting of the objects, and the
identity is `step_identity`. The field is so small that the rows of `B'(gA)` satisfy the conditions of the walk
expansions. The rows of `𝔟(A)` and the constituents have their properties by (iii). -/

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

/-- **(i) at the background** (see the module documentation). -/
theorem bg_identity (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (hN : 1 ≤ N) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L)
    (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) {rM : ℝ} (hrM : 0 < rM) {rL : ℝ}
    (hLog : ∀ W : Matˣ, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ rL → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrMG : rM ≤ rL / (16 * Lr (hS R₀))) {ā : ℝ} (hā : 0 < ā) (C : ℝ) :
    ∃ (md R₂ Nw : ℕ) (aV0 aV1 B₃ εs a₈ : ℝ) (cu : ℝ) (m₁ R₁ : ℕ) (a : ℝ), 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < εs ∧ 0 < a₈ ∧
      0 < cu ∧ 0 < a ∧ OrbitBound ā C aV0 aV1 B₃ ∧ StepDataExist hG R₀.L aV0 aV1 B₃ εs ∧ StepFieldsExist hG R₀ rM aV0 aV1 B₃ εs ∧
    ∀ F : WalkNums, F.ccube ≤ cu → F.ccube ≤ 1 / 256 → ∀ c₁₂ C₁₉ C₁₇ : ℝ, 0 < c₁₂ → 0 ≤ C₁₉ → 0 ≤ C₁₇ →
    ∃ crl cα : ℝ, 0 < crl ∧ 0 < cα ∧ ∀ κ₁ : ℝ, 2 ≤ κ₁ → ∀ mm : ℝ, 0 < mm → mm ≤ a → mm ≤ 1 →
    ∀ a₃ a₅ : ℝ, 0 < a₃ → 0 < a₅ → ∀ γ : ℝ, 0 < γ → γ ≤ crl * Real.exp (-(128 * κ₁)) →
    ∃ εf₀ : ℝ, 0 < εf₀ ∧ ∀ εf : ℝ, εf ≤ εf₀ →
    ∀ (ν : SettingNumbers) (κ : ℝ) (ρ : RefNumbers) (α₀ α₁ E₀ : ℝ), 0 < α₀ → 0 < α₁ → min α₀ α₁ = mm →
      ν.βd ≤ P₀.βb → 0 ≤ ν.βd → F.β = ν.βd → P₀.ϱ ≤ ν.layer.ϱb →
    ∀ (cloc : ℝ) (k n mM : ℕ) (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εs cloc k n mM) (αb : ℝ),
      0 < αb → (R₀.L : ℝ) ^ mM * αb ≤ cα * mm → B₃ * 𝒢.D.ε₁ ≤ αb →
      2 * (27 + 𝒢.S.L) * 𝒢.S.L ^ 𝒢.Q.mc ≤ 𝒢.S.L ^ 𝒢.S.mM →
    ∀ (hmd : md ≤ 𝒢.S.mM), R₂ ≤ (reblockOf 𝒢.S md hmd).R →
    ∀ (hj : n < 𝒢.S.k) (mw : ℕ) (hmw' : mw ≤ (oldSeq 𝒢.S n).mM) (hC : RetainedBaseCells (oldSeq 𝒢.S n) mw) (B : ℝ)
      (_ : md ≤ mw) (_ : Nw ≤ 𝒢.S.L ^ mw) (_ : IsWalkSupport 𝒢.S n mw F.RW 𝒢.ΩD 𝒢.W)
      (O : StepObjs hG rM F hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B (κ₁ + 1 / 2) c₁₂ C₁₉ a₃ a₅ αb C₁₇) (CS δ₀ : ℝ),
      StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀ →
    ∀ (hmn : 𝒢.S.mM + n ≤ (TT).mT + (TT).k) (𝒞 : StepCouplings ρ 𝒢 α₀ α₁ E₀) (hE₀ : 0 ≤ E₀), BgArgs 𝒢.OD 𝒞.T 𝒢.D.U →
      (∀ A, 𝒢.IsRealField 𝒞.g εf A → O.RowsLe 𝒞.g A ∧
        O.TermsGood 𝒢.OD hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ κ₁ A) →
      IdentityAt 𝒢 𝒞 rM a₈ εf (bgPot O hmn 𝒞.g (fun j => (𝒞.cutT hE₀ j).E) 𝒞.cutβ) := by
  have hLp := R₀.Lpos
  have hL1 : (1 : ℝ) < (R₀.L : ℝ) := by exact_mod_cast (show 1 < R₀.L by omega)
  have hh28 : 28 ≤ 2 * hS R₀ + 1 := by change 28 ≤ 2 * ((R₀.L - 1) / 2) + 1; obtain ⟨r, hr⟩ := R₀.L_odd; omega
  obtain ⟨md, R₂, Nw, aV0, aV1, B₃, εs, a₈, Cpf, a₄, B_H, C₆, a₅', B₅, haV1, hB₃, hεs, ha₈, ha₄, hBH, ha₈5, -, hSD, hbd, HAF⟩ :=
    action_fluctuation hG hGc hconn R₀ hrM hā C
  have hFE : StepFieldsExist hG R₀ rM aV0 aV1 B₃ εs := by
    refine ⟨md, R₂, Nw, a₈, a₄, ha₈, ha₄, fun S n hm hL hn hR₂ hw hΩ2 Ω W hWD hC mw RW hWs hNw D σ h1 h2 h3 h4 => ?_⟩
    have hSh : hS S = hS R₀ := by change (S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hL]
    have hmT : 1 ≤ S.mT := by
      by_contra h
      have h5 : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ S.Lpos
      rw [show S.mT = 0 by omega, pow_zero] at hw
      omega
    have hrMG' : rM ≤ rL / (16 * Lr (hS S)) := by rw [hSh]; exact hrMG
    obtain ⟨d, hd, hall, hMR, -⟩ := HAF S n hm hL hn hR₂ hw hΩ2 Ω W hWD hC hWs hNw D hLog hrMG' σ h1 h2 h3 h4
    exact ⟨_, _, _, d, fun g A hA r1 b hb r2 => hd.min_inputs hGc hrM (by rw [hSh]; omega) hmT hn σ h4 (fun b hb => (h3 b).1 hb) hLog hrMG' hb
      (fun B' h1 h2 h3 => ⟨(hall B' h1 h2 h3).1, fun Un hUn => ((hall B' h1 h2 h3).2 Un hUn).2⟩) hMR g A hA r1 r2⟩
  obtain ⟨m₁, hBox⟩ := retained_landau_box R₀ G hG hGc hconn
  have hSize : 2 ≤ 21 * R₀.L * R₀.L ^ m₁ := by
    have h1 : 1 ≤ R₀.L ^ m₁ := Nat.one_le_pow _ _ hLp
    calc 2 ≤ 21 * R₀.L * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h1
  obtain ⟨c₀r, Krl, cm, c₀, a, Cg, ρg, Cct, c₅, B₂, cbt, c₁₅, hc₀r, hK1, hcm, hc₀, ha, hCg, hρg, hCct, hc₅, hB₂, hcbt, hc₁₅,
    HI⟩ := step_identity G hG hGc hconn hN (hS R₀) hh28 rM hrM R₀ h28 P₀ hP₀ hSize hBox
  obtain ⟨-, -, -, haV0', -⟩ := id hP₀
  refine ⟨md, R₂, Nw, aV0, aV1, B₃, εs, a₈, c₀r, m₁, 21 * R₀.L, a, haV1, hB₃, hεs, ha₈, hc₀r, ha, hbd, hSD, hFE, ?_⟩
  intro F hFc hF256 c₁₂ C₁₉ C₁₇ hc₁₂ hC₁₉ hC₁₇
  have hθ : 0 < F.δ / 4 := by have := F.δ_pos; positivity
  obtain ⟨cA, hcA, HA⟩ := exists_alphaCond P₀ hP₀ (B₂ := B₂) hc₀ hc₅ hcbt hC₁₇
  obtain ⟨cB, hcB, HA'⟩ := exists_alpha (s := B₃ / P₀.aV0) (L₂ := (R₀.L : ℝ) ^ 2) (Cct := Cct) (C := Cg / ρg) one_pos
    (by positivity) (sq_nonneg _) hCct.le (by positivity) hC₁₇
  refine ⟨crl₀ Krl cm hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β a₄ B_H, min cA cB,
    crl₀_pos (zero_le_one.trans hK1) hcm hG hrM R₀ hc₁₂ hC₁₉ hθ ha₄ hBH, lt_min hcA hcB, ?_⟩
  intro κ₁ hκ₁ mm hmm hmma hmm1 a₃ a₅ ha₃ ha₅ γ hγ0 hγ
  -- the number `η_T`
  obtain ⟨εT, hεT, HT⟩ := exists_eps (r := 1) (K := 1) (a₇ := 1) (P := 1) (c₁₂ := 1) (Kη := 1) (c₁₅ := c₁₅) (Cct := 2 * Cct)
    (C := 2 * (Cg / ρg)) (b' := 0) (L₂ := 0) one_pos one_pos zero_le_one zero_le_one one_pos one_pos hc₁₅ (by positivity)
    (by positivity) le_rfl le_rfl hmm
  obtain ⟨-, -, -, w1, -, w2, w3, -⟩ := HT εT hεT le_rfl
  rw [one_mul] at w1 w2 w3
  -- the number `η` of the rows
  obtain ⟨η₀, hη₀, Hη⟩ := pf_small_eta (C := C₁₉) (E16 := Real.exp (16 * (κ₁ + 1 / 2)))
    (E112 := Real.exp (112 * (κ₁ + 1 / 2))) (Γ := 5 * (R₀.L : ℝ) ^ (4 : ℕ) * (R₀.L : ℝ) ^ (2 * F.β) * γ) hc₁₂ ha₃ ha₄ ha₅
    (Rd := 2 * a₄) (by positivity)
  -- the bound `b` of `B'(gA)`, and the bound of the rows
  obtain ⟨b, hb⟩ : ∃ b, b = min a₈ (P₀.aV0 / (16 * B₃)) := ⟨_, rfl⟩
  have hB₃0 : 0 < B₃ := one_pos.trans_le hB₃
  have hb0 : 0 < b := by rw [hb]; exact lt_min ha₈ (by positivity)
  have hb8 : b ≤ a₈ := by rw [hb]; exact min_le_left _ _
  have hbV : 16 * B₃ * b ≤ P₀.aV0 := by
    have h : b ≤ P₀.aV0 / (16 * B₃) := by rw [hb]; exact min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h; linarith only [h]
  have hc1 := CoreLean.WalkFamilies.c1_pos R₀ (α := 1 / 2) (δ := F.δ / 4 / 2) (by norm_num) (by positivity)
  obtain ⟨Kr, hKr⟩ : ∃ K, K = 20 * C₁₉ * R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) * Real.exp (112 * (κ₁ + 1 / 2)) := ⟨_, rfl⟩
  have hKr0 : 0 ≤ Kr := by rw [hKr]; positivity
  obtain ⟨η, hη⟩ : ∃ η, η = min η₀ (min b (εT / (Kr + 1))) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; exact lt_min hη₀ (lt_min hb0 (by positivity))
  have hη1 : η ≤ η₀ := by rw [hη]; exact min_le_left _ _
  have hη2 : η ≤ b := by rw [hη]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hη3 : Kr * η ≤ εT := by
    have h : η ≤ εT / (Kr + 1) := by rw [hη]; exact (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith only [h, hη0]
  have hhR : 1 ≤ hS R₀ := by omega
  obtain ⟨εr, hεr, Hr⟩ := rows_uniform hG (hS R₀) hhR hrM hη0
  have hcrl := crl₀_pos (c₁₂ := c₁₂) (C₁₉ := C₁₉) (β := F.β) (zero_le_one.trans hK1) hcm hG hrM R₀ hc₁₂ hC₁₉ hθ ha₄ hBH
  refine ⟨min εr (crl₀ Krl cm hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β a₄ B_H * Real.exp (-(128 * κ₁))),
    lt_min hεr (mul_pos hcrl (Real.exp_pos _)), ?_⟩
  intro εf hεf ν κ ρ α₀ α₁ E₀ hα₀ hα₁ hmin hβb hβd0 hFβ hνϱ cloc k n mM 𝒢 αb hαb hαM hBα hMQ hmd hR₂ hj mw hmw' hC B hdw hNw hWs O CS δ₀
    hsz hmn 𝒞 hE₀ hargs hprop
  have hSL : 𝒢.S.L = R₀.L := 𝒢.L_eq
  have hSLr : (𝒢.S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [hSL]
  have hMe : (𝒢.S.L : ℝ) ^ 𝒢.S.mM = (R₀.L : ℝ) ^ mM := by rw [hSLr, 𝒢.mM_eq]
  have hM1 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ mM := one_le_pow₀ hL1.le
  have hhS : 1 ≤ hS 𝒢.S := by rw [hSh]; exact hhR
  have hmT : 1 ≤ 𝒢.S.mT := by
    by_contra h
    have h1 := 𝒢.wide
    have h2 : 1 ≤ 𝒢.S.L ^ 𝒢.S.mM := Nat.one_le_pow _ _ 𝒢.S.Lpos
    rw [show 𝒢.S.mT = 0 by omega, pow_zero] at h1
    omega
  have hΩ2 : 𝒢.S.Ω (n + 2) = ∅ := 𝒢.step.empty (n + 2) (by omega)
  have hrMG' : rM ≤ rL / (16 * Lr (hS 𝒢.S)) := by rw [hSh]; exact hrMG
  -- the background
  have hSN : 𝒢.Q.P.SameNumbers P₀ := 𝒢.numbers.P_eq
  have hPg : 𝒢.Q.P.Good := DerivedConstants.good_of_sameNumbers hSL hSN hP₀
  obtain ⟨-, -, -, haV0Q, -, -, -, -, -, -, -, -, -, -, hϱQ, hβbE⟩ := id hSN
  have hϱ : 𝒢.Q.P.ϱ ≤ 𝒢.Q.layer.ϱb := by rw [hϱQ, 𝒢.numbers.layer_eq]; exact hνϱ
  have hβbQ : 𝒢.Q.βd ≤ 𝒢.Q.P.βb := by rw [hβbE, 𝒢.numbers.βd_eq]; exact hβb
  have hM3 : 3 ≤ 𝒢.S.L ^ 𝒢.S.mM := by have := hsz.M6; omega
  have hcol : SupportCollar 𝒢.S 𝒢.W := 𝒢.collar hM3
  have hregα : RegularOn 𝒢.S hG 𝒢.W 𝒢.D.U αb := RegularOn.mono ⟨𝒢.D.U_G, 𝒢.D.field_bounds⟩ hBα
  obtain ⟨-, p2, p3, p4, p5⟩ := HA' _ mm αb hM1 hmm hmm1 hαb (hαM.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hmm.le))
  have hαV : B₃ * ((R₀.L : ℝ) ^ 2 * αb) ≤ P₀.aV0 / 512 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ haV0'] at p2; linarith only [p2]
  have hα₀m : mm ≤ min α₀ a := le_min (hmin ▸ min_le_left _ _) hmma
  have hα₁m : mm ≤ min α₁ a := le_min (hmin ▸ min_le_right _ _) hmma
  have hm' : mm ≤ min (min α₀ a) (min α₁ a) := le_min hα₀m hα₁m
  have hAC := HA 𝒢.S 𝒢.Q hSL hSN αb mm (min α₀ a) hαb hmm hmm1 hα₀m
    (by rw [hMe]; exact hαM.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hmm.le))
  -- the chart
  obtain ⟨d, hd, hall, hMR, hlin⟩ := HAF 𝒢.S n hmd hSL hj hR₂ 𝒢.wide hΩ2 𝒢.ΩD 𝒢.W 𝒢.isWide
    (gridDirichlet_cells (TT) hdw O.hD) hWs hNw 𝒢.D hLog hrMG' O.σ O.σ_ref O.σ_c O.σ_b O.σ_real
  have hbO := fun b hb => (O.σ_b b).1 hb
  have hcO := fun c hc => (O.σ_c c).1 hc
  obtain ⟨hW, hcritA, hreal⟩ := hd.fluct_inputs hGc ha₄ (ha₈.trans_le ha₈5) hBH hrM hhS hmT hj O.σ O.σ_real hbO hLog hrMG'
    𝒢.isWide hlin 𝒞.g
  refine ⟨md, hmd, O.σ, Cpf * (B₃ * 𝒢.D.ε₁), a₄, B_H, C₆, d, O.σ_ref, O.σ_c, O.σ_b, O.σ_real, ?_, ?_, ?_⟩
  · intro B' h1 h2 h3 Un hUn
    exact ((hall B' h1 h2 fun μ x h => h3 μ x h).2 Un hUn).1
  · intro A hA Un hUn
    have hgA : ‖((𝒞.g : ℝ) : ℂ) • A‖ < εf := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos 𝒞.g_pos]; exact hA.1.small
    obtain ⟨r1, r2, -⟩ := Hr 𝒢.S hSh hmT hj O.σ (((𝒞.g : ℝ) : ℂ) • A) (hgA.trans_le (hεf.trans (min_le_left _ _)))
    have hBl : ∀ μ x, Bprime O.σ (((𝒞.g : ℝ) : ℂ) • A) μ x ∈ G.lie := Bprime_mem_lie O.σ hhS hmT hj hG hGc O.σ_real hLog hrM
      hrMG' (a8 := ‖((𝒞.g : ℝ) : ℂ) • A‖) r1 (fun ν z => G.smul_mem_lie (hA.2 ν z) 𝒞.g) le_rfl
    have hB8 : ∀ μ x, ‖Bprime O.σ (((𝒞.g : ℝ) : ℂ) • A) μ x‖ ≤ a₈ := fun μ x =>
      ((norm_le_pi_norm (Bprime O.σ (((𝒞.g : ℝ) : ℂ) • A) μ) x).trans
        (norm_le_pi_norm (Bprime O.σ (((𝒞.g : ℝ) : ℂ) • A)) μ)).trans (r2.le.trans (hη2.trans hb8))
    have hB0 : ∀ μ x, (μ, x) ∉ bO 𝒢.S n → Bprime O.σ (((𝒞.g : ℝ) : ℂ) • A) μ x = 0 := fun μ x h =>
      Bprime_support O.σ _ fun h' => h (hbO _ h')
    exact hd.weight hGc hrM hhS hmT hj O.σ O.σ_real hbO hLog hrMG' 𝒢.isWide hlin 𝒞.g A hA.2 Un 𝒢.W
      ((hall _ hBl hB8 fun μ x h => hB0 μ x h).2 Un hUn).1.2.1
  intro A hA Un hUn
  have hgn : ‖((𝒞.g : ℝ) : ℂ)‖ = 𝒞.g := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos 𝒞.g_pos]
  have hgA : ‖((𝒞.g : ℝ) : ℂ) • A‖ < εf := by rw [norm_smul, hgn]; exact hA.1.small
  obtain ⟨r1, r2, r3⟩ := Hr 𝒢.S hSh hmT hj O.σ (((𝒞.g : ℝ) : ℂ) • A) (hgA.trans_le (hεf.trans (min_le_left _ _)))
  obtain ⟨u1, hu⟩ := hd.min_inputs hGc hrM hhS hmT hj O.σ O.σ_real hbO hLog hrMG' hb8
    (fun B' h1 h2 h3 => ⟨(hall B' h1 h2 h3).1, fun Un hUn => ((hall B' h1 h2 h3).2 Un hUn).2⟩) hMR 𝒞.g A hA.2 r1
    (r2.le.trans hη2)
  obtain ⟨u2, u3, u4⟩ := hu Un hUn
  have hUr : RetainedBaseFieldBounds (S := oldSeq 𝒢.S n) hG 𝒢.W Un 𝒢.Q.P.aV0 := by
    refine retainedBaseFieldBounds_mono u3.baseBounds ?_
    rw [haV0Q, hSLr]
    have h1 := mul_le_mul_of_nonneg_left hBα (mul_nonneg hB₃0.le (sq_nonneg (R₀.L : ℝ)))
    linarith only [h1, hαV, hbV, haV0']
  have hr : rStarRL Krl cm hG rM 𝒢.S n mw hmw' hC c₁₂ C₁₉ (F.δ / 4) F.β a₄ B_H κ₁ =
      crl₀ Krl cm hG rM R₀ c₁₂ C₁₉ (F.δ / 4) F.β a₄ B_H * Real.exp (-(128 * κ₁)) := by
    unfold rStarRL; rw [crlRL_eq Krl cm hG rM 𝒢.L_eq]
  have hc1T : (TT).toContSeq.c1 (1 / 2) (F.δ / 4 / 2) = R₀.toContSeq.c1 (1 / 2) (F.δ / 4 / 2) := c1_eq hSL _ _
  have hTL : ((TT).L : ℝ) = (R₀.L : ℝ) := hSLr
  obtain ⟨hrow, hgood⟩ := hprop A hA
  have hM2 : 2 ≤ 𝒢.S.L ^ 𝒢.S.mM := le_trans (by norm_num) hsz.M6
  have hΛ : ∀ Y, IsCubeUnion 𝒢.S (gridSide 𝒢.S (𝒢.S.L ^ 𝒢.S.mM) n) Y → Y ∩ 𝒢.Λ = ∅ → ∀ μ z, levelPoint 𝒢.S n z ∈ Y →
      A μ z = 0 := fun Y hY hYΛ μ z hz => StepGeometry.IsField.eq_zero_off 𝒢 hA.1 hM2 hY hYΛ μ z hz
  have e := HI 𝒢.S hSh hj mw hmw' hC O.hD hsz 𝒢.step.sep 𝒢.wide hΩ2 hSL (fun q => qXT_zero_sub hFc q)
    (qXT_localDomains hG (F.cE_le.trans hF256) F.cE_le hF256 F.RX γ F.β) O.pf O.loc O.mono hθ hC₁₉ hc₁₂ ha₃ ha₅ hκ₁ rfl
    ha₄ hBH hγ0.le (hr ▸ hγ) hmn 𝒞.g 𝒞.g_pos 𝒢.D.U (bgV hG (TT) 𝒢.D.U) 𝒢.D.U O.bg O.σ hhS hmT
    (O.σ_ref.trans (by rw [O.bg.conf]; rfl)) hcO hbO O.σ_real hLog hrMG' O.σ_good hmd d hd hW hcritA hreal
    𝒢.Q hSN hϱ hMQ hPg hβbQ (𝒢.numbers.βd_eq ▸ hβd0) (hFβ.trans 𝒢.numbers.βd_eq.symm) 𝒢.OD
    (lt_min hα₀ ha) (lt_min hα₁ ha) (min_le_right _ _) (min_le_right _ _)
    (fun j => (𝒞.cutT hE₀ j).mono (min_le_left _ _) (min_le_left _ _)) 𝒞.cutβ O.cZ
    𝒢.near (hregα.mono (by
      rw [haV0Q]
      have h1 : (1 : ℝ) ≤ (R₀.L : ℝ) ^ 2 := one_le_pow₀ hL1.le
      have h2 := mul_le_mul_of_nonneg_right h1 hαb.le
      have h3 := mul_le_mul hB₃ h2 (by positivity) hB₃0.le
      linarith only [h3, hαV, haV0'])) (𝒢.critical hM3 hsz.RM2) hargs hαb hC₁₇ hregα
    hAC.sm hAC.h16 hAC.h20 hAC.c hAC.Lc hAC.Bc hAC.adm hAC.aV1 hAC.α O.cc O.gg (fun m k _ => O.cube m k) hη0
    (fun x hx hxη => by rw [hTL]; exact Hη x hx (hxη.trans_le hη1)) hεT
    (by
      rw [hMe]
      have h1 : Cg * (εT + C₁₇ * (R₀.L : ℝ) ^ mM * αb) = ρg * (Cg / ρg * εT + Cg / ρg * (C₁₇ * (R₀.L : ℝ) ^ mM * αb)) := by
        field_simp
      rw [h1]
      refine mul_lt_mul_of_pos_left (lt_of_lt_of_le ?_ hm') hρg
      linarith only [w3, p4, hmm])
    (by
      rw [hMe]
      refine le_trans ?_ hmm1
      linarith only [w2, p3, hmm])
    (by
      have h0 : (0 : ℝ) < (𝒢.S.L : ℝ) ^ 𝒢.OD.Nt := pow_pos (by exact_mod_cast 𝒢.S.Lpos) _
      have h := mul_le_mul_of_nonneg_left (𝒢.Nt_least.1 : ((𝒢.S.L : ℝ) ^ 𝒢.OD.Nt)⁻¹ ≤ mm) h0.le
      rw [mul_inv_cancel₀ h0.ne'] at h
      exact h.trans (mul_le_mul_of_nonneg_left hm' h0.le))
    (by
      have h1 := mul_le_mul_of_nonneg_left hm' hc₁₅.le
      linarith only [w1, h1])
    A hA.2 (by rw [hr]; exact hgA.trans_le (hεf.trans (min_le_right _ _))) (r3 Set.univ)
    (by
      rw [hc1T, ← hKr]
      exact (mul_le_mul_of_nonneg_left (r3 Set.univ).le hKr0).trans hη3)
    hrow (fun i hi => hgood i hi) Un
    ⟨u1, u2.imp fun _ h => ⟨h.1, h.2.2⟩, hUr, (retained_support_critical_iff (oldSeq 𝒢.S n) hG 𝒢.W (supportCollar_oldSeq hcol) hsz.RM2 Un).2 u4⟩ 𝒢.Λ
    hΛ
  refine Eq.trans (congrArg (fluctRemainder hG 𝒢.S n md hmd O.σ 𝒢.D.U d 𝒞.g A + ·) ?_) e
  refine (finsum_mem_eq_finite_toFinset_sum _ (oldTerms_finite (S := 𝒢.S) (Nat.le_of_lt hj) 𝒢.OD)).trans ?_
  refine Finset.sum_congr rfl fun τ hτ => ?_
  have hτ' : τ.Mem 𝒢.OD := (Set.Finite.mem_toFinset _).1 hτ
  exact (congrArg₂ (· - ·) (𝒞.value_cut hE₀ hτ' Un) (𝒞.value_cut hE₀ hτ' 𝒢.D.U)).symm

end RetainedUnit
end CoreLean

end
