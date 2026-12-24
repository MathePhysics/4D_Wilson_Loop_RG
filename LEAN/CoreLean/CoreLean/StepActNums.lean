module

public import CoreLean.LABlockSize
public import CoreLean.StepActH

@[expose] public section

/-! # The numbers of `thm:fluctuation-integral`

BALABAN_CORE.tex, proof of `thm:fluctuation-integral`, *The numbers* and *The conditions on the threshold*, with
`ε_V = C₁₀ε^fM^q` and the threshold `𝗍 = ε^f/g` of the data.
* `cHn`, `c11n`, `gamF`: the numbers `C_H`, `C₁₁`, `γ^f`.
* `exists_blockThr`: the block size `M'(κ)`.
* `kappa_le`: `κ ≥ κ_l` gives the lower bounds of `κ` of the activities.
* `step_threshold`: `ActCond` and `eq:step-activity-constant`. -/

open Filter Topology

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices RetainedUnit RetainedSmallField

/-- `C_H = 4L⁴D₇(1 + 2¹²M⁴)e^{19κ + 2⁹ + α₄}C₁₀M^{q + 8}/c_A + 1`. -/
def cHn (cA E₀ κ L M C₁₀ : ℝ) (q : ℕ) : ℝ :=
  4 * L ^ (4 : ℕ) * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ (4 : ℕ)) * Real.exp (19 * κ + 2 ^ 9 + alp4 cA E₀ M) *
    (C₁₀ * M ^ (q + 8) / cA) + 1

/-- `C₁₁ = max{2¹¹C_H, 16M⁴/c_A, 8(LM)⁴e^{377κ + 32}}`. -/
def c11n (cA E₀ κ L M C₁₀ : ℝ) (q : ℕ) : ℝ :=
  max (2 ^ 11 * cHn cA E₀ κ L M C₁₀ q) (max (16 * M ^ (4 : ℕ) / cA) (8 * (L * M) ^ (4 : ℕ) * Real.exp (377 * κ + 32)))

/-- `γ^f = min{min{Lc'_Γ, γ}/(8M(1 + C_AM⁴)), ½c_sp}` (`eq:fluctuation-radius`). -/
def gamF (CA L M cΓ γ csp : ℝ) : ℝ := min (min (L * cΓ) γ / (8 * M * (1 + CA * M ^ (4 : ℕ)))) (csp / 2)

theorem kappa_le {κ : ℝ} (hκ : kappaL ≤ κ) : 10 * (2 ^ 9 * (6 * Real.log 2 + 2)) ≤ κ ∧ 10 * PolymerGrid.kappa2 ≤ κ := by
  have h := Real.log_two_lt_d9
  unfold kappaL at hκ
  unfold PolymerGrid.kappa2
  norm_num at hκ h ⊢
  constructor <;> linarith only [hκ, h]

/-- **The block size `M'(κ)`.** -/
theorem exists_blockThr {cA δ : ℝ} (hcA : 0 < cA) (hδ : 0 < δ) (CA κ : ℝ) : ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M →
    2 ^ 17 * (4 * κ + 1) ≤ δ * M ∧
      CA * Real.exp (32 * (4 * κ + 1)) * Real.exp (-cA * M) ≤ cA * (M ^ (4 : ℕ))⁻¹ := by
  have h1 : Tendsto (fun M : ℝ => CA * Real.exp (32 * (4 * κ + 1)) * (M ^ (4 : ℕ) * Real.exp (-cA * M))) atTop (𝓝 0) := by
    have h := (((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 4).comp (tendsto_id.const_mul_atTop hcA)).const_mul
      ((cA ^ (4 : ℕ))⁻¹)).const_mul (CA * Real.exp (32 * (4 * κ + 1)))
    rw [mul_zero, mul_zero] at h
    refine h.congr fun M => ?_
    simp only [Function.comp, id]
    rw [mul_pow, neg_mul]
    field_simp
  have h2 : ∀ᶠ M : ℝ in atTop, 2 ^ 17 * (4 * κ + 1) ≤ δ * M := (tendsto_id.const_mul_atTop hδ).eventually_ge_atTop _
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.1 ((h1.eventually_le_const hcA).and h2)
  refine ⟨max 1 M₀, le_max_left _ _, fun M hM => ?_⟩
  obtain ⟨h3, h4⟩ := hM₀ M ((le_max_right _ _).trans hM)
  have hM0 : 0 < M ^ (4 : ℕ) := pow_pos (zero_lt_one.trans_le ((le_max_left _ _).trans hM)) _
  refine ⟨h4, ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ hM0]
  linarith only [h3]

lemma cHn_ge {cA E₀ κ L M C₁₀ : ℝ} {q : ℕ} (hcA : 0 < cA) (hL : 1 ≤ L) (hM : 1 ≤ M) (hC : 0 ≤ C₁₀) (hκ : 0 ≤ κ) (hE : 0 ≤ E₀) :
    1 ≤ cHn cA E₀ κ L M C₁₀ q ∧ 4 * (C₁₀ * M ^ (q + 8) / cA) ≤ cHn cA E₀ κ L M C₁₀ q := by
  have hD : 1 ≤ PolymerGrid.D7 := by
    rw [PolymerGrid.D7]; exact le_add_of_nonneg_left (by positivity)
  have hx : 0 ≤ C₁₀ * M ^ (q + 8) / cA := by positivity
  have hα : 0 ≤ alp4 cA E₀ M := by unfold alp4; positivity
  have h1 : 1 ≤ L ^ (4 : ℕ) := one_le_pow₀ hL
  have h2 : 1 ≤ 1 + 2 ^ 12 * M ^ (4 : ℕ) := le_add_of_nonneg_right (by positivity)
  have h3 : 1 ≤ Real.exp (19 * κ + 2 ^ 9 + alp4 cA E₀ M) := Real.one_le_exp (by positivity)
  have h4 : 4 ≤ 4 * L ^ (4 : ℕ) * PolymerGrid.D7 * (1 + 2 ^ 12 * M ^ (4 : ℕ)) * Real.exp (19 * κ + 2 ^ 9 + alp4 cA E₀ M) := by
    have h5 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hD) h2) h3
    linarith only [h5]
  have h6 := mul_le_mul_of_nonneg_right h4 hx
  unfold cHn
  exact ⟨by linarith only [h6, hx], by linarith only [h6]⟩

/-- **The conditions on the threshold** (`eq:step-activity-constant`): `ActCond` holds with `ε_V = C₁₀ε^fM^q` and
`𝗍 = ε^f/g`, and `ε_H ≤ C_Hε^f`, `2¹¹ε_H ≤ C₁₁ε^f ≤ 1`. -/
theorem step_threshold {F : ActNums} {S : SeqDom} {cA CA κ E₀ C₁₀ εf g : ℝ} {q : ℕ} (hcA : 0 < cA) (hL : 49 ≤ S.L)
    (hκ : kappaL ≤ κ) (hE : 0 ≤ E₀) (hC : 0 < C₁₀) (hε : 0 < εf) (hg : 0 < g)
    (hM : 2 ^ 17 * (4 * κ + 1) ≤ F.δI * (S.L : ℝ) ^ S.mM ∧ CA * Real.exp (32 * (4 * κ + 1)) *
      Real.exp (-cA * (S.L : ℝ) ^ S.mM) ≤ cA * (((S.L : ℝ) ^ S.mM) ^ (4 : ℕ))⁻¹)
    (h1 : c11n cA E₀ κ S.L ((S.L : ℝ) ^ S.mM) C₁₀ q * εf ≤ PolymerGrid.c7 * Real.exp (-3 * (11 / 10 * κ)))
    (h2 : Real.exp (-(εf / g) ^ (2 : ℕ) / c11n cA E₀ κ S.L ((S.L : ℝ) ^ S.mM) C₁₀ q) ≤ εf) :
    ActCond F S cA CA κ (C₁₀ * εf * ((S.L : ℝ) ^ S.mM) ^ q) (εf / g) ∧
      0 ≤ epsH0 cA E₀ (C₁₀ * εf * ((S.L : ℝ) ^ S.mM) ^ q) κ S.L ((S.L : ℝ) ^ S.mM) (εf / g) ∧
      2 ^ 11 * epsH0 cA E₀ (C₁₀ * εf * ((S.L : ℝ) ^ S.mM) ^ q) κ S.L ((S.L : ℝ) ^ S.mM) (εf / g) ≤
        c11n cA E₀ κ S.L ((S.L : ℝ) ^ S.mM) C₁₀ q * εf ∧
      c11n cA E₀ κ S.L ((S.L : ℝ) ^ S.mM) C₁₀ q * εf ≤ 1 := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  obtain ⟨L, eL⟩ : ∃ L : ℝ, L = S.L := ⟨_, rfl⟩
  have hM1 : 1 ≤ (S.L : ℝ) ^ S.mM := one_le_pow₀ hL1
  obtain ⟨M, eM⟩ : ∃ M : ℝ, M = (S.L : ℝ) ^ S.mM := ⟨_, rfl⟩
  have hκ0 : 0 ≤ κ := le_trans (by unfold kappaL; positivity) hκ
  rw [← eM, ← eL] at h1 h2
  rw [← eM] at hM hM1
  rw [← eL] at hL1
  have hM0 : 0 < M := zero_lt_one.trans_le hM1
  obtain ⟨hH1, hH4⟩ := cHn_ge (q := q) hcA hL1 hM1 hC.le hκ0 hE
  obtain ⟨CH, eCH⟩ : ∃ C, C = cHn cA E₀ κ L M C₁₀ q := ⟨_, rfl⟩
  obtain ⟨C, eC⟩ : ∃ C, C = c11n cA E₀ κ L M C₁₀ q := ⟨_, rfl⟩
  rw [← eCH] at hH1 hH4
  have hC1 : 2 ^ 11 * CH ≤ C := by rw [eC, eCH]; exact le_max_left _ _
  have hC2 : 16 * M ^ (4 : ℕ) / cA ≤ C := by rw [eC]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hC3 : 8 * (L * M) ^ (4 : ℕ) * Real.exp (377 * κ + 32) ≤ C := by rw [eC]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hC0 : 0 < C := lt_of_lt_of_le (by linarith only [hH1]) hC1
  rw [← eC] at h1 h2
  have hc7 : PolymerGrid.c7 ≤ 1 := by
    have hD : 1 ≤ PolymerGrid.D7 := by rw [PolymerGrid.D7]; exact le_add_of_nonneg_left (by positivity)
    refine inv_le_one_of_one_le₀ (one_le_mul_of_one_le_of_one_le ?_ hD)
    have h := Real.one_le_exp (by positivity : (0 : ℝ) ≤ 2 ^ 9)
    linarith only [h]
  have hle1 : C * εf ≤ 1 := by
    refine h1.trans (mul_le_one₀ hc7 (Real.exp_pos _).le (Real.exp_le_one_iff.2 ?_))
    linarith only [hκ0]
  -- the weight of the threshold
  obtain ⟨t, et⟩ : ∃ t, t = εf / g := ⟨_, rfl⟩
  have ht : 0 < t := by rw [et]; positivity
  rw [← et] at h2
  have hw : Real.exp (-(1 / 2) * gam2 cA M * (1 / 2 * t) ^ (2 : ℕ)) ≤ εf ^ (2 : ℕ) := by
    have h3 : -(1 / 2) * gam2 cA M * (1 / 2 * t) ^ (2 : ℕ) ≤ (2 : ℕ) * (-t ^ (2 : ℕ) / C) := by
      have h4 : 2 / C ≤ cA / (8 * M ^ (4 : ℕ)) := by
        rw [div_le_iff₀ hcA] at hC2
        rw [div_le_div_iff₀ hC0 (by positivity)]
        linarith only [hC2]
      have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg t)
      have e1 : -(1 / 2) * gam2 cA M * (1 / 2 * t) ^ (2 : ℕ) = -(cA / (8 * M ^ (4 : ℕ)) * t ^ (2 : ℕ)) := by
        unfold gam2; field_simp; ring
      have e2 : ((2 : ℕ) : ℝ) * (-t ^ (2 : ℕ) / C) = -(2 / C * t ^ (2 : ℕ)) := by push_cast; ring
      rw [e1, e2]; linarith only [h5]
    refine (Real.exp_le_exp.2 h3).trans ?_
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h2 2
  have hsec : 8 * (L * M) ^ (4 : ℕ) * Real.exp (377 * κ + 32) * Real.exp (-(1 / 2) * gam2 cA M * (1 / 2 * t) ^ (2 : ℕ)) ≤ εf := by
    refine (mul_le_mul hC3 hw (Real.exp_pos _).le hC0.le).trans ?_
    have h6 := mul_le_mul_of_nonneg_right hle1 hε.le
    calc C * εf ^ (2 : ℕ) = C * εf * εf := by ring
      _ ≤ εf := by linarith only [h6]
  have hεH : epsH0 cA E₀ (C₁₀ * εf * M ^ q) κ L M t ≤ CH * εf := by
    have e3 : M ^ (8 : ℕ) * (C₁₀ * εf * M ^ q) / cA = C₁₀ * M ^ (q + 8) / cA * εf := by rw [pow_add]; ring
    unfold epsH0 epsH
    rw [e3, eCH]
    unfold cHn
    linarith only [hsec]
  have hpos : 0 ≤ epsH0 cA E₀ (C₁₀ * εf * M ^ q) κ L M t := by
    unfold epsH0 epsH
    have := PolymerGrid.D7_pos
    positivity
  have hεA : 2 * (C₁₀ * εf * M ^ q) * M ^ (8 : ℕ) ≤ cA := by
    have h7 : CH * εf ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hε.le) hle1
      linarith only [hC1, hH1]
    have h8 := (mul_le_mul_of_nonneg_right hH4 hε.le).trans h7
    have e4 : 4 * (C₁₀ * M ^ (q + 8) / cA) * εf = 4 * (C₁₀ * εf * M ^ q * M ^ (8 : ℕ)) / cA := by rw [pow_add]; ring
    rw [e4, div_le_one hcA] at h8
    have h9 : 0 ≤ C₁₀ * εf * M ^ q * M ^ (8 : ℕ) := by positivity
    linarith only [h8, h9]
  rw [← eM, ← eL, ← et, ← eC]
  refine ⟨⟨hL, (kappa_le hκ).1, by rw [← eM]; exact hM.1, by rw [← eM]; exact hM.2, by positivity, ht, by rw [← eM]; exact hεA⟩, hpos, ?_, hle1⟩
  have h10 := mul_le_mul_of_nonneg_right hC1 hε.le
  linarith only [hεH, h10]

/-- **The radii of the pairs** (`eq:fluctuation-space-radii`): the conditions of `lem:space-admissible` for `|t| ≤ C_AM⁴`. -/
theorem gamF_adm {CA L M cΓ γ csp Br α₀ α₁ : ℝ} (hL : 0 < L) (hM : 1 ≤ M) (hCA : 0 ≤ CA) (hcΓ : 0 < cΓ) (hγ : 0 < γ)
    (hBr : 1 ≤ Br) (hα₀ : 0 < α₀) (hα₁ : 0 < α₁) (hs : Br * α₀ + α₁ ≤ gamF CA L M cΓ γ csp) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ CA * M ^ (4 : ℕ)) :
    4 * M * Br * α₀ + 2 * (1 + t) * α₁ < L * cΓ ∧ 7 * (1 + t) * α₀ < γ := by
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  obtain ⟨K, eK⟩ : ∃ K, K = 1 + CA * M ^ (4 : ℕ) := ⟨_, rfl⟩
  have hK : 1 ≤ K := by rw [eK]; exact le_add_of_nonneg_right (by positivity)
  have hm : 0 < min (L * cΓ) γ := lt_min (by positivity) hγ
  have h1 : (Br * α₀ + α₁) * (8 * M * K) ≤ min (L * cΓ) γ := by
    have h := hs.trans (min_le_left _ _)
    rw [← eK] at h
    rwa [le_div_iff₀ (by positivity)] at h
  have htK : 1 + t ≤ K := by rw [eK]; linarith only [ht]
  have hMK : K ≤ M * K := le_mul_of_one_le_left (by linarith only [hK]) hM
  have hMK' : M ≤ M * K := le_mul_of_one_le_right hM0.le hK
  have hB0 : 0 < Br * α₀ := by positivity
  have hB1 : α₀ ≤ Br * α₀ := le_mul_of_one_le_left hα₀.le hBr
  have p1 := mul_le_mul_of_nonneg_right hMK' hB0.le
  have p2 := mul_le_mul_of_nonneg_right (htK.trans hMK) hα₁.le
  have p3 := mul_le_mul (htK.trans hMK) hB1 hα₀.le (by positivity)
  have p4 : 0 < M * K * (Br * α₀) := by positivity
  have p5 : 0 < M * K * α₁ := by positivity
  constructor
  · refine lt_of_lt_of_le ?_ (h1.trans (min_le_left _ _))
    linarith only [p1, p2, p4, p5]
  · refine lt_of_lt_of_le ?_ (h1.trans (min_le_right _ _))
    linarith only [p3, p4, p5]

end WalkFamilies
end CoreLean

end
