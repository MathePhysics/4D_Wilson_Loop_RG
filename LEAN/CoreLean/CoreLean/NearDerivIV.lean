module

public import CoreLean.NearDerivVI

@[expose] public section

/-! # `prop:near-derivatives`(ii), (iv), (v): the bounds of the term

Proof of `prop:near-derivatives`(ii), (iv), (v); see `NearDerivII` for the setting. (ii) and (v): `near_comp_bounds`
gives, for every function `F` of the `𝔤^c`-valued forms which is holomorphic and bounded by `S` where
`‖·‖_X ⩽ c₁₅min{α₀, α₁}`, the bounds of `F ∘ 𝓗_𝔤`; the depth `½Ma_n` of `X` in `Z` is its only hypothesis on the set, so
that it serves the sets `X'` of (v). (iv): "the hypothesis gives `C_𝓗r_oe^{−¼δ₂Ma_n/a_j} ⩽ C_𝓗r_oe^{−½δ₆M} ⩽ ⅛c₁₅m`
[…] `‖𝓗(B'')‖_X < ½α₂ + 2C_𝓗r_oe^{−¼δ₂Ma_n/a_j} ⩽ ¾α₂`", from `eq:near-field-two-radii` (`zoneHK_two_radii`) with
`d = ½Ma_n`, `Ma_n/a_j ⩾ M`, and `C₂₀ ⩾ 2C_Hr_H/c' = 8C_Hr_o/c'` (the core's `C₂₀ ⩾ 8C_𝓗r_o/c₁₅`); at the points of the
smaller set the derivative bound of (ii) applies (`hderiv`). `near_derivatives_ii` is the case of the term at the pair
of `W^Z_j(B'')` (`field_term_facts`, `nearTerm_eq`).
* `near_comp_bounds`, `near_derivatives_ii`. -/

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Classical in
/-- **The bounds of `F ∘ 𝓗_𝔤`** for a function `F` of the `𝔤^c`-valued forms which is holomorphic and bounded by `S` where
`‖·‖_X ⩽ c₁₅min{α₀, α₁}` (`prop:near-derivatives`(ii) and (v); see the module documentation). -/
theorem near_comp_bounds {hG : G.LieInput} (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good)
    {a₆ c₁₅ : ℝ} (ha₆ : 0 < a₆) (hc₁₅ : 0 < c₁₅) :
    ∃ c₂₀ C₂₀ : ℝ, 0 < c₂₀ ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z X : Set (Tor (ellT S.L S.mT))},
      (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) {α₀ α₁ Sb : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ F : (Fin 4 → Site (SequenceAverages.N0 S) → G.lieCSubmodule hG) → ℂ,
      (∀ A, xNorm hG X j Q.βd A ≤ c₁₅ * min α₀ α₁ → AnalyticAt ℂ F A ∧ ‖F A‖ ≤ Sb) →
      2 * c₂₀ * min α₀ α₁ < Q.P.C_d * cubeEps S Q ∧
      (∀ B, ‖B‖ < 2 * c₂₀ * min α₀ α₁ → xNorm hG X j Q.βd (zoneHK c B) ≤ c₁₅ * min α₀ α₁) ∧
      (∀ B, ‖B‖ < 2 * c₂₀ * min α₀ α₁ → AnalyticAt ℂ (F ∘ zoneHK c) B ∧ ‖F (zoneHK c B)‖ ≤ Sb) ∧
      (∀ m, 1 ≤ m → m ≤ 5 → ∀ B, ‖B‖ ≤ c₂₀ * min α₀ α₁ →
        ∀ (v : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) (i₀ : Fin m),
          ‖iteratedFDeriv ℂ m (F ∘ zoneHK c) B v‖ ≤ (C₂₀ / min α₀ α₁) ^ m * Sb *
            Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j (v i₀)) * ∏ i, ‖v i‖) ∧
      (C₂₀ * Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) ≤ min α₀ α₁ →
        (∀ B, ‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ <
            2 * c₂₀ * min α₀ α₁ → ‖B‖ < 2 * (Q.P.C_d * cubeEps S Q / 4) →
          AnalyticAt ℂ (F ∘ zoneHK c) B ∧ ‖F (zoneHK c B)‖ ≤ Sb) ∧
        ∀ m, 1 ≤ m → m ≤ 5 → ∀ B,
          ‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤
            c₂₀ * min α₀ α₁ → ‖B‖ ≤ Q.P.C_d * cubeEps S Q / 4 →
          ∀ (v : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) (i₀ : Fin m),
            ‖iteratedFDeriv ℂ m (F ∘ zoneHK c) B v‖ ≤ (C₂₀ / min α₀ α₁) ^ m * Sb *
              Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j (v i₀)) * ∏ i, ‖v i‖) := by
  classical
  obtain ⟨c', hc'd⟩ : ∃ x : ℝ, x = min c₁₅ (1 / a₆) := ⟨_, rfl⟩
  have hc' : 0 < c' := by rw [hc'd]; exact lt_min hc₁₅ (by positivity)
  have hc'15 : c' ≤ c₁₅ := by rw [hc'd]; exact min_le_left _ _
  have hc'a : c' * a₆ ≤ 1 := by
    rw [hc'd]
    calc min c₁₅ (1 / a₆) * a₆ ≤ 1 / a₆ * a₆ := mul_le_mul_of_nonneg_right (min_le_right _ _) ha₆.le
      _ = 1 := by field_simp
  set CH₀ := nearCH0 R₀.L P₀ with hCH₀d
  set rH₀ := nearRH0 R₀.L P₀ with hrH₀d
  have hrH₀ : 0 < rH₀ := by
    rw [hrH₀d]; unfold nearRH0
    have := P₀.one_le_C_d; have := P₀.C_d'_pos; have := P₀.aV1'_pos
    positivity
  obtain ⟨c₂₀, hc₂₀d⟩ : ∃ x : ℝ, x = min (c' / (4 * max 1 CH₀)) (rH₀ / (8 * a₆)) := ⟨_, rfl⟩
  have hc₂₀ : 0 < c₂₀ := by
    rw [hc₂₀d]
    exact lt_min (div_pos hc' (by positivity)) (div_pos hrH₀ (by positivity))
  have hc₂₀1 : c₂₀ ≤ c' / (4 * max 1 CH₀) := by rw [hc₂₀d]; exact min_le_left _ _
  have hc₂₀2 : c₂₀ ≤ rH₀ / (8 * a₆) := by rw [hc₂₀d]; exact min_le_right _ _
  have hC₂₀0 : 0 ≤ ∑ m ∈ Finset.range 6,
      (Fintype.card (OrderedFinpartition m) : ℝ) * compConst m CH₀ rH₀ / c' := by
    refine Finset.sum_nonneg fun m _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) ?_) hc'.le
    unfold compConst
    have : (0 : ℝ) ≤ max 1 CH₀ := le_trans zero_le_one (le_max_left _ _)
    positivity
  have hCH₀0 : 0 ≤ CH₀ := by
    rw [hCH₀d]; unfold nearCH0 nearC1
    have := P₀.B₆_nonneg; have := P₀.δ_pos
    exact mul_nonneg (le_max_of_le_left (by positivity)) (Real.exp_pos _).le
  have hn20 : 0 < nearC20 R₀.L P₀ c' := by unfold nearC20; linarith only [hC₂₀0]
  set C20 := nearC20 R₀.L P₀ c' + 2 * CH₀ * rH₀ / c' with hC20d
  have hC20a : nearC20 R₀.L P₀ c' ≤ C20 := by
    rw [hC20d]; have : 0 ≤ 2 * CH₀ * rH₀ / c' := by positivity
    linarith only [this]
  have hC20b : 2 * CH₀ * rH₀ / c' ≤ C20 := by rw [hC20d]; linarith only [hn20]
  have hC20 : 0 < C20 := lt_of_lt_of_le hn20 hC20a
  refine ⟨c₂₀, C20, hc₂₀, hC20, ?_⟩
  intro S Q hSL hSame hM hβd n j hnk hj1 hjn Z X hfar c α₀ α₁ Sb hα₀ hα₁ hα₀a hα₁a F hF₀
  have hj : j ≤ S.k := hjn.trans hnk
  have hSame' := hSame
  obtain ⟨-, -, -, -, -, -, eCd, eCd', -, eaV1', -, eB₆, eB₆', eδ, -, -⟩ := hSame'
  have hSLr : (S.L : ℝ) = (R₀.L : ℝ) := by rw [hSL]
  have hr : Q.P.C_d * cubeEps S Q = rH₀ := by
    rw [hrH₀d]; unfold nearRH0 cubeEps; rw [eCd, eaV1', eCd']
  have hCH : zoneCH S Q = CH₀ := by
    rw [hCH₀d]; unfold zoneCH zoneC1 nearCH0 nearC1; rw [eB₆, eB₆', eδ, hSLr]
  set mn := min α₀ α₁ with hmn
  have hmn0 : 0 < mn := lt_min hα₀ hα₁
  have hmna : mn ≤ a₆ := (min_le_left _ _).trans hα₀a
  set α₂ := c' * mn with hα₂d
  have hα₂ : 0 < α₂ := mul_pos hc' hmn0
  have hα₂1 : α₂ ≤ 1 := (mul_le_mul_of_nonneg_left hmna hc'.le).trans hc'a
  have hα₂15 : α₂ ≤ c₁₅ * mn := mul_le_mul_of_nonneg_right hc'15 hmn0.le
  have hF : ∀ A, xNorm hG X j Q.βd A < α₂ → AnalyticAt ℂ F A ∧ ‖F A‖ ≤ Sb := fun A hA =>
    hF₀ A (hA.le.trans hα₂15)
  -- the radii
  have hCH0 : 0 ≤ CH₀ := hCH ▸ zoneCH_nonneg S Q
  have hmax1 : 0 < max 1 CH₀ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hc₂₀mn : 0 ≤ c₂₀ * mn := mul_nonneg hc₂₀.le hmn0.le
  have hrad : 2 * c₂₀ * mn ≤ rH₀ / 4 := by
    have h1 : c₂₀ * mn ≤ rH₀ / (8 * a₆) * a₆ :=
      mul_le_mul hc₂₀2 hmna hmn0.le (div_nonneg hrH₀.le (by positivity))
    have h2 : rH₀ / (8 * a₆) * a₆ = rH₀ / 8 := by field_simp
    linarith only [h1, h2]
  have hsmallCH : ∀ t : ℝ, 0 ≤ t → t ≤ 2 * c₂₀ * mn → CH₀ * t ≤ α₂ / 2 := fun t ht0 ht => by
    have h2 : CH₀ * t ≤ max 1 CH₀ * (2 * c₂₀ * mn) := mul_le_mul (le_max_right _ _) ht ht0 hmax1.le
    have h3 : max 1 CH₀ * (2 * c₂₀ * mn) ≤ max 1 CH₀ * (2 * (c' / (4 * max 1 CH₀)) * mn) := by
      gcongr
    have h4 : max 1 CH₀ * (2 * (c' / (4 * max 1 CH₀)) * mn) = α₂ / 2 := by
      rw [hα₂d]; field_simp; ring
    linarith only [h2, h3, h4]
  have hHsmall : ∀ B, ‖B‖ ≤ 2 * c₂₀ * mn → xNorm hG X j Q.βd (zoneHK c B) ≤ α₂ / 2 := fun B hB => by
    have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := by rw [hr]; linarith only [hB, hrad, hrH₀]
    have h1 := zoneHK_xNorm_le R₀ P₀ hP₀ Q hSL hSame hM hβd hnk hj1 hjn hfar c hBr
    rw [hCH] at h1
    linarith only [h1, hsmallCH _ (norm_nonneg _) hB]
  have hderiv : ∀ m, 1 ≤ m → m ≤ 5 → ∀ B, ‖B‖ ≤ Q.P.C_d * cubeEps S Q / 4 →
      xNorm hG X j Q.βd (zoneHK c B) ≤ α₂ / 2 →
      ∀ (v : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) (i₀ : Fin m),
        ‖iteratedFDeriv ℂ m (F ∘ zoneHK c) B v‖ ≤ (C20 / mn) ^ m * Sb *
          Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j (v i₀)) * ∏ i, ‖v i‖ := by
    intro m hm1 hm5 B hB4 hHB v i₀
    have hSb0 : 0 ≤ Sb := (norm_nonneg _).trans (hF _ (by linarith only [hHB, hα₂])).2
    have hcomp := comp_iter_bound (zoneHK c) F
      (fun k => (xNormL S X j Q.βd k).comp (liftFormL hG)) (xNorm_isSupOf hG X j Q.βd)
      (fun A => xNormF_nonneg S X j Q.βd _) (rH := Q.P.C_d * cubeEps S Q) (CH := zoneCH S Q)
      (by rw [hr]; exact hrH₀) (zoneCH_nonneg S Q) hα₂ hα₂1
      (fun u => Real.exp (-(Q.P.δ / 2) * supportDist (zoneT S Q Z j hj) X j u)) (fun u => (Real.exp_pos _).le)
      (fun u => Real.exp_le_one_iff.2 (by
        have := supportDist_nonneg (zoneT S Q Z j hj) X j u
        have := Q.P.δ_pos
        nlinarith))
      (fun B' hB' => zoneHK_analyticAt c hB')
      (fun B' hB' u => zoneHK_deriv_bound R₀ P₀ hP₀ Q hSL hSame hM hβd hnk hj1 hjn hfar c hB' u)
      hF m B hB4 hHB v i₀
    rw [hCH, hr, eδ] at hcomp
    refine hcomp.trans ?_
    -- the constants
    set x := compConst m CH₀ rH₀ / c' with hx
    have hx0 : 0 ≤ x := by
      rw [hx]
      unfold compConst
      have : (0 : ℝ) ≤ max 1 CH₀ := hmax1.le
      positivity
    have hxa : compConst m CH₀ rH₀ / α₂ = x / mn := by rw [hx, hα₂d]; field_simp
    rw [hxa]
    have hcard : (Fintype.card (OrderedFinpartition m) : ℝ) ≤ (Fintype.card (OrderedFinpartition m) : ℝ) ^ m := by
      exact_mod_cast Nat.le_self_pow (by omega : m ≠ 0) _
    have hterm : (Fintype.card (OrderedFinpartition m) : ℝ) * x ≤ nearC20 R₀.L P₀ c' := by
      unfold nearC20
      have hmem : m ∈ Finset.range 6 := Finset.mem_range.2 (by omega)
      have := Finset.single_le_sum (f := fun m : ℕ =>
        (Fintype.card (OrderedFinpartition m) : ℝ) * compConst m CH₀ rH₀ / c')
        (fun i _ => div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by
          unfold compConst
          have : (0 : ℝ) ≤ max 1 CH₀ := hmax1.le
          positivity)) hc'.le) hmem
      rw [hx, ← mul_div_assoc]
      linarith only [this]
    have hpow : (Fintype.card (OrderedFinpartition m) : ℝ) * (x / mn) ^ m ≤ (C20 / mn) ^ m := by
      calc (Fintype.card (OrderedFinpartition m) : ℝ) * (x / mn) ^ m
          ≤ (Fintype.card (OrderedFinpartition m) : ℝ) ^ m * (x / mn) ^ m :=
            mul_le_mul_of_nonneg_right hcard (by positivity)
        _ = ((Fintype.card (OrderedFinpartition m) : ℝ) * x / mn) ^ m := by rw [← mul_pow, mul_div_assoc]
        _ ≤ (C20 / mn) ^ m :=
            pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right (hterm.trans hC20a) hmn0.le) m
    have hW : 0 ≤ Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j hj) X j (v i₀)) * ∏ i, ‖v i‖ :=
      mul_nonneg (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    calc (Fintype.card (OrderedFinpartition m) : ℝ) * (Sb * (x / mn) ^ m *
          Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j hj) X j (v i₀)) * ∏ i, ‖v i‖)
        = ((Fintype.card (OrderedFinpartition m) : ℝ) * (x / mn) ^ m) * Sb *
          (Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j hj) X j (v i₀)) * ∏ i, ‖v i‖) := by ring
      _ ≤ (C20 / mn) ^ m * Sb *
          (Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j hj) X j (v i₀)) * ∏ i, ‖v i‖) := by
        gcongr
      _ = _ := by ring
  -- the factor `e^{−¼δMa_n/a_j}` of the far data
  have hfarexp : ∀ x : ℝ, x ≤ Real.exp (-(Q.P.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j)) →
      x ≤ Real.exp (-(1 / 2) * (P₀.δ / 2) * (S.L : ℝ) ^ S.mM) := fun x hx => by
    refine hx.trans (Real.exp_le_exp.2 ?_)
    rw [eδ]
    have hδ := P₀.δ_pos
    have hsp := Lattices.sp_pos (k := S.k) S.Lpos j
    have hge : (S.L : ℝ) ^ S.mM ≤ gridSide S (S.L ^ S.mM) n / sp S.L S.k j := by
      rw [le_div_iff₀ hsp]
      unfold gridSide
      push_cast
      have : sp S.L S.k j ≤ sp S.L S.k n := by
        unfold sp
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by exact_mod_cast S.Lpos) hjn)
          (eta_pos S.Lpos).le
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have e : gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j = gridSide S (S.L ^ S.mM) n / sp S.L S.k j / 2 := by ring
    rw [e]
    nlinarith only [hge, hδ]
  have hCHr : CH₀ * rH₀ / C20 ≤ c' / 2 := by
    rw [div_le_iff₀ hC20]
    have := hC20b
    rw [div_le_iff₀ hc'] at this
    nlinarith only [this, hc', hC20]
  refine ⟨?_, fun B hB => ?_, fun B hB => ?_, fun m hm1 hm5 B hB v i₀ => ?_, fun hyp => ⟨fun B hBN hB => ?_,
    fun m hm1 hm5 B hBN hB v i₀ => ?_⟩⟩
  · rw [hr]; linarith only [hrad, hrH₀]
  · have := hHsmall B hB.le
    have h2 : α₂ / 2 ≤ c₁₅ * mn := by linarith only [hα₂15, hα₂]
    linarith only [this, h2]
  · have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := by rw [hr]; linarith only [hB, hrad, hrH₀]
    have hx := hHsmall B hB.le
    obtain ⟨hFa, hFb⟩ := hF _ (by linarith only [hx, hα₂])
    exact ⟨AnalyticAt.comp (g := F) (f := zoneHK c) hFa (zoneHK_analyticAt c hBr), hFb⟩
  · have hB2 : ‖B‖ ≤ 2 * c₂₀ * mn := by linarith only [hB, hc₂₀mn]
    exact hderiv m hm1 hm5 B (by rw [hr]; linarith only [hB2, hrad]) (hHsmall B hB2) v i₀
  · -- (iv): the two radii
    have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := by rw [hr] at hB ⊢; linarith only [hB, hrH₀]
    have h2r := zoneHK_two_radii R₀ P₀ hP₀ Q hSL hSame hM hβd hnk hj1 hjn hfar c hBr (gridSide S (S.L ^ S.mM) n / 2)
    rw [hCH] at h2r
    set ex := Real.exp (-(Q.P.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j)) with hex
    have hex0 : 0 ≤ ex := (Real.exp_pos _).le
    have hex1 : ex ≤ mn / C20 := by
      rw [le_div_iff₀ hC20, mul_comm]; exact (mul_le_mul_of_nonneg_left (hfarexp ex le_rfl) hC20.le).trans hyp
    have hN := hsmallCH _ (norm_nonneg _) hBN.le
    have hFar : CH₀ * (ex * ‖B‖) ≤ α₂ / 4 := by
      rw [hr] at hB
      have h1 : CH₀ * (ex * ‖B‖) ≤ CH₀ * (mn / C20 * (rH₀ / 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hex1 (by linarith only [hB]) (norm_nonneg _) (by positivity)) hCH₀0
      have h2 : CH₀ * (mn / C20 * (rH₀ / 2)) = CH₀ * rH₀ / C20 * mn / 2 := by ring
      have h3 : CH₀ * rH₀ / C20 * mn / 2 ≤ c' / 2 * mn / 2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCHr hmn0.le) (by norm_num)
      have h4 : c' / 2 * mn / 2 = α₂ / 4 := by rw [hα₂d]; ring
      linarith only [h1, h2, h3, h4]
    have hx : xNorm hG X j Q.βd (zoneHK c B) < α₂ := by
      have : CH₀ * (‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ +
          ex * ‖B‖) ≤ α₂ / 2 + α₂ / 4 := by rw [mul_add]; linarith only [hN, hFar]
      linarith only [h2r, this, hα₂]
    obtain ⟨hFa, hFb⟩ := hF _ hx
    exact ⟨AnalyticAt.comp (g := F) (f := zoneHK c) hFa (zoneHK_analyticAt c hBr), hFb⟩
  · have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := by rw [hr] at hB ⊢; linarith only [hB, hrH₀]
    have h2r := zoneHK_two_radii R₀ P₀ hP₀ Q hSL hSame hM hβd hnk hj1 hjn hfar c hBr (gridSide S (S.L ^ S.mM) n / 2)
    rw [hCH] at h2r
    set ex := Real.exp (-(Q.P.δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j)) with hex
    have hex0 : 0 ≤ ex := (Real.exp_pos _).le
    have hex1 : ex ≤ mn / C20 := by
      rw [le_div_iff₀ hC20, mul_comm]; exact (mul_le_mul_of_nonneg_left (hfarexp ex le_rfl) hC20.le).trans hyp
    have hN : CH₀ * ‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤
        α₂ / 4 := by
      have := hsmallCH (2 * ‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X
        (gridSide S (S.L ^ S.mM) n / 2)) B‖) (by positivity) (by linarith only [hBN])
      linarith only [this]
    have hFar : CH₀ * (ex * ‖B‖) ≤ α₂ / 8 := by
      have hB' := hB
      rw [hr] at hB'
      have h1 : CH₀ * (ex * ‖B‖) ≤ CH₀ * (mn / C20 * (rH₀ / 4)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hex1 hB' (norm_nonneg _) (by positivity)) hCH₀0
      have h2 : CH₀ * (mn / C20 * (rH₀ / 4)) = CH₀ * rH₀ / C20 * mn / 4 := by ring
      have h3 : CH₀ * rH₀ / C20 * mn / 4 ≤ c' / 2 * mn / 4 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCHr hmn0.le) (by norm_num)
      have h4 : c' / 2 * mn / 4 = α₂ / 8 := by rw [hα₂d]; ring
      linarith only [h1, h2, h3, h4]
    have hx : xNorm hG X j Q.βd (zoneHK c B) ≤ α₂ / 2 := by
      have : CH₀ * (‖restrictBonds (nearBonds (zoneT S Q Z j (hjn.trans hnk)) X (gridSide S (S.L ^ S.mM) n / 2)) B‖ +
          ex * ‖B‖) ≤ α₂ / 4 + α₂ / 8 := by rw [mul_add]; linarith only [hN, hFar]
      linarith only [h2r, this, hα₂]
    exact hderiv m hm1 hm5 B hB hx v i₀

open Classical in
/-- **`prop:near-derivatives`(ii)** (see the module documentation): `near_comp_bounds` for the function `F` of the field
(`field_term_facts`), with `𝐄̃_X = F ∘ 𝓗_𝔤` on the polydisc of the chart (`nearTerm_eq`). -/
theorem near_derivatives_ii (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set Matˣ)) (R₀ : SeqDom) (P₀ : DerivedConstants hG R₀.L) (hP₀ : P₀.Good) :
    ∃ a₆ c₂₀ C₂₀ : ℝ, 0 < a₆ ∧ 0 < c₂₀ ∧ 0 < C₂₀ ∧
    ∀ (S : SeqDom) (Q : PairSetting hG S), S.L = R₀.L → Q.P.SameNumbers P₀ → Q.P.ϱ ≤ Q.layer.ϱb →
      2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM → Q.βd ≤ Q.P.βb →
    ∀ {n j : ℕ} (hnk : n ≤ S.k) (_ : 1 ≤ j) (hjn : j ≤ n) {Z X : Set (Tor (ellT S.L S.mT))},
      IsLocDomain S j X → (∀ z ∈ X, ∀ w ∉ Z, gridSide S (S.L ^ S.mM) n / 2 ≤ dist z w) →
    ∀ (c : ZoneChart S Q Z j (hjn.trans hnk)) {α₀ α₁ E₀ κ : ℝ}, 0 < α₀ → 0 < α₁ → α₀ ≤ a₆ → α₁ ≤ a₆ →
    ∀ (T : RegularTerms (S := S) Q j α₀ α₁ E₀ κ), ∀ z ∈ S.TL j ∩ X,
      2 * c₂₀ * min α₀ α₁ < Q.P.C_d * cubeEps S Q ∧
      (∀ B, ‖B‖ < 2 * c₂₀ * min α₀ α₁ → AnalyticAt ℂ (nearTerm c T.E X z) B ∧
        ‖nearTerm c T.E X z B‖ ≤ E₀ * Real.exp (-κ * linearSize S j X)) ∧
      ∀ m, 1 ≤ m → m ≤ 5 → ∀ B, ‖B‖ ≤ c₂₀ * min α₀ α₁ →
        ∀ (v : Fin m → LBond (zoneT S Q Z j (hjn.trans hnk)) → G.lieCSubmodule hG) (i₀ : Fin m),
          ‖iteratedFDeriv ℂ m (nearTerm c T.E X z) B v‖ ≤ (C₂₀ / min α₀ α₁) ^ m *
            (E₀ * Real.exp (-κ * linearSize S j X)) *
            Real.exp (-(P₀.δ / 2) * supportDist (zoneT S Q Z j (hjn.trans hnk)) X j (v i₀)) * ∏ i, ‖v i‖ := by
  classical
  obtain ⟨a₆, c₁₅, ha₆, hc₁₅, hFT⟩ := field_term_facts G hG hGc hconn R₀ P₀ hP₀
  obtain ⟨c₂₀, C₂₀, hc₂₀, hC₂₀, hCB⟩ := near_comp_bounds R₀ P₀ hP₀ ha₆ hc₁₅
  refine ⟨a₆, c₂₀, C₂₀, ha₆, hc₂₀, hC₂₀, ?_⟩
  intro S Q hSL hSame hϱ hM hβd n j hnk hj1 hjn Z X hXl hfar c α₀ α₁ E₀ κ hα₀ hα₁ hα₀a hα₁a T z hz
  have hj : j ≤ S.k := hjn.trans hnk
  -- the function of the field
  have hF : ∀ A, xNorm hG X j Q.βd A ≤ c₁₅ * min α₀ α₁ →
      AnalyticAt ℂ (fieldTerm hG T.E X z) A ∧ ‖fieldTerm hG T.E X z A‖ ≤ E₀ * Real.exp (-κ * linearSize S j X) :=
    fun A hA => by
      obtain ⟨-, h2, h3, -⟩ := hFT S Q hSL hSame hϱ hM hj hα₀.le hα₁.le hα₀a hα₁a T X hXl z hz A
        (fieldBounds_of_xNormF S hA)
      exact ⟨h2, h3⟩
  obtain ⟨hrad, -, hAn, hD, -⟩ := hCB S Q hSL hSame hM hβd hnk hj1 hjn hfar c hα₀ hα₁ hα₀a hα₁a _ hF
  have hev : ∀ B, ‖B‖ < Q.P.C_d * cubeEps S Q →
      nearTerm c T.E X z =ᶠ[𝓝 B] fieldTerm hG T.E X z ∘ zoneHK c := fun B hBr => by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hBr)] with B' hB'
    exact nearTerm_eq c T.E X z (mem_ball_zero_iff.1 hB')
  have hmn : 0 ≤ min α₀ α₁ := le_min hα₀.le hα₁.le
  refine ⟨hrad, fun B hB => ?_, fun m hm1 hm5 B hB v i₀ => ?_⟩
  · have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := hB.trans hrad
    obtain ⟨h1, h2⟩ := hAn B hB
    exact ⟨h1.congr (hev B hBr).symm, by rw [nearTerm_eq c T.E X z hBr]; exact h2⟩
  · have hB2 : ‖B‖ < 2 * c₂₀ * min α₀ α₁ := by
      have : 0 < c₂₀ * min α₀ α₁ := mul_pos hc₂₀ (lt_min hα₀ hα₁)
      linarith only [hB, this]
    have hBr : ‖B‖ < Q.P.C_d * cubeEps S Q := hB2.trans hrad
    rw [((hev B hBr).iteratedFDeriv ℂ m).eq_of_nhds]
    exact hD m hm1 hm5 B hB v i₀

end RetainedSmallField
end CoreLean

end
