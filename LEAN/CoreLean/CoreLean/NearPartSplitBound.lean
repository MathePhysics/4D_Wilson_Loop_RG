module

public import CoreLean.NearPartGeom
public import CoreLean.NearPartSplit

@[expose] public section

/-! # `lem:near-part-space`: the two far terms of the split

BALABAN_CORE.tex (`959793639893`), proof of `lem:near-part-space`, "The split": "In the last two terms the directions
`δB_o` and `B_o` are supported at the distance at least `R − 1` from the set of each term, so that each term
contributes at most `Φ⁰_X(K₀ + K₀²)e^{−δ₆(R−1)}Cα'₂`."

`near_split`: for the terms `𝔚_i` of `Φ_□` with the conclusions of `prop:near-derivatives`(iv) (the last clause of
`near_function_hyp`, with `K = C₂₀/m`, `r = c₂₀m`, `ρ = C_dε/4`), a function `b_Q` with `‖b_Q‖ ⩽ r` and directions
`b_o`, `d_o` which vanish at the bonds of `Q`, with `‖b_Q + sb_o‖ ⩽ ρ` on the segment `s ∈ [0, 1]`: `Φ_□` is
holomorphic at `b_Q + b_o`, and
`‖DΦ_□(b_Q + b_o)[d_Q + d_o] − DΦ_□(b_Q)[d_Q]‖ ⩽ (Σ_iΦ⁰_i)(K‖d_o‖ + K²‖b_o‖‖d_Q‖)e^{−δ₆(R−4)}`.
The bonds near the set of a term are bonds of `Q` (`nearBonds_Q`), where `b_o` vanishes, so the restriction of
`b_Q + sb_o` to them is that of `b_Q`; and the decay factor of `b_o` and `d_o` is `supportDist_far`. The distance
`R − 4` in the place of the core's `R − 1` comes from the action sets, which reach `3a_j` beyond `□^{∼2}`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet RetainedNear

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {S : SeqDom} {hG : G.LieInput}

/-- **The two far terms of the split** (see the module documentation). -/
theorem near_split (Q : PairSetting hG S) {n : ℕ} (hnk : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hjn : j ≤ n) (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) (hℓ : 32 * (ngR S n j * sp S.L S.k j) ≤ ellT S.L S.mT)
    (Wf : NFIdx S (hjn.trans hnk) n k → (LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → gc hG) → ℂ)
    (Φx : NFIdx S (hjn.trans hnk) n k → ℝ) {c₂₀ mm C₂₀ ρ δ₆ : ℝ} (hr : 0 < c₂₀ * mm) (hρ : 0 < ρ)
    (hK : 0 ≤ C₂₀ / mm) (hδ₆ : 0 ≤ δ₆) (hΦ : ∀ i, 0 ≤ Φx i)
    (H4 : ∀ i, (∀ B, ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i)
          (gridSide S (S.L ^ S.mM) n / 2)) B‖ < 2 * c₂₀ * mm → ‖B‖ < 2 * ρ →
        AnalyticAt ℂ (Wf i) B ∧ ‖Wf i B‖ ≤ Φx i) ∧
      ∀ m, 1 ≤ m → m ≤ 5 → ∀ B,
        ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i)
          (gridSide S (S.L ^ S.mM) n / 2)) B‖ ≤ c₂₀ * mm → ‖B‖ ≤ ρ →
        ∀ (v : Fin m → LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → gc hG) (i₀ : Fin m),
          ‖iteratedFDeriv ℂ m (Wf i) B v‖ ≤ (C₂₀ / mm) ^ m * Φx i *
            Real.exp (-δ₆ * supportDist (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i) j (v i₀)) *
            ∏ l, ‖v l‖)
    (bQ bo dQ dO : LBond (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) → gc hG)
    (hbo : ∀ b, bo (nBond Q hnk k hjn hM b) = 0) (hdO : ∀ b, dO (nBond Q hnk k hjn hM b) = 0)
    (hbQ : ‖bQ‖ ≤ c₂₀ * mm) (hseg : ∀ s ∈ segment ℝ (0 : ℂ) 1, ‖bQ + s • bo‖ ≤ ρ) :
    AnalyticAt ℂ (Wsum Wf) (bQ + bo) ∧
      ‖fderiv ℂ (Wsum Wf) (bQ + bo) (dQ + dO) - fderiv ℂ (Wsum Wf) bQ dQ‖ ≤
        (∑ i, Φx i) * (C₂₀ / mm * ‖dO‖ + (C₂₀ / mm) ^ 2 * (‖bo‖ * ‖dQ‖)) * Real.exp (-δ₆ * (ngR S n j - 4)) := by
  -- the restriction of `b_Q + sb_o` to the bonds near the set of a term is that of `b_Q`
  have hres : ∀ i (s : ℂ), ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j (hjn.trans hnk)) (nfXt S i)
      (gridSide S (S.L ^ S.mM) n / 2)) (bQ + s • bo)‖ ≤ c₂₀ * mm := fun i s => by
    refine (pi_norm_le_iff_of_nonneg hr.le).2 fun c => ?_
    unfold restrictBonds
    split_ifs with hc
    · obtain ⟨b, rfl⟩ := nearBonds_Q Q hnk k hjn hM hℓ i c hc
      simp only [Pi.add_apply, Pi.smul_apply, hbo b, smul_zero, add_zero]
      exact (norm_le_pi_norm bQ _).trans hbQ
    · rw [norm_zero]; exact hr.le
  have h1seg : (1 : ℂ) ∈ segment ℝ (0 : ℂ) 1 := right_mem_segment ℝ 0 1
  -- holomorphy on the segment
  have han : ∀ i, ∀ s ∈ segment ℝ (0 : ℂ) 1, AnalyticAt ℂ (Wf i) (bQ + s • bo) := fun i s hs =>
    ((H4 i).1 _ ((hres i s).trans_lt (by linarith)) ((hseg s hs).trans_lt (by linarith))).1
  have hb1 : bQ + bo = bQ + (1 : ℂ) • bo := by rw [one_smul]
  have han1 : ∀ i, AnalyticAt ℂ (Wf i) (bQ + bo) := fun i => by rw [hb1]; exact han i 1 h1seg
  have h0seg : (0 : ℂ) ∈ segment ℝ (0 : ℂ) 1 := left_mem_segment ℝ 0 1
  have han0 : ∀ i, AnalyticAt ℂ (Wf i) bQ := fun i => by
    have := han i 0 h0seg; rwa [zero_smul, add_zero] at this
  have hWsum : Wsum Wf = ∑ i, Wf i := by funext B; simp [Wsum]
  refine ⟨by rw [hWsum]; exact Finset.analyticAt_sum _ fun i _ => han1 i, ?_⟩
  -- the bound of each term
  have hterm : ∀ i, ‖fderiv ℂ (Wf i) (bQ + bo) (dQ + dO) - fderiv ℂ (Wf i) bQ dQ‖ ≤
      Φx i * (C₂₀ / mm * ‖dO‖ + (C₂₀ / mm) ^ 2 * (‖bo‖ * ‖dQ‖)) * Real.exp (-δ₆ * (ngR S n j - 4)) := fun i => by
    have hb1' : ‖bQ + bo‖ ≤ ρ := by rw [hb1]; exact hseg 1 h1seg
    -- the first derivative in the direction `d_o`
    have hA1 : ‖fderiv ℂ (Wf i) (bQ + bo) dO‖ ≤ Φx i * (C₂₀ / mm * ‖dO‖) * Real.exp (-δ₆ * (ngR S n j - 4)) := by
      have h := (H4 i).2 1 le_rfl (by norm_num) (bQ + bo) (by rw [hb1]; exact hres i 1) hb1' ![dO] 0
      rw [iteratedFDeriv_one_apply] at h
      simp only [Matrix.cons_val_zero, pow_one, Finset.univ_unique, Fin.default_eq_zero,
        Finset.prod_singleton] at h
      have hf := supportDist_far Q hnk k hjn hM hℓ i dO hdO hδ₆
      calc ‖fderiv ℂ (Wf i) (bQ + bo) dO‖
          ≤ C₂₀ / mm * Φx i * (Real.exp (-δ₆ * supportDist (zoneT S Q (cube0 S n k) j (hjn.trans hnk))
              (nfXt S i) j dO) * ‖dO‖) := h.trans (le_of_eq (by ring))
        _ ≤ C₂₀ / mm * Φx i * (Real.exp (-δ₆ * (ngR S n j - 4)) * ‖dO‖) :=
            mul_le_mul_of_nonneg_left hf (mul_nonneg hK (hΦ i))
        _ = Φx i * (C₂₀ / mm * ‖dO‖) * Real.exp (-δ₆ * (ngR S n j - 4)) := by ring
    -- the second derivative in the directions `b_o`, `d_Q` on the segment
    have hA2 : ∀ s ∈ segment ℝ (0 : ℂ) 1, ‖iteratedFDeriv ℂ 2 (Wf i) (bQ + s • bo) ![bo, dQ]‖ ≤
        Φx i * ((C₂₀ / mm) ^ 2 * (‖bo‖ * ‖dQ‖)) * Real.exp (-δ₆ * (ngR S n j - 4)) := fun s hs => by
      have h := (H4 i).2 2 (by norm_num) (by norm_num) (bQ + s • bo) (hres i s) (hseg s hs) ![bo, dQ] 0
      simp only [Matrix.cons_val_zero, Fin.prod_univ_two, Matrix.cons_val_one] at h
      have hf := supportDist_far Q hnk k hjn hM hℓ i bo hbo hδ₆
      calc ‖iteratedFDeriv ℂ 2 (Wf i) (bQ + s • bo) ![bo, dQ]‖
          ≤ (C₂₀ / mm) ^ 2 * Φx i * (Real.exp (-δ₆ * supportDist (zoneT S Q (cube0 S n k) j (hjn.trans hnk))
              (nfXt S i) j bo) * ‖bo‖) * ‖dQ‖ := h.trans (le_of_eq (by ring))
        _ ≤ (C₂₀ / mm) ^ 2 * Φx i * (Real.exp (-δ₆ * (ngR S n j - 4)) * ‖bo‖) * ‖dQ‖ := by
            gcongr
            exact mul_nonneg (pow_nonneg hK 2) (hΦ i)
        _ = Φx i * ((C₂₀ / mm) ^ 2 * (‖bo‖ * ‖dQ‖)) * Real.exp (-δ₆ * (ngR S n j - 4)) := by ring
    have hc : ∀ s ∈ segment ℝ (0 : ℂ) 1, ContDiffAt ℂ 2 (Wf i) (bQ + s • bo) := fun s hs =>
      (han i s hs).contDiffAt
    refine (NearPartSplit.split_bound (Wf i) bQ bo dQ dO hc hA1 hA2).trans (le_of_eq ?_)
    ring
  -- the sum over the terms
  have hd1 : ∀ i ∈ Finset.univ, DifferentiableAt ℂ (Wf i) (bQ + bo) := fun i _ => (han1 i).differentiableAt
  have hd0 : ∀ i ∈ Finset.univ, DifferentiableAt ℂ (Wf i) bQ := fun i _ => (han0 i).differentiableAt
  rw [hWsum, fderiv_sum hd1, fderiv_sum hd0, sum_apply, sum_apply,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hterm i).trans (le_of_eq ?_)
  rw [Finset.sum_mul, Finset.sum_mul]

end RetainedSmallField
end CoreLean

end
