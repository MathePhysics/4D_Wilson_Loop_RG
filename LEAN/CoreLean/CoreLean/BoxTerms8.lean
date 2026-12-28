module

public import CoreLean.BoxTerms5
public import CoreLean.BoxTerms7

@[expose] public section

/-! # `lem:box-terms`(iii): the sizes of the data of `□₀` near a box

BALABAN_CORE.tex (`959793639893`), proof of `lem:box-terms`(iii), "the data of the larger box": "on `N_Z` the data `B`
and `δB` are those of Lemma `lem:box-data`(i) and (ii) for the set `□^{∼4}`, of norms of at most `b₁` and `2hα'₂/ρ_d`.
Since `¼δ₂M ⩾ 1` (Definition `def:block-size`), `e^{−¼δ₂Ma_n/a_j} ⩽ e^{−1/h} ⩽ h`. Hence
`σ(B) ⩽ b₁ + 4LC'₃C₁₇hα_*`, `σ(δB) ⩽ 4Lhα'₂/ρ_d`", and "`B(c) = B^Z(c)`, the two being given by the same formula".

* `exp_neg_le_ratio`: `e^{−(δ/2)·½Ma_n/a_j} ⩽ a_j/a_n` for `¼δM ⩾ 1` (`e^{−x} ⩽ 1/x`).
* `sigma_cube0_le`: for data `Y₀` of `□₀` which agree on `N_Z` with data `Y₄` of `□^{∼4}` (at the bonds retained by both,
  which are all the retained bonds of `N_Z`, `nz_cube4`), `σ(projL Y₀) ⩽ ‖P‖‖Y₄‖_∞ + (a_j/a_n)‖P‖‖Y₀‖_∞`.
* `boxB_agree`: at a bond retained by two boxes the data agree for every `𝐀` (`boxB_congr_support`: both are given by
  the same formula), and so do the derivatives where both data are differentiable (`fderiv_pi_apply`); this applies to a
  retained bond `c` of the top layer of `Z` and `c⁺` of `□₀`, and to the bonds of `N_Z` for `□₀` and `□^{∼4}`. -/

open Set Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational StepCubes WalkLocal PairConcrete
  SequenceOperators LatticePaths RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- **`e^{−(δ/2)·½Ma_n/a_j} ⩽ a_j/a_n`** for `¼δM ⩾ 1`. -/
lemma exp_neg_le_ratio (S : SeqDom) {δ : ℝ} (hδ : 1 ≤ δ / 4 * (S.L : ℝ) ^ S.mM) (j n : ℕ) :
    Real.exp (-(δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j)) ≤ sp S.L S.k j / sp S.L S.k n := by
  have hspj := Lattices.sp_pos (k := S.k) S.Lpos j
  have hspn := Lattices.sp_pos (k := S.k) S.Lpos n
  set x := sp S.L S.k n / sp S.L S.k j with hxdef
  have hx : 0 < x := div_pos hspn hspj
  have hg : gridSide S (S.L ^ S.mM) n = (S.L : ℝ) ^ S.mM * sp S.L S.k n := by
    unfold gridSide; push_cast; ring
  have hexp : x ≤ δ / 2 * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j) := by
    rw [hg, show δ / 2 * ((S.L : ℝ) ^ S.mM * sp S.L S.k n / 2 / sp S.L S.k j) =
      δ / 4 * (S.L : ℝ) ^ S.mM * x by rw [hxdef]; field_simp; ring]
    nlinarith only [hδ, hx]
  have h1 : Real.exp (-(δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j)) ≤ Real.exp (-x) :=
    Real.exp_le_exp.2 (by linarith only [hexp])
  have h2 : Real.exp (-x) ≤ 1 / x := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le hx (by have := Real.add_one_le_exp x; linarith only [this])
  have h3 : 1 / x = sp S.L S.k j / sp S.L S.k n := by rw [hxdef]; field_simp
  linarith only [h1, h2, h3]

/-- **`σ` of the data of `□₀` near a box** (see the module documentation). -/
theorem sigma_cube0_le {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S)
    (hM : 2 * (27 + S.L) * S.L ^ Q.mc ≤ S.L ^ S.mM) {n : ℕ} (hn : n + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S n)) {j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j ≤ n) {Z : Set (Tor (ellT S.L S.mT))} (hZ3 : Z ⊆ cube3 S n k) {δ : ℝ}
    (hδ : 1 ≤ δ / 4 * (S.L : ℝ) ^ S.mM)
    (Y₀ : LBond (zoneT S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))) → Mat)
    (Y₄ : LBond (zoneT S Q (cube4 S n k) j (hjn.trans (Nat.le_of_succ_le hn))) → Mat)
    (hY : ∀ cb (hq : IsLayerBond (zoneT S Q (cube4 S n k) j (hjn.trans (Nat.le_of_succ_le hn))) cb.val),
      cb ∈ retainedLayerBonds (zoneT S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
        ((zoneT S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))).ef ''
          ((zoneT S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))).ef ⁻¹' cube0 S n k)) →
      (⟨cb.val, hq⟩ : LBond (zoneT S Q (cube4 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))) ∈
        retainedLayerBonds (zoneT S Q (cube4 S n k) j (hjn.trans (Nat.le_of_succ_le hn)))
          ((zoneT S Q (cube4 S n k) j (hjn.trans (Nat.le_of_succ_le hn))).ef ''
            ((zoneT S Q (cube4 S n k) j (hjn.trans (Nat.le_of_succ_le hn))).ef ⁻¹' cube4 S n k)) →
      Y₀ cb = Y₄ ⟨cb.val, hq⟩) :
    nearSigma Q (cube0 S n k) (hjn.trans (Nat.le_of_succ_le hn)) Z n δ (projL hG Y₀) ≤
      ‖lieCProj hG‖ * ‖Y₄‖ + sp S.L S.k j / sp S.L S.k n * (‖lieCProj hG‖ * ‖Y₀‖) := by
  classical
  have hPn : 0 ≤ ‖lieCProj hG‖ := norm_nonneg _
  unfold nearSigma
  have h1 : ‖restrictBonds (nearBonds (zoneT S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))) (zPlus S Z j)
      (gridSide S (S.L ^ S.mM) n / 2)) (projL hG Y₀)‖ ≤ ‖lieCProj hG‖ * ‖Y₄‖ := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun cb => ?_
    unfold restrictBonds
    by_cases hcb : cb ∈ nearBonds (zoneT S Q (cube0 S n k) j (hjn.trans (Nat.le_of_succ_le hn))) (zPlus S Z j)
        (gridSide S (S.L ^ S.mM) n / 2)
    · simp only [hcb, ↓reduceIte]
      rw [projL_apply']
      obtain ⟨-, hr0, hq, hr4⟩ := nz_cube4 Q hM hn k hj1 hjn hZ3 cb hcb
      rw [hY cb hq hr0 hr4]
      exact ((lieCProj hG).le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm Y₄ _) hPn)
    · simp only [hcb, ↓reduceIte, norm_zero]; positivity
  have h2 := exp_neg_le_ratio S hδ j n
  have h3 : ‖projL hG Y₀‖ ≤ ‖lieCProj hG‖ * ‖Y₀‖ := norm_projL_le hG Y₀
  have h4 : Real.exp (-(δ / 2) * (gridSide S (S.L ^ S.mM) n / 2 / sp S.L S.k j)) * ‖projL hG Y₀‖ ≤
      sp S.L S.k j / sp S.L S.k n * (‖lieCProj hG‖ * ‖Y₀‖) :=
    mul_le_mul h2 h3 (norm_nonneg _) (div_nonneg (Lattices.sp_pos (k := S.k) S.Lpos j).le
      (Lattices.sp_pos (k := S.k) S.Lpos n).le)
  linarith only [h1, h4]

/-- **The data of two boxes agree, with their derivatives, at the bonds retained by both** (`boxB_congr_support`). -/
lemma boxB_agree {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z₁ Z₂ : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (h A δA : Form1 N (SequenceAverages.N0 S))
    (hcol₁ : SupportCollar (zoneT S Q Z₁ j hj) ((zoneT S Q Z₁ j hj).ef ⁻¹' Z₁))
    (hRM₁ : 2 * (zoneT S Q Z₁ j hj).L ≤ (zoneT S Q Z₁ j hj).R * (zoneT S Q Z₁ j hj).L ^ (zoneT S Q Z₁ j hj).mM)
    (hcol₂ : SupportCollar (zoneT S Q Z₂ j hj) ((zoneT S Q Z₂ j hj).ef ⁻¹' Z₂))
    (hRM₂ : 2 * (zoneT S Q Z₂ j hj).L ≤ (zoneT S Q Z₂ j hj).R * (zoneT S Q Z₂ j hj).L ^ (zoneT S Q Z₂ j hj).mM)
    (hd₁ : DifferentiableAt ℂ (boxB Q Z₁ j hj h) A) (hd₂ : DifferentiableAt ℂ (boxB Q Z₂ j hj h) A)
    (q : ℕ × Tor (ellT S.L S.mT) × Fin 4) (hq₁ : IsLayerBond (zoneT S Q Z₁ j hj) q)
    (hq₂ : IsLayerBond (zoneT S Q Z₂ j hj) q)
    (hr₁ : (⟨q, hq₁⟩ : LBond (zoneT S Q Z₁ j hj)) ∈
      retainedLayerBonds (zoneT S Q Z₁ j hj) ((zoneT S Q Z₁ j hj).ef '' ((zoneT S Q Z₁ j hj).ef ⁻¹' Z₁)))
    (hr₂ : (⟨q, hq₂⟩ : LBond (zoneT S Q Z₂ j hj)) ∈
      retainedLayerBonds (zoneT S Q Z₂ j hj) ((zoneT S Q Z₂ j hj).ef '' ((zoneT S Q Z₂ j hj).ef ⁻¹' Z₂))) :
    boxB Q Z₁ j hj h A ⟨q, hq₁⟩ = boxB Q Z₂ j hj h A ⟨q, hq₂⟩ ∧
      fderiv ℂ (boxB Q Z₁ j hj h) A δA ⟨q, hq₁⟩ = fderiv ℂ (boxB Q Z₂ j hj h) A δA ⟨q, hq₂⟩ := by
  have hf : (fun A' => boxB Q Z₁ j hj h A' ⟨q, hq₁⟩) = fun A' => boxB Q Z₂ j hj h A' ⟨q, hq₂⟩ :=
    funext fun A' => boxB_congr_support Q Z₁ Z₂ hj h A' hcol₁ hRM₁ hcol₂ hRM₂ q hq₁ hq₂ hr₁ hr₂
  refine ⟨congrFun hf A, ?_⟩
  exact (fderiv_pi_apply hd₁ δA _).trans ((congrArg (fun f => fderiv ℂ f A δA) hf).trans
    (fderiv_pi_apply hd₂ δA _).symm)

end RetainedSmallField
end CoreLean

end
