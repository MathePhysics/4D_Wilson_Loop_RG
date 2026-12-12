import CoreLean.LP5g

/-! # `lem:layer-pair`(v), LP5h: `v = e^{iμ}` with `μ ∈ 𝔤^c`

The last step of the proof of (v). The function `λ_B(x) = −i log u_B(x)` is holomorphic in `B` on a polydisc on which
`‖u_B − id‖ ≤ ½` (`chart_uB_bound`, `lem:logarithm`(i)), and has its values in `𝔤` at the real points, where `u_B(x) ∈ G`
lies within `r_G` of `id` (`lem:logarithm`(ii)); so `λ_B(x) ∈ 𝔤^c` at the deviation of the chart (`lieC_of_real_rows`).
With `‖log W‖ ≤ −log(1 − ‖W − id‖) ≤ 2‖W − id‖`, `μ = Ψ(−λ', λ_B)` has `e^{iμ} = w'⁻¹w_B`, `μ ∈ 𝔤^c` and
`‖μ‖ ≤ 6t` when `‖w_B − id‖, ‖w' − id‖ ≤ t ≤ 1/128`.
* `neg_log_one_sub_le`, `chart_log_lieC`, `chart_v_exp`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- `−log(1 − t) ≤ 2t` for `0 ≤ t ≤ ½`. -/
lemma neg_log_one_sub_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : -Real.log (1 - t) ≤ 2 * t := by
  have hp : 0 < 1 - t := by linarith
  have e : -Real.log (1 - t) = Real.log (1 - t)⁻¹ := by rw [Real.log_inv]
  rw [e]
  have h := Real.log_le_sub_one_of_pos (inv_pos.2 hp)
  have h2 : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith
  linarith

/-- **`λ_B ∈ 𝔤^c`** (see the module documentation). -/
theorem chart_log_lieC (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ r C rG : ℝ, 0 < r ∧ 0 < C ∧ 0 < rG ∧ ∀ {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L}
      {hm : P.m₁ ≤ Q.mM} {Y : Set (Tor (ellT Q.L Q.mT))}
      {U V : SupportedConfig (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm))
        (SeqDom.ef (retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)) ⁻¹' Y) N}
      (d : SupportChart hG Q P hm Y U V),
      let T := retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
      let Yf := SeqDom.ef T ⁻¹' Y
      hS T = h → SupportCollar T Yf → 2 * T.L ≤ T.R * T.L ^ T.mM →
      ∀ {α : ℝ}, 0 ≤ α → (T.L : ℝ) ^ 2 * α ≤ 2 * r → SupportedRegularField T hG Yf d.U₀ α →
      ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ P.C_d * d.ε₁ → (T.L : ℝ) * (P.Cmm * ρ₀) ≤ r / 2 →
      C * ((T.L : ℝ) * (P.Cmm * ρ₀)) ≤ min (1 / 2) rG →
      (∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lieC) → ‖supportDeviation hG Q P hm Y U V‖ < ρ₀ →
      ∀ x, (-Complex.I) • LogM (d.wB x : Mat) ∈ G.lieC := by
  obtain ⟨r, C, hr, hC, hBd⟩ := chart_uB_bound G hGc h hh
  obtain ⟨⟨hLogA, -, -, -⟩, ⟨rG, hrG0, -, hlog⟩, -, -⟩ := Logarithm.logarithm G hGc
  refine ⟨r, C, rG, hr, hC, hrG0, ?_⟩
  intro hG Q P hm Y U V d T Yf hTh hcol hRM α hα hαr hreg ρ₀ hρ₀ hρC hρr hρC' hBl hBn x
  obtain ⟨-, -, hAll⟩ := d.move
  have hCmm : 0 ≤ P.Cmm := P.B₆_nonneg.trans P.B₆_le
  have hL0 : (0 : ℝ) ≤ T.L := by positivity
  -- the bound of `u_B` on the polydisc `‖B‖ < ρ₀`
  have hnear : ∀ B : LBond T → Mat, ‖B‖ < ρ₀ → (∀ c, B c ∈ G.lieC) →
      ‖(principalAdmissibleTransformation T .mean (supportedConfigValue T Yf d.U₀)
        (AverageHolo.moveC (supportedConfigValue T Yf d.U₀) (aC T • d.formB B)) x : Mat) - 1‖ ≤ min (1 / 2) rG := by
    intro B hB hl
    have hBC : ‖B‖ < P.C_d * d.ε₁ := lt_of_lt_of_le hB hρC
    have hmono : (T.L : ℝ) * (P.Cmm * ‖B‖) ≤ (T.L : ℝ) * (P.Cmm * ρ₀) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB.le hCmm) hL0
    have h1 := hBd d hTh hcol hRM hα hαr hreg B hBC hl (hmono.trans hρr) x
    exact h1.trans ((mul_le_mul_of_nonneg_left hmono hC.le).trans hρC')
  refine lieC_of_real_rows hG hGc (S := T) hρ₀
    (fun B => (-Complex.I) • LogM (principalAdmissibleTransformation T .mean (supportedConfigValue T Yf d.U₀)
      (AverageHolo.moveC (supportedConfigValue T Yf d.U₀) (aC T • d.formB B)) x : Mat)) ?_ ?_
    (supportDeviation hG Q P hm Y U V) hBn hBl
  · intro B hB hl
    obtain ⟨-, -, hu, -⟩ := hAll B (lt_of_lt_of_le hB hρC) hl
    have hW : ‖(principalAdmissibleTransformation T .mean (supportedConfigValue T Yf d.U₀)
        (AverageHolo.moveC (supportedConfigValue T Yf d.U₀) (aC T • d.formB B)) x : Mat) - 1‖ < 1 :=
      lt_of_le_of_lt ((hnear B hB hl).trans (min_le_left _ _)) (by norm_num)
    have hcomp : AnalyticAt ℂ (fun B' : LBond T → Mat => LogM (principalAdmissibleTransformation T .mean
        (supportedConfigValue T Yf d.U₀) (AverageHolo.moveC (supportedConfigValue T Yf d.U₀)
          (aC T • d.formB B')) x : Mat)) B := (hLogA _ hW).comp_of_eq (hu x).1 rfl
    exact hcomp.fun_const_smul (c := -Complex.I)
  · intro B hB hl
    obtain ⟨-, -, -, -, -, -, -, -, hR, -⟩ := hAll B (lt_of_lt_of_le hB hρC)
      (fun c => GaugeGroup.lie_subset_lieC (hl c))
    obtain ⟨-, hG', -, -⟩ := hR hl
    obtain ⟨A, hA, -, -, hLA⟩ := hlog _ (hG' x) ((hnear B hB (fun c => GaugeGroup.lie_subset_lieC (hl c))).trans
      (min_le_right _ _))
    show (-Complex.I) • LogM _ ∈ G.lie
    rw [hLA, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    exact hA

/-- **`v = e^{iμ}`** (see the module documentation). -/
theorem chart_v_exp (hG : G.LieInput) {w w' : Matˣ} {t : ℝ} (ht : t ≤ 1 / 128) (hw : ‖(w : Mat) - 1‖ ≤ t)
    (hw' : ‖(w' : Mat) - 1‖ ≤ t) (hl : (-Complex.I) • LogM (w : Mat) ∈ G.lieC)
    (hl' : (-Complex.I) • LogM (w' : Mat) ∈ G.lieC) :
    ∃ μ : Mat, μ ∈ G.lieC ∧ ‖μ‖ ≤ 6 * t ∧ w'⁻¹ * w = expU (Complex.I • μ) := by
  have h0 : 0 ≤ t := (norm_nonneg _).trans hw
  set l₁ := (-Complex.I) • LogM (w : Mat) with hl₁
  set l₂ := (-Complex.I) • LogM (w' : Mat) with hl₂
  have hlt : ∀ W : Matˣ, ‖(W : Mat) - 1‖ ≤ t → ‖(-Complex.I) • LogM (W : Mat)‖ ≤ 2 * t ∧
      exp (Complex.I • ((-Complex.I) • LogM (W : Mat))) = W := by
    intro W hW
    have hW1 : ‖(W : Mat) - 1‖ < 1 := by linarith
    have hb : ‖LogM (W : Mat)‖ ≤ -Real.log (1 - ‖(W : Mat) - 1‖) :=
      BakerCampbellHausdorff.norm_log1p_le (𝕂 := ℂ) hW1
    have e1 : Complex.I • ((-Complex.I) • LogM (W : Mat)) = LogM (W : Mat) := by
      rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
    refine ⟨?_, by rw [e1]; exact exp_LogM hW1⟩
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    exact (hb.trans (neg_log_one_sub_le (norm_nonneg _) (by linarith))).trans (by linarith)
  obtain ⟨hn₁, he₁⟩ := hlt w hw
  obtain ⟨hn₂, he₂⟩ := hlt w' hw'
  have hl2 := log_two_gt_eighth
  have hsum : ‖-l₂‖ + ‖l₁‖ ≤ 4 * t := by rw [norm_neg]; linarith
  refine ⟨psi (-l₂) l₁, psi_mem hG ((G.lieCSubmodule hG).neg_mem hl') hl (by linarith), ?_, ?_⟩
  · have := norm_psi_le_mul (X := -l₂) (Y := l₁) (by linarith)
    linarith
  · apply Units.ext
    rw [expU_val, exp_I_psi (by linarith), smul_neg, Units.val_mul]
    have hinv : exp (-(Complex.I • l₂)) = ((w'⁻¹ : Matˣ) : Mat) := by
      have h1 : exp (-(Complex.I • l₂)) * exp (Complex.I • l₂) = 1 := BakerCampbellHausdorff.exp_neg_mul_exp ℂ _
      rw [he₂] at h1
      calc exp (-(Complex.I • l₂)) = exp (-(Complex.I • l₂)) * ((w' : Mat) * ((w'⁻¹ : Matˣ) : Mat)) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
        _ = ((w'⁻¹ : Matˣ) : Mat) := by rw [← mul_assoc, h1, one_mul]
    rw [hinv, he₁]

end RetainedSmallField
end CoreLean

end
