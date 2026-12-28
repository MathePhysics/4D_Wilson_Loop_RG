module

public import CoreLean.LP5d
public import CoreLean.LP5i

@[expose] public section

/-! # `lem:layer-pair`(v), LP5l: the comparison of two charts

* `exp_deviation`: `e^{iB(c)}V₀(c) = M(𝐔)(c)` at the layer bonds of the support (`exp log = id` on the slit plane).
* `v_compare`: for charts `d`, `d'` at `U`, `U'` and one configuration `𝐔`, and the wide charts `d⁺`, `d'⁺` at the same
  pairs with `ε₁⁺ ≥ 16ρ`, `ρ ≥ ‖B‖_∞, ‖B'‖_∞`: `U'(B') = U(B)` on the bonds of the support. The wide charts are
  compared by `lem:derived-real-part` (`derived_real_part_chart`, with `R = Ψ(−B', B)` from `derived_R`), and each chart
  with its wide chart by `same_base_moved`. -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal
  RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable {hG : G.LieInput} {Q : SeqDom} {P : DerivedConstants hG Q.L} {hm : P.m₁ ≤ Q.mM}
  {Y : Set (Tor (ellT Q.L Q.mT))}

local notation "T" => retainedBaseReblock Q P.m₁ hm (retained_base_cells hm)
local notation "Yf" => SeqDom.ef T ⁻¹' Y

/-- `e^{iB(c)}V₀(c) = M(𝐔)(c)`. -/
theorem exp_deviation {U V : SupportedConfig T Yf N} (hdef : SupportDeviationDefined hG Q P hm Y U V)
    (c : LBond T) (hc : c ∈ retainedLayerBonds T ((T).ef '' Yf)) :
    exp (Complex.I • supportDeviation hG Q P hm Y U V c) * ((supportData hG Q P hm Y U c : Matˣ) : Mat) =
      ((layerData T (supportedConfigValue T Yf V) c : Matˣ) : Mat) := by
  classical
  have e1 : Complex.I • supportDeviation hG Q P hm Y U V c =
      Logarithm.principalLog (supportDeviationMatrix hG Q P hm Y U V c) := by
    unfold supportDeviation
    rw [if_pos hc, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  rw [e1, Logarithm.exp_principalLog (hdef c hc)]
  simp only [supportDeviationMatrix]
  rw [mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one]

/-- **The comparison of two charts** (see the module documentation). -/
theorem v_compare (hGc : IsClosed G.mats) {U U' V : SupportedConfig T Yf N}
    (d dw : SupportChart hG Q P hm Y U V) (d' dw' : SupportChart hG Q P hm Y U' V)
    (hcol : SupportCollar T Yf) (hRM : 2 * (T).L ≤ (T).R * (T).L ^ (T).mM)
    (hComplex : G.carrier ≤ G.complexified) {cax : ℝ}
    (hAxC : ∀ (X : SupportedConfig T Yf N) (α : ℝ), 0 ≤ α → (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax →
      SupportedRegularField T hG Yf X α → AxialTransportData G T .mean (supportedConfigValue T Yf X))
    {εw ρ cR c₀ : ℝ} (hcR : ∀ (V₀ V₀' : Matˣ) (W B B' : Mat) (ρ : ℝ),
      V₀ ∈ G.carrier → V₀' ∈ G.carrier → exp (Complex.I • B) * (V₀ : Mat) = W →
      exp (Complex.I • B') * (V₀' : Mat) = W → ‖B‖ ≤ ρ → ‖B'‖ ≤ ρ → ρ ≤ cR →
      exp (Complex.I • psi (-B') B) = ((V₀' * V₀⁻¹ : Matˣ) : Mat) ∧ ‖psi (-B') B‖ ≤ 3 * ρ ∧
        psi (-B') B ∈ G.lie)
    (hc₀ : ∀ (L : Set (LBond T)) {R B'' : LBond T → Mat} {ρ : ℝ}, ρ ≤ c₀ → (∀ c, ‖R c‖ ≤ 3 * ρ) →
      (∀ c, R c ∈ G.lie) → ‖B''‖ ≤ 2 * ρ → (∀ c, B'' c ∈ G.lie) → ∀ c, derivedBeta L R B'' c ∈ G.lie)
    (hdw : dw.ε₁ = εw) (hdw' : dw'.ε₁ = εw) (hρ0 : 0 < ρ) (hρ16 : 16 * ρ ≤ εw) (hρ64 : ρ ≤ 1 / 64)
    (hρR : ρ ≤ cR) (hρc : ρ ≤ c₀)
    (hB : ‖supportDeviation hG Q P hm Y U V‖ ≤ ρ) (hB' : ‖supportDeviation hG Q P hm Y U' V‖ ≤ ρ)
    (hBl : ∀ c, supportDeviation hG Q P hm Y U V c ∈ G.lieC)
    (hB'l : ∀ c, supportDeviation hG Q P hm Y U' V c ∈ G.lieC)
    (hOrb : ∀ B : LBond T → Mat, ‖B‖ ≤ εw → (∀ c, B c ∈ G.lie) → ∃ α : ℝ, 0 ≤ α ∧
      (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
      RetainedSupportedMinimalOrbitAt hG T Yf (retainedBackgroundMovedData (supportData hG Q P hm Y U) B) P.aV0 α)
    (hOrb' : ∀ B : LBond T → Mat, ‖B‖ ≤ εw → (∀ c, B c ∈ G.lie) → ∃ α : ℝ, 0 ≤ α ∧
      (((T).L : ℕ) : ℝ) ^ 2 * α ≤ cax ∧
      RetainedSupportedMinimalOrbitAt hG T Yf (retainedBackgroundMovedData (supportData hG Q P hm Y U') B) P.aV0 α) :
    restrictSupport T Yf (d'.moved (supportDeviation hG Q P hm Y U' V)) =
      restrictSupport T Yf (d.moved (supportDeviation hG Q P hm Y U V)) := by
  classical
  set Lb := retainedLayerBonds T ((T).ef '' Yf) with hLb
  set B := supportDeviation hG Q P hm Y U V with hBdef
  set B' := supportDeviation hG Q P hm Y U' V with hB'def
  set V₀ := supportData hG Q P hm Y U with hV₀
  set V₀' := supportData hG Q P hm Y U' with hV₀'
  have hCd : 1 ≤ P.C_d := P.one_le_C_d
  have hεw0 : 0 ≤ εw := by linarith
  have hεwC : εw ≤ P.C_d * εw := le_mul_of_one_le_left hεw0 hCd
  -- `R = Ψ(−B', B)` at the layer bonds of the support
  have hRc : ∀ c ∈ Lb, exp (Complex.I • psi (-B' c) (B c)) = ((V₀' c * (V₀ c)⁻¹ : Matˣ) : Mat) ∧
      ‖psi (-B' c) (B c)‖ ≤ 3 * ρ ∧ psi (-B' c) (B c) ∈ G.lie := fun c hc =>
    hcR (V₀ c) (V₀' c) _ (B c) (B' c) ρ (dw.data_mem c) (dw'.data_mem c) (exp_deviation dw.defined c hc)
      (exp_deviation dw'.defined c hc) ((norm_le_pi_norm B c).trans hB) ((norm_le_pi_norm B' c).trans hB') hρR
  let R : LBond T → Mat := fun c => if c ∈ Lb then psi (-B' c) (B c) else 0
  have hR : ∀ c, ‖R c‖ ≤ 3 * ρ := by
    intro c
    by_cases hc : c ∈ Lb
    · simp only [R, if_pos hc]; exact (hRc c hc).2.1
    · simp only [R, if_neg hc, norm_zero]; positivity
  have hRl : ∀ c, R c ∈ G.lie := by
    intro c
    by_cases hc : c ∈ Lb
    · simp only [R, if_pos hc]; exact (hRc c hc).2.2
    · simp only [R, if_neg hc]; exact G.zero_mem_lie
  have hRe : ∀ c ∈ Lb, exp (Complex.I • R c) = ((V₀' c * (V₀ c)⁻¹ : Matˣ) : Mat) := by
    intro c hc
    simp only [R, if_pos hc]
    exact (hRc c hc).1
  have hER : ∀ c ∈ Lb, exp (Complex.I • B' c) * exp (Complex.I • R c) = exp (Complex.I • B c) := by
    intro c hc
    rw [hRe c hc, Units.val_mul]
    have h1 := exp_deviation dw.defined c hc
    have h2 := exp_deviation dw'.defined c hc
    calc exp (Complex.I • B' c) * ((V₀' c : Mat) * ((V₀ c)⁻¹ : Matˣ))
        = (exp (Complex.I • B' c) * (V₀' c : Mat)) * ((V₀ c)⁻¹ : Matˣ) := by rw [mul_assoc]
      _ = (exp (Complex.I • B c) * (V₀ c : Mat)) * ((V₀ c)⁻¹ : Matˣ) := by rw [h2, ← h1]
      _ = exp (Complex.I • B c) := by rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
  -- the wide charts agree
  have h8 : 8 * ρ < P.C_d * dw.ε₁ := by rw [hdw]; linarith
  have h2 : 2 * ρ ≤ P.C_d * dw'.ε₁ := by rw [hdw']; linarith
  have hwide : restrictSupport T Yf (dw'.moved B') = restrictSupport T Yf (dw.moved B) := by
    refine derived_real_part_chart hGc dw dw' hρ0 hρ64 R hR hRl hB hB' hB'l hER h8 h2 ?_
    intro B'' hr hn
    have hβn : ‖derivedBeta Lb R B''‖ ≤ 8 * ρ := derivedBeta_norm Lb hρ0.le hρ64 hR hn.le
    have hβr := hc₀ Lb hρc hR hRl hn.le hr
    have hdata : ∀ c ∈ Lb, retainedBackgroundMovedData V₀ (derivedBeta Lb R B'') c =
        retainedBackgroundMovedData V₀' B'' c := by
      intro c hc
      apply Units.ext
      simp only [retainedBackgroundMovedData, Units.val_mul, expU_val]
      have hb := (derived_beta (hR c) ((norm_le_pi_norm B'' c).trans hn.le) hρ64).1
      have hβc : derivedBeta Lb R B'' c = psi (B'' c) (R c) := by simp only [derivedBeta, if_pos hc]
      rw [hβc, hb, mul_assoc, hRe c hc, Units.val_mul, mul_assoc ((V₀' c : Mat)), ← Units.val_mul (V₀ c)⁻¹,
        inv_mul_cancel, Units.val_one, mul_one]
    obtain ⟨α, hα, hαc, hO⟩ := hOrb' B'' (by linarith) hr
    exact derived_real_point dw dw' hcol hRM hComplex hAxC B'' _ hr (by rw [hdw']; linarith) hβr
      (by rw [hdw]; linarith) hdata hα hαc hO
  -- each chart agrees with its wide chart
  have hsame : restrictSupport T Yf (d.moved B) = restrictSupport T Yf (dw.moved B) := by
    refine same_base_moved hGc d dw hcol hRM hComplex hAxC (r := min (P.C_d * d.ε₁) εw)
      (lt_min (lt_of_le_of_lt (norm_nonneg _) d.small) (by linarith)) (min_le_left _ _)
      (by rw [hdw]; exact (min_le_right _ _).trans hεwC) (fun B'' hn hr => hOrb B'' (hn.le.trans (min_le_right _ _)) hr)
      B (lt_min d.small (by linarith)) hBl
  have hsame' : restrictSupport T Yf (d'.moved B') = restrictSupport T Yf (dw'.moved B') := by
    refine same_base_moved hGc d' dw' hcol hRM hComplex hAxC (r := min (P.C_d * d'.ε₁) εw)
      (lt_min (lt_of_le_of_lt (norm_nonneg _) d'.small) (by linarith)) (min_le_left _ _)
      (by rw [hdw']; exact (min_le_right _ _).trans hεwC) (fun B'' hn hr => hOrb' B'' (hn.le.trans (min_le_right _ _)) hr)
      B' (lt_min d'.small (by linarith)) hB'l
  rw [hsame', hwide, ← hsame]

end RetainedSmallField
end CoreLean

end
