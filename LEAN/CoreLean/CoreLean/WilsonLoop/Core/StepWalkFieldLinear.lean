module

public import CoreLean.WilsonLoop.Core.StepWalkField

@[expose] public section

/-!
# The Field of the Fluctuation with Rows Proportional to the Threshold

`exists_stepWalkField_linear`: the facts on the field of the fluctuation at the background (`exists_stepWalkField`) hold for the real fields with `g‖A‖ < ε^f` with rows at most `C_𝔟ε^f`, where `C_𝔟`
depends on `L`, `r_M`, and the group only. The number `C_𝔟ε^f` is the bound `B_𝔟` of `lem:step-field` for the threshold `ε^f` of a step (Core, the proof of `prop:inner-exponent`).
-/

open Set
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {aV0 aV1 B₃ εBF rM : ℝ}

/-- **The field of the fluctuation with rows proportional to the threshold.** -/
theorem exists_stepWalkField_linear (hrM : 0 < rM) (h9 : 9 ≤ R₀.L) (hB₃ : 0 ≤ B₃) (hFE : StepFieldsExist hG R₀ rM aV0 aV1 B₃ εBF) :
    ∃ (md R₂ Nw : ℕ) (Cb : ℝ), 0 < Cb ∧ ∀ {F : WalkNums} {γ κp c₁₂ C₁₉ a₃ a₅ : ℝ}, 0 < c₁₂ → 0 < a₃ → 0 < a₅ → 0 ≤ γ → 1 < κp →
    ∀ {ε : ℝ}, 0 < ε → ∃ εf₀ : ℝ, 0 < εf₀ ∧ ∀ εf ≤ εf₀,
    ∀ {ν : SettingNumbers} {κ mm cloc : ℝ} {k n mM : ℕ} (𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM)
      {hj : n < 𝒢.S.k} {mw : ℕ} {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {B αb C₁₇ : ℝ}
      (O : StepObjs hG rM F hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇) {RW : ℕ},
      IsWalkSupport 𝒢.S n mw RW 𝒢.ΩD 𝒢.W → md ≤ mw → Nw ≤ 𝒢.S.L ^ mw → (∀ hm : md ≤ 𝒢.S.mM, R₂ ≤ (reblockOf 𝒢.S md hm).R) →
      𝒢.S.mM + n ≤ (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC).mT + (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC).k → (∀ l, 4 * hS 𝒢.S + 4 ≤ nn (hS 𝒢.S) 𝒢.S.mT 𝒢.S.k l) →
      ∀ g : ℝ, 0 < g → ∃ ℋ, StepWalkField O g {A | 𝒢.IsRealField g εf A} (Cb * εf) ε ℋ := by
  obtain ⟨md, R₂, Nw, H⟩ := exists_stepWalkField (P₀ := P₀) hrM h9 hB₃ hFE
  have hh : 1 ≤ hS R₀ := by have h := SequenceAverages.L_eq R₀; omega
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * Lr (hS R₀) ^ 3 * Cul (hS R₀) rM := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ := ⟨_, rfl⟩
  have hP0 : 0 ≤ P := hP ▸ norm_nonneg _
  have hK0 : 0 ≤ K := by
    have hL := Lr_pos (hS R₀)
    have hCul : 0 ≤ Cul (hS R₀) rM := by unfold Cul; positivity
    rw [hK]; positivity
  have ha7 := a7_pos (h := hS R₀) hrM
  have hK1 : 0 < 1 + K := by linarith only [hK0]
  refine ⟨md, R₂, Nw, P * ((1 + K) * (1 + K * a7 (hS R₀) rM)) + 1, by positivity, fun {F γ κp c₁₂ C₁₉ a₃ a₅} h1 h2 h3 h4 h5 {ε} hε => ?_⟩
  obtain ⟨ε₀, hε₀, H'⟩ := H (F := F) (C₁₉ := C₁₉) h1 h2 h3 h4 h5 one_pos hε
  refine ⟨min ε₀ (a7 (hS R₀) rM / (1 + K)), lt_min hε₀ (div_pos ha7 hK1), fun εf hεf {ν κ mm cloc k n mM} 𝒢 {hj mw hmw' hC B αb C₁₇} O {RW} hWs hdw hNw hR₂ hmn hnn g hg => ?_⟩
  obtain ⟨ℋ, hℋ⟩ := H' εf (hεf.trans (min_le_left _ _)) 𝒢 O hWs hdw hNw hR₂ hmn hnn g hg
  refine ⟨ℋ, { hℋ with rows_le := fun A hA => ?_ }⟩
  have hSh : hS 𝒢.S = hS R₀ := by change (𝒢.S.L - 1) / 2 = (R₀.L - 1) / 2; rw [𝒢.L_eq]
  have hmT : 1 ≤ 𝒢.S.mT := by
    by_contra h
    have h1 := 𝒢.wide
    have h2 : 1 ≤ 𝒢.S.L ^ 𝒢.S.mM := Nat.one_le_pow _ _ 𝒢.S.Lpos
    rw [show 𝒢.S.mT = 0 by omega, pow_zero] at h1
    omega
  have hx : ‖((g : ℝ) : ℂ) • A‖ ≤ εf := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg]; exact hA.1.small.le
  have hx0 := norm_nonneg (((g : ℝ) : ℂ) • A)
  have hx1 : (1 + K) * ‖((g : ℝ) : ℂ) • A‖ ≤ a7 (hS R₀) rM := (le_div_iff₀' hK1).1 (hx.trans (hεf.trans (min_le_right _ _)))
  rw [← hSh] at hh hK hx1 ha7 ⊢
  have h6 := rows_layerNorm_le hG 𝒢.S n O.σ hh hmT hj hrM (((g : ℝ) : ℂ) • A) (by rw [← hK]; exact hx1) (Ω := Set.univ)
  rw [← hK, ← hP] at h6
  refine h6.trans ?_
  obtain ⟨x, hxd⟩ : ∃ x, x = ‖((g : ℝ) : ℂ) • A‖ := ⟨_, rfl⟩
  rw [← hxd] at hx hx0 hx1 ⊢
  have h7 : ((1 + K) * x) ^ 2 ≤ a7 (hS 𝒢.S) rM * ((1 + K) * x) := by
    rw [sq]; exact mul_le_mul_of_nonneg_right hx1 (mul_nonneg hK1.le hx0)
  calc P * ((1 + K) * x + K * ((1 + K) * x) ^ 2) ≤ P * ((1 + K) * x + K * (a7 (hS 𝒢.S) rM * ((1 + K) * x))) :=
        mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left h7 hK0)) hP0
    _ = P * ((1 + K) * (1 + K * a7 (hS 𝒢.S) rM)) * x := by ring
    _ ≤ (P * ((1 + K) * (1 + K * a7 (hS 𝒢.S) rM)) + 1) * x := mul_le_mul_of_nonneg_right (by linarith only []) hx0
    _ ≤ _ := mul_le_mul_of_nonneg_left hx (by positivity)

end CoreLean.WilsonLoop

end
