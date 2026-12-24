module

public import CoreLean.US15f2

@[expose] public section

/-! # `lem:unit-second-entry`, US15f3: the numerical conditions on one walk sequence

`USENum` holds when `γ ≤ 1`, `γY ≤ ½` and `C_I ≥ X_O + X_O' + B_G + B_F + Ĉ` (`usenum_of`): `θ₁ = γΘ`, `B_O = γX_O ≤ X_O`,
`B_O' = γX_O' ≤ X_O'`, `B_I = γB_{I,1}`, `C_j = γC_{j,1}`, `C_T' ≤ P(B_F + X_O')`, hence `C ≤ γĈ` (`C_le`), and each
condition is one of the five terms of `γY` (`useY_split`) or follows from `C_I`.
* `C_le`, `usenum_of`. -/

open scoped Matrix.Norms.L2Operator


noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks

open scoped Classical
open PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {S : SeqDom} {n : ℕ}

local notation "Fm" => Form1 N (nn (hS S) S.mT S.k n)
local notation "Dat" => (LBond (oldSeq S n) → Mat)
local notation "Cc" => {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1)) // c ∈ cO S n}

variable (mw : ℕ) (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

local notation "T" => walkSeq S n mw hmw hC
local notation "E3" => (Form2 N (SequenceAverages.N0 T) × Form0 N (SequenceAverages.N0 T) ×
  Form1 N (SequenceAverages.N0 T))

open SmallFieldDecay

open SmallFieldDecay

omit [NeZero N] in
/-- **The monotonicity of `C` in `C_T'`**, with `B_I = γB_{I,1}`, `C_j = γC_{j,1}`. -/
lemma C_le {γ s a b N2 BTc BUc L2 BI₁ Cj₁ X Y : ℝ} (hγ : 0 ≤ γ) (hs : 0 ≤ s) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hN2 : 0 ≤ N2) (hBTc : 0 ≤ BTc) (hBUc : 0 ≤ BUc) (hCj : 0 ≤ Cj₁) (hXY : X ≤ Y) :
    s * 1 * (a * N2 * BTc * (b * N2 * (L2 * s * (γ * BI₁) + (γ * Cj₁) * X) * BUc)) ≤
      γ * (s * 1 * (a * N2 * BTc * (b * N2 * (L2 * s * BI₁ + Cj₁ * Y) * BUc))) := by
  have e : s * 1 * (a * N2 * BTc * (b * N2 * (L2 * s * (γ * BI₁) + (γ * Cj₁) * X) * BUc)) =
      γ * (s * 1 * (a * N2 * BTc * (b * N2 * (L2 * s * BI₁ + Cj₁ * X) * BUc))) := by ring
  rw [e]
  gcongr

/-- **The numbers of `lem:unit-second-entry`** on one walk sequence: `USENum` from `γ ≤ 1`, `γY ≤ ½` and
`C_I ≥ X_O + X_O' + B_G + B_F + Ĉ`, with `θ_R = K_θγ`. -/
theorem usenum_of {RW : ℕ} {δ₀ θΓ Cinv Clf Cπ KC2 γ Bw δu Kθ BD BL Bt BPP BC BF Cq K BTc BUc θU CinvU CI : ℝ}
    (hCinv : 0 ≤ Cinv) (hClf : 0 ≤ Clf) (hCπ : 0 ≤ Cπ) (hKC2 : 0 ≤ KC2) (hBw : 0 ≤ Bw) (hKθ : 0 ≤ Kθ)
    (hBD : 0 ≤ BD) (hBL : 0 ≤ BL) (hBt : 0 ≤ Bt) (hBPP : 0 ≤ BPP) (hBC : 0 ≤ BC) (hBF : 0 ≤ BF) (hCq : 0 ≤ Cq)
    (hK : 0 ≤ K) (hBTc : 0 ≤ BTc) (hBUc : 0 ≤ BUc) (hCinvU : 0 ≤ CinvU) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let Θ := useΘ T N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF
    let XO := useXO T RW δu Θ (2 * Bw)
    let XO' := useXO T RW δu Θ BF
    let Ĉ := useĈ T N RW θΓ Cinv Clf δu XO XO' BF Cq K BTc BUc
    γ * useY T RW θΓ Cinv Clf δu Θ XO Ĉ θU CinvU ≤ 1 / 2 → XO + XO' + 2 * Bw + BF + Ĉ ≤ CI →
    USENum (N := N) mw hmw hC RW δ₀ θΓ Cinv Clf Cπ KC2 γ Bw δu (Kθ * γ) BD BL Bt BPP BC BF Cq K BTc BUc θU CinvU
      CI := by
  intro Θ XO XO' Ĉ hY hCI
  have hΘ : 0 ≤ Θ := useΘ_nonneg T N RW hCinv hClf hCπ hKC2 hBw hKθ hBD hBL hBt hBPP hBC hBF
  have hXO : 0 ≤ XO := useXO_nonneg T RW hΘ (by linarith)
  have hXO' : 0 ≤ XO' := useXO_nonneg T RW hΘ hBF
  have hĈ : 0 ≤ Ĉ := useĈ_nonneg T N RW hCinv hClf hXO hXO' hBF hCq hK hBTc hBUc
  obtain ⟨y1, y2, y3, y4, y5⟩ := useY_split T RW hCinv hClf hΘ hXO hĈ hCinvU hγ0 hY
  have hc : ∀ α δ, 0 ≤ ((T).toContSeq).c1 α δ := fun α δ => c1_nonneg (S := T) α δ
  have hND : 0 ≤ countND RW := by unfold countND; positivity
  have hN2' : 0 ≤ countN2 (T).L RW := by unfold countN2; positivity
  delta USENum
  intro δD N2 CXinv₀ CT₀ CΔs BD2 BG BGP BPc θ₁ BO BO' δ₀' δD' θZ θZY BI CXinv CT' δT E0 Cj C δ3
  have hθ : θ₁ = γ * Θ := useTheta_smul T RW δu γ Kθ BGP (CΔs * CT₀) BPc
  have hBO : BO = γ * XO := by simp only [BO, BG, N2, hθ, XO, useXO]; ring
  have hBO' : BO' = γ * XO' := by simp only [BO', N2, hθ, XO', useXO]; ring
  have hBOle : BO ≤ XO := by rw [hBO]; exact mul_le_of_le_one_left hXO hγ1
  have hBO'le : BO' ≤ XO' := by rw [hBO']; exact mul_le_of_le_one_left hXO' hγ1
  have hBI : BI = γ * useBI₁ T RW θΓ Cinv Clf δu XO := by
    simp only [BI, θZY, θZ, hBO, N2, δD', δ₀', useBI₁]; ring
  have hCj : Cj = γ * useCj₁ T N θΓ Cq K δu := by simp only [Cj, δT, δD', δ₀', E0, useCj₁]; ring
  have hP : 0 ≤ useP T RW θΓ Cinv Clf δu := by
    unfold useP
    have := hc (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 3)
    have := hc (1 / 4) (2 ^ 14 * δu / 2 ^ 18)
    have := hc (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 4)
    positivity
  have hCT : CT' ≤ useP T RW θΓ Cinv Clf δu * (BF + XO') := by
    have e : CT' = useP T RW θΓ Cinv Clf δu * (BF + BO') := by simp only [CT', CXinv, N2, δD', δ₀', useP]
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hP
  have hCj0 : 0 ≤ useCj₁ T N θΓ Cq K δu := by
    unfold useCj₁
    have := hc (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4)
    have := cse_nonneg T
    positivity
  have hC : C ≤ γ * Ĉ := by
    have e : C = (2 + Real.sqrt N) * 1 * (((T).toContSeq).c1 (1 / 4) (δT / 4 / 2) * N2 * BTc *
        (((T).toContSeq).c1 (1 / 4) (δT / 4) * N2 * ((S.L : ℝ) ^ 2 * (2 + Real.sqrt N) *
          (γ * useBI₁ T RW θΓ Cinv Clf δu XO) + (γ * useCj₁ T N θΓ Cq K δu) * CT') * BUc)) := by
      rw [← hBI, ← hCj]
    rw [e]
    exact (C_le hγ0 (by positivity) (hc _ _) (hc _ _) hN2' hBTc hBUc hCj0 hCT).trans (le_of_eq rfl)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine le_trans (le_of_eq ?_) y1
    rw [hθ]; simp only [N2]; ring
  · rw [hBO]
    calc γ * XO ≤ γ * CI := mul_le_mul_of_nonneg_left (by linarith) hγ0
      _ = CI * γ := by ring
  · rw [hBO']
    calc γ * XO' ≤ γ * CI := mul_le_mul_of_nonneg_left (by linarith) hγ0
      _ = CI * γ := by ring
  · show 2 * Bw + BO ≤ CI
    linarith
  · linarith
  · refine le_trans (le_of_eq ?_) y2
    rw [hBO]; simp only [N2, δD', δ₀']; ring
  · calc C ≤ γ * Ĉ := hC
      _ ≤ γ * CI := mul_le_mul_of_nonneg_left (by linarith) hγ0
      _ = CI * γ := by ring
  · refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hND)
      (by have := hc (1 / 2) (2 * (δT / 4 / 2 / 2)); positivity)) (le_trans (le_of_eq ?_) y3)
    simp only [δT, δD', δ₀']; ring
  · refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC
      (by have := hc (1 / 4) δ3; positivity)) hCinvU) (by have := hc (1 / 2) (δ3 / 2 / 2); positivity))
      (le_trans (le_of_eq ?_) y4)
    simp only [δ3, δT, δD', δ₀', N2]; ring
  · refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hC (by have := hc (1 / 4) δ3; positivity)) hCinvU) (by norm_num))
      (by have := hc (1 / 4) (δ3 / 2 / 2); positivity))
      (le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_left y5 hCinvU) (by linarith)))
    simp only [δ3, δT, δD', δ₀', N2]; ring

end WalkFamilies
end CoreLean

end
