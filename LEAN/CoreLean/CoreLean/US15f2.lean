module

public import CoreLean.US15e2
public import CoreLean.US15f1

@[expose] public section

/-! # `lem:unit-second-entry`, US15f2: the numbers

The constants of `USENum` are linear in `γ`: `θ₁ = γΘ` (`useTheta_smul`), `B_O = γX_O`, `B_O' = γX_O'`, `B_I = γB_{I,1}`,
`C_j = γC_{j,1}`, and `C ≤ γĈ` for `γ ≤ 1`; with `C_I ≥ X_O + X_O' + B_G + B_F + Ĉ` and `γY ≤ ½` (`useY`, the coefficients of
`γ` in the five smallness conditions) all conditions of `USENum` hold (`usenum_of`). The `γ`-free constants are functions of
`L` (`useΘ`, `useXO`, `useĈ`, `useY`).
* `useTheta_smul`, `useΘ`, `useXO`, `useĈ`, `useY`, their nonnegativity, `useY_split`, `usenum_of`. -/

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
/-- **`θ₁` is linear in `(θ_R, B_{Δ2})`.** -/
lemma useTheta_smul (W : SeqDom) (RW : ℕ) (δu γ a BGP b BP : ℝ) :
    useTheta W RW δu (a * γ) BGP (b * γ) BP = γ * useTheta W RW δu a BGP b BP := by
  unfold useTheta
  ring

/-- **The `γ`-free constants of `lem:unit-second-entry`** on a sequence `W` (functions of `W.L` only): `Θ` with
`θ₁ = γΘ`, `X_O`, `X_O'` with `B_O = γX_O`, `B_O' = γX_O'`, and `Ĉ` with `C ≤ γĈ` for `γ ≤ 1`. -/
def useΘ (W : SeqDom) (N RW : ℕ) (δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF : ℝ) : ℝ :=
  useTheta W RW δu Kθ (gptB W N RW (32 * δu) Bt BPP BC (2 * Bw) BF)
    ((48 * N * KC2 * cse W * (W.L : ℝ) ^ 6 * (W.toContSeq).c1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 4) *
      Real.exp ((2 * (2 + 16 * (W.L : ℝ)) + (4 + 16 * (W.L : ℝ))) / 4)) *
      ((W.toContSeq).c1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 2 ^ 3) * (W.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) *
        (W.L : ℝ) ^ 3 * countN2 W.L RW ^ 2 * (Cinv * (1 + (W.toContSeq).c1 (1 / 4) (min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) / 4))) *
        Clf * Cπ))
    (1 + (W.toContSeq).c1 (1 / 4) (2 * δu) * (W.L : ℝ) * countN2 W.L RW * BD * BL)

/-- `X_O` (with `B = B_G`) and `X_O'` (with `B = B_F`). -/
def useXO (W : SeqDom) (RW : ℕ) (δu Θ B : ℝ) : ℝ :=
  (W.toContSeq).c1 (1 / 4) (δu / 2 ^ 3) * W.L * countN2 W.L RW * (2 * Θ) * B

/-- `B_{I,1}` with `B_I = γB_{I,1}`. -/
def useBI₁ (W : SeqDom) (RW : ℕ) (θΓ Cinv Clf δu XO : ℝ) : ℝ :=
  (W.toContSeq).c1 (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 4) * (W.L : ℝ) ^ (0 : ℤ).natAbs * countN2 W.L RW * Cinv *
    (2 * ((W.toContSeq).c1 (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4)) * (W.L : ℝ) ^ 2 * countN2 W.L RW * Cinv *
      ((W.toContSeq).c1 (1 / 4) (2 ^ 14 * δu / 2 ^ 18 / 2) * (W.L : ℝ) ^ (1 : ℤ).natAbs * countN2 W.L RW * Clf *
        ((W.toContSeq).c1 (1 / 4) (2 ^ 14 * δu / 2 ^ 18) * (W.L : ℝ) ^ (0 : ℤ).natAbs * countN2 W.L RW * XO * Clf))))

/-- The factor `P` of `C_T' = P(B_F + B_O')`. -/
def useP (W : SeqDom) (RW : ℕ) (θΓ Cinv Clf δu : ℝ) : ℝ :=
  (W.toContSeq).c1 (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 3) * (W.toContSeq).c1 (1 / 4) (2 ^ 14 * δu / 2 ^ 18) * (W.L : ℝ) ^ 3 * countN2 W.L RW ^ 2 *
    (Cinv * (1 + (W.toContSeq).c1 (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 4))) * Clf

/-- `C_{j,1}` with `C_j = γC_{j,1}`. -/
def useCj₁ (W : SeqDom) (N : ℕ) (θΓ Cq K δu : ℝ) : ℝ :=
  N * (16 * (Cq * K * (cse W * (W.L : ℝ) ^ 12 * (W.toContSeq).c1 (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4) *
    Real.exp ((2 * (12 * (W.L : ℝ) ^ 4) + 12 * (W.L : ℝ) ^ 4) / 4))))

/-- `Ĉ`, with `C ≤ γĈ` for `γ ≤ 1`. -/
def useĈ (W : SeqDom) (N RW : ℕ) (θΓ Cinv Clf δu XO XO' BF Cq K BTc BUc : ℝ) : ℝ :=
  (2 + Real.sqrt N) * 1 * ((W.toContSeq).c1 (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2) * countN2 W.L RW * BTc *
    ((W.toContSeq).c1 (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4) * countN2 W.L RW * ((W.L : ℝ) ^ 2 * (2 + Real.sqrt N) *
      useBI₁ W RW θΓ Cinv Clf δu XO + useCj₁ W N θΓ Cq K δu * (useP W RW θΓ Cinv Clf δu * (BF + XO'))) * BUc))

/-- The sum `Y` of the coefficients of `γ` in the smallness conditions. -/
def useY (W : SeqDom) (RW : ℕ) (θΓ Cinv Clf δu Θ XO Ĉ θU CinvU : ℝ) : ℝ :=
  let c := fun (α δ : ℝ) => (W.toContSeq).c1 α δ
  let N2 := countN2 W.L RW
  let δ₀' := 2 ^ 14 * δu
  let δD' := min (θΓ / 8) (δ₀' / 2 ^ 18 / 4)
  let δ3 := min (δD' / 2 ^ 4 / 4 / 2 / 2) (θU / 8)
  c (1 / 2) (δu / 2 ^ 3) * N2 * Θ +
  c (1 / 2) (δD' / 4) * N2 * (c (1 / 4) δD' * (W.L : ℝ) ^ 2 * N2 * Cinv *
    (c (1 / 4) (δ₀' / 2 ^ 18 / 2) * (W.L : ℝ) ^ (1 : ℤ).natAbs * N2 * Clf *
      (c (1 / 4) (δ₀' / 2 ^ 18) * (W.L : ℝ) ^ (0 : ℤ).natAbs * N2 * XO * Clf))) +
  countND RW * Ĉ * (4 * c (1 / 2) (2 * (δD' / 2 ^ 4 / 4 / 2 / 2))) +
  c (1 / 2) (δ3 / 2 / 2) * N2 * (c (1 / 4) δ3 * (W.L : ℝ) ^ (0 : ℤ).natAbs * N2 * Ĉ * CinvU) +
  2 * (c (1 / 4) (δ3 / 2 / 2) * (W.L : ℝ) ^ (0 : ℤ).natAbs * N2 * (c (1 / 4) δ3 * (W.L : ℝ) ^ (0 : ℤ).natAbs * N2 * Ĉ *
    CinvU))

omit [NeZero N] in
lemma useΘ_nonneg (W : SeqDom) (N RW : ℕ) {δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF : ℝ} (hCinv : 0 ≤ Cinv)
    (hClf : 0 ≤ Clf) (hCπ : 0 ≤ Cπ) (hKC2 : 0 ≤ KC2) (hBw : 0 ≤ Bw) (hKθ : 0 ≤ Kθ) (hBD : 0 ≤ BD) (hBL : 0 ≤ BL)
    (hBt : 0 ≤ Bt) (hBPP : 0 ≤ BPP) (hBC : 0 ≤ BC) (hBF : 0 ≤ BF) :
    0 ≤ useΘ W N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF := by
  have h2 := useBD2_nonneg W N RW (δ₀ := δ₀) (θΓ := θΓ) hCinv hClf hCπ hKC2 (zero_le_one : (0 : ℝ) ≤ 1)
  simp only [mul_one] at h2
  have := c1_nonneg (S := W) (1 / 4) (2 * δu)
  have : 0 ≤ countN2 W.L RW := by unfold countN2; positivity
  exact useTheta_nonneg W RW hKθ (gptB_nonneg W N RW hBt hBPP hBC (by linarith) hBF) h2 (by positivity)

omit [NeZero N] in
lemma useXO_nonneg (W : SeqDom) (RW : ℕ) {δu Θ B : ℝ} (hΘ : 0 ≤ Θ) (hB : 0 ≤ B) : 0 ≤ useXO W RW δu Θ B := by
  unfold useXO
  have := c1_nonneg (S := W) (1 / 4) (δu / 2 ^ 3)
  have : 0 ≤ countN2 W.L RW := by unfold countN2; positivity
  positivity

omit [NeZero N] in
lemma useĈ_nonneg (W : SeqDom) (N RW : ℕ) {θΓ Cinv Clf δu XO XO' BF Cq K BTc BUc : ℝ} (hCinv : 0 ≤ Cinv)
    (hClf : 0 ≤ Clf) (hXO : 0 ≤ XO) (hXO' : 0 ≤ XO') (hBF : 0 ≤ BF) (hCq : 0 ≤ Cq) (hK : 0 ≤ K) (hBTc : 0 ≤ BTc)
    (hBUc : 0 ≤ BUc) : 0 ≤ useĈ W N RW θΓ Cinv Clf δu XO XO' BF Cq K BTc BUc := by
  unfold useĈ useBI₁ useP useCj₁
  have hN2 : 0 ≤ countN2 W.L RW := by unfold countN2; positivity
  have := cse_nonneg W
  have := c1_nonneg (S := W) (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 4)
  have := c1_nonneg (S := W) (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4))
  have := c1_nonneg (S := W) (1 / 4) (2 ^ 14 * δu / 2 ^ 18 / 2)
  have := c1_nonneg (S := W) (1 / 4) (2 ^ 14 * δu / 2 ^ 18)
  have := c1_nonneg (S := W) (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 3)
  have := c1_nonneg (S := W) (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4)
  have := c1_nonneg (S := W) (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2)
  have := c1_nonneg (S := W) (1 / 4) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4)
  positivity

omit [NeZero N] in
lemma five_le {γ a b c d e : ℝ} (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : γ * (a + b + c + d + e) ≤ 1 / 2) :
    γ * a ≤ 1 / 2 ∧ γ * b ≤ 1 / 2 ∧ γ * c ≤ 1 / 2 ∧ γ * d ≤ 1 / 2 ∧ γ * e ≤ 1 / 2 := by
  refine ⟨le_trans (mul_le_mul_of_nonneg_left (by linarith) hγ) h, le_trans (mul_le_mul_of_nonneg_left (by linarith) hγ) h,
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hγ) h, le_trans (mul_le_mul_of_nonneg_left (by linarith) hγ) h,
    le_trans (mul_le_mul_of_nonneg_left (by linarith) hγ) h⟩

omit [NeZero N] in
/-- **The five smallness conditions** from `γY ≤ ½`. -/
lemma useY_split (W : SeqDom) (RW : ℕ) {θΓ Cinv Clf δu Θ XO Ĉ θU CinvU γ : ℝ} (hCinv : 0 ≤ Cinv) (hClf : 0 ≤ Clf)
    (hΘ : 0 ≤ Θ) (hXO : 0 ≤ XO) (hĈ : 0 ≤ Ĉ) (hCinvU : 0 ≤ CinvU) (hγ : 0 ≤ γ)
    (hY : γ * useY W RW θΓ Cinv Clf δu Θ XO Ĉ θU CinvU ≤ 1 / 2) :
    let c := fun (α δ : ℝ) => (W.toContSeq).c1 α δ
    let N2 := countN2 W.L RW
    let δ₀' := 2 ^ 14 * δu
    let δD' := min (θΓ / 8) (δ₀' / 2 ^ 18 / 4)
    let δ3 := min (δD' / 2 ^ 4 / 4 / 2 / 2) (θU / 8)
    γ * (c (1 / 2) (δu / 2 ^ 3) * N2 * Θ) ≤ 1 / 2 ∧
    γ * (c (1 / 2) (δD' / 4) * N2 * (c (1 / 4) δD' * (W.L : ℝ) ^ 2 * N2 * Cinv *
      (c (1 / 4) (δ₀' / 2 ^ 18 / 2) * (W.L : ℝ) ^ (1 : ℤ).natAbs * N2 * Clf *
        (c (1 / 4) (δ₀' / 2 ^ 18) * (W.L : ℝ) ^ (0 : ℤ).natAbs * N2 * XO * Clf)))) ≤ 1 / 2 ∧
    γ * (countND RW * Ĉ * (4 * c (1 / 2) (2 * (δD' / 2 ^ 4 / 4 / 2 / 2)))) ≤ 1 / 2 ∧
    γ * (c (1 / 2) (δ3 / 2 / 2) * N2 * (c (1 / 4) δ3 * (W.L : ℝ) ^ (0 : ℤ).natAbs * N2 * Ĉ * CinvU)) ≤ 1 / 2 ∧
    γ * (2 * (c (1 / 4) (δ3 / 2 / 2) * (W.L : ℝ) ^ (0 : ℤ).natAbs * N2 * (c (1 / 4) δ3 * (W.L : ℝ) ^ (0 : ℤ).natAbs *
      N2 * Ĉ * CinvU))) ≤ 1 / 2 := by
  intro c N2 δ₀' δD' δ3
  have hc : ∀ α δ, 0 ≤ c α δ := fun α δ => c1_nonneg (S := W) α δ
  have hN2 : 0 ≤ N2 := by unfold N2 countN2; positivity
  have hND : 0 ≤ countND RW := by unfold countND; positivity
  have t1 : 0 ≤ c (1 / 2) (δu / 2 ^ 3) * N2 * Θ := by have := hc (1 / 2) (δu / 2 ^ 3); positivity
  have t2 : 0 ≤ c (1 / 2) (δD' / 4) * N2 * (c (1 / 4) δD' * (W.L : ℝ) ^ 2 * N2 * Cinv *
      (c (1 / 4) (δ₀' / 2 ^ 18 / 2) * (W.L : ℝ) ^ (1 : ℤ).natAbs * N2 * Clf *
        (c (1 / 4) (δ₀' / 2 ^ 18) * (W.L : ℝ) ^ (0 : ℤ).natAbs * N2 * XO * Clf))) := by
    have := hc (1 / 2) (δD' / 4); have := hc (1 / 4) δD'; have := hc (1 / 4) (δ₀' / 2 ^ 18 / 2)
    have := hc (1 / 4) (δ₀' / 2 ^ 18); positivity
  have t3 : 0 ≤ countND RW * Ĉ * (4 * c (1 / 2) (2 * (δD' / 2 ^ 4 / 4 / 2 / 2))) := by
    have := hc (1 / 2) (2 * (δD' / 2 ^ 4 / 4 / 2 / 2)); positivity
  have t4 : 0 ≤ c (1 / 2) (δ3 / 2 / 2) * N2 * (c (1 / 4) δ3 * (W.L : ℝ) ^ (0 : ℤ).natAbs * N2 * Ĉ * CinvU) := by
    have := hc (1 / 2) (δ3 / 2 / 2); have := hc (1 / 4) δ3; positivity
  have t5 : 0 ≤ 2 * (c (1 / 4) (δ3 / 2 / 2) * (W.L : ℝ) ^ (0 : ℤ).natAbs * N2 * (c (1 / 4) δ3 *
      (W.L : ℝ) ^ (0 : ℤ).natAbs * N2 * Ĉ * CinvU)) := by
    have := hc (1 / 4) (δ3 / 2 / 2); have := hc (1 / 4) δ3; positivity
  exact five_le hγ t1 t2 t3 t4 t5 hY

end WalkFamilies
end CoreLean

end
