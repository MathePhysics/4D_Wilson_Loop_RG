module

public import CoreLean.UnitFormDomains
public import CoreLean.MW4c2c
public import CoreLean.US15f4
public import CoreLean.US15f5
public import CoreLean.US15f6
public import CoreLean.US15f7a

@[expose] public section

/-! # `lem:unit-second-entry` (core l. 10780) on a wide Dirichlet domain `Ω_D`: the proof

`unit_second_entry_T' : UnitSecondEntryStatementT' G hG` (see `US15f6` for the choice of the numbers), in three
declarations: the choice of the constants before `m_M`, those after `m_M` (`use_after_mM`), and the proof on one
walk sequence (`use_perS_final`, which instantiates `use_seq`); the statements of the lemmata enter through their
bodies (`US15f7a`).
* `idx11`, `idx9`, `idx24`: the indices of a sum of thresholds.
* `deltaI_le`, `use_num_W`, `useY_nonneg`: the rates `δ_I` and the numbers on the walk sequence.
* `use_perS_final`, `use_after_mM`, `unit_second_entry_T'`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  SequenceOperators CompressedInverse RetainedUnit ConcretePairing MultiscaleAverages RetainedGauge SmallFieldBlocks
  PairConcrete SmallFieldDecay

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
lemma idx11 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 M : ℕ} (h : a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 ≤ M) :
    a1 ≤ M ∧ a2 ≤ M ∧ a3 ≤ M ∧ a4 ≤ M ∧ a5 ≤ M ∧ a6 ≤ M ∧ a7 ≤ M ∧ a8 ≤ M ∧ a9 ≤ M ∧ a10 ≤ M ∧ a11 ≤ M :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

omit [NeZero N] in
lemma idx9 {a1 a2 a3 a4 a5 a6 a7 a8 a9 M : ℕ} (h : a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 ≤ M) :
    a1 ≤ M ∧ a2 ≤ M ∧ a3 ≤ M ∧ a4 ≤ M ∧ a5 ≤ M ∧ a6 ≤ M ∧ a7 ≤ M ∧ a8 ≤ M ∧ a9 ≤ M :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

omit [NeZero N] in
lemma idx24 {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 M : ℕ}
    (h : a1 + a2 + a3 + a4 + a5 + a6 + a7 + a8 + a9 + a10 + a11 + a12 + a13 + a14 + a15 + a16 + a17 + a18 + a19 +
      a20 + a21 + a22 + a23 + a24 ≤ M) :
    a1 ≤ M ∧ a2 ≤ M ∧ a3 ≤ M ∧ a4 ≤ M ∧ a5 ≤ M ∧ a6 ≤ M ∧ a7 ≤ M ∧ a8 ≤ M ∧ a9 ≤ M ∧ a10 ≤ M ∧ a11 ≤ M ∧
      a12 ≤ M ∧ a13 ≤ M ∧ a14 ≤ M ∧ a15 ≤ M ∧ a16 ≤ M ∧ a17 ≤ M ∧ a18 ≤ M ∧ a19 ≤ M ∧ a20 ≤ M ∧ a21 ≤ M ∧
      a22 ≤ M ∧ a23 ≤ M ∧ a24 ≤ M :=
  ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega⟩

omit [NeZero N] in
/-- **The rates `δ_I`.** -/
lemma deltaI_le {δu θU δD θΓ : ℝ} (hδu : 0 < δu) (hθU : 0 < θU) (hu1 : δu ≤ δD / 2 ^ 6) (hD8 : δD ≤ θΓ / 8) :
    min δu θU / 2 ^ 24 ≤ δu / 16 ∧
    min δu θU / 2 ^ 24 ≤ min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2 ∧
    min δu θU / 2 ^ 24 ≤ min (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8) / 2 / 2 / 2 := by
  have h1 := min_le_left δu θU
  have h2 := min_le_right δu θU
  have hm : min δu θU / 2 ^ 24 * 2 ^ 11 ≤ min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) :=
    le_min (by linarith only [h1, hu1, hD8, hδu]) (by linarith only [h1, hδu])
  have hm3 : min δu θU / 2 ^ 24 * 8 ≤ min (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8) :=
    le_min (by linarith only [hm]) (by linarith only [h2, hθU])
  have hM0 : 0 ≤ min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) :=
    le_trans (by have := lt_min hδu hθU; positivity) hm
  exact ⟨by linarith only [h1, hδu], by linarith only [hm, hM0], by linarith only [hm3]⟩

omit [NeZero N] in
/-- **The numbers on the walk sequence** from those on `R₀` (the constants depend on `L` only). -/
lemma use_num_W {W R₀ : SeqDom} (h : W.L = R₀.L) (N RW : ℕ)
    {δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF Cq K BTc BUc θU CinvU γ Θ XO XO' Ĉ : ℝ}
    (hΘ : Θ = useΘ R₀ N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF)
    (hXO : XO = useXO R₀ RW δu Θ (2 * Bw)) (hXO' : XO' = useXO R₀ RW δu Θ BF)
    (hĈ : Ĉ = useĈ R₀ N RW θΓ Cinv Clf δu XO XO' BF Cq K BTc BUc)
    (hY : γ * useY R₀ RW θΓ Cinv Clf δu Θ XO Ĉ θU CinvU ≤ 1 / 2) :
    γ * useY W RW θΓ Cinv Clf δu (useΘ W N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF)
      (useXO W RW δu (useΘ W N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF) (2 * Bw))
      (useĈ W N RW θΓ Cinv Clf δu (useXO W RW δu (useΘ W N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF)
        (2 * Bw)) (useXO W RW δu (useΘ W N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF) BF) BF Cq K BTc
        BUc) θU CinvU ≤ 1 / 2 ∧
    useXO W RW δu (useΘ W N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF) (2 * Bw) +
      useXO W RW δu (useΘ W N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF) BF + 2 * Bw + BF +
      useĈ W N RW θΓ Cinv Clf δu (useXO W RW δu (useΘ W N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF)
        (2 * Bw)) (useXO W RW δu (useΘ W N RW δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ BD BL Bt BPP BC BF) BF) BF Cq K BTc
        BUc ≤ XO + XO' + 2 * Bw + BF + Ĉ := by
  rw [useΘ_congr h, ← hΘ, useXO_congr h, useXO_congr h, ← hXO, ← hXO', useĈ_congr h, ← hĈ, useY_congr h]
  exact ⟨hY, le_rfl⟩

omit [NeZero N] in
lemma useY_nonneg (W : SeqDom) (RW : ℕ) {θΓ Cinv Clf δu Θ XO Ĉ θU CinvU : ℝ} (hCinv : 0 ≤ Cinv) (hClf : 0 ≤ Clf)
    (hΘ : 0 ≤ Θ) (hXO : 0 ≤ XO) (hĈ : 0 ≤ Ĉ) (hCinvU : 0 ≤ CinvU) :
    0 ≤ useY W RW θΓ Cinv Clf δu Θ XO Ĉ θU CinvU := by
  unfold useY
  simp only [Summation.ContSeq.c1, countN2, countND]
  positivity

open Classical in
/-- **`lem:unit-second-entry` on one sequence**: the proof of `unit_second_entry_T'` on one walk sequence, from
the statements of its lemmata at their constants. -/
theorem use_perS_final {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) (β : ℝ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (CinvU θU γr : ℝ) (hCinvU : 0 ≤ CinvU) (hθU : 0 < θU) (hγr : 0 < γr) (hL0 : (0 : ℝ) < R₀.L)
    (hRW : 2 ≤ 200 * R₀.L) (hN2R : 0 ≤ countN2 R₀.L (200 * R₀.L))
    {m₁ e₁ mw₁ : ℕ} {aw₁ cw₁ Bsf Bw δsf : ℝ} (hBw : 0 ≤ Bw) (hWS : WSBody hG R₀ β 2 two_le_two_nat m₁ e₁ mw₁ aw₁ cw₁ Bsf Bw δsf)
    {m₂ e₂ mw₂ : ℕ} {aw₂ cv δL : ℝ}
    (hLW : ∀ mM : ℕ, ∃ Kθ Kπ Cπ : ℝ, 0 ≤ Kθ ∧ 0 ≤ Kπ ∧ 0 ≤ Cπ ∧
      LWBody hG R₀ β (200 * R₀.L) hRW m₂ e₂ mw₂ aw₂ cv δL mM Kθ Kπ Cπ)
    {δ₁ : ℝ} {m₃ e₃ mw₃ : ℕ} {Mst₃ cL cwL Clf : ℝ} (hClf : 0 ≤ Clf)
    (hLU : ∀ mM : ℕ, ∃ Cu : ℝ, Clf ≤ Cu ∧ LUBody hG R₀ β δ₁ m₃ e₃ mw₃ Mst₃ cL cwL Clf mM Cu)
    {m₄ : ℕ} {a₄ : ℝ} (hFW : FWBody hG R₀.L m₄ a₄)
    {cC2 KC2 : ℝ} (hKC2 : 0 ≤ KC2) (hC2 : C2Body hG (hS R₀) cC2 KC2)
    {cq : ℝ} (hQG : QGBody hG (hS R₀) cq)
    {a₅ : ℝ} (hQ5 : Q5Body hG R₀.L a₅)
    {m₆ e₆ mw₆ : ℕ} {awV cV δv : ℝ}
    (hVW : ∀ mM : ℕ, ∃ Cvx : ℝ, 0 ≤ Cvx ∧ VWBody hG R₀ β (200 * R₀.L) hRW m₆ e₆ mw₆ awV cV δv mM Cvx)
    {m₇ e₇ mw₇ : ℕ} {aws cs Bw0 Bw'' Cw δS : ℝ} (hBw'' : 0 ≤ Bw'')
    (hSWE : SWEBody hG R₀ β m₇ e₇ mw₇ aws cs Bw0 Bw'' Cw δS)
    {m₈ e₈ mw₈ : ℕ} {awP cP CP δP : ℝ} (hPW : PWBody hG R₀ β (200 * R₀.L) hRW m₈ e₈ mw₈ awP cP CP δP)
    {m₉ e₉ mw₉ : ℕ} {awD cD δd : ℝ}
    (hDW : ∀ mM : ℕ, ∃ CG : ℝ, DWBody hG R₀ β (200 * R₀.L) hRW m₉ e₉ mw₉ awD cD δd mM CG)
    {m₁₀ e₁₀ mw₁₀ : ℕ} {awU : ℝ} (hVU : VUBody hG R₀ m₁₀ e₁₀ mw₁₀ awU)
    {m₁₁ mw₁₁ : ℕ} {awg : ℝ} (hgoodS : GCBody hG (hS R₀) R₀.L m₁₁ mw₁₁ awg)
    {cU CbU : ℝ} (hCbU : 0 ≤ CbU) (hFU : CUBody hG (hS R₀) cU CbU)
    {cT CbT : ℝ} (hCbT : 0 ≤ CbT) (hFT : CTBody hG (hS R₀) cT CbT)
    {cJ Cq K : ℝ} (hCq : 0 ≤ Cq) (hK : 0 ≤ K) (hJU : JUBody hG (hS R₀) cJ Cq K)
    {cc₀ : ℝ} (hc1 : cc₀ ≤ cw₁) (hc2 : cc₀ ≤ cv) (hc3 : cc₀ ≤ cL) (hcV₀ : cc₀ ≤ cV) (hcs₀ : cc₀ ≤ cs)
    (hcP₀ : cc₀ ≤ cP) (hcD₀ : cc₀ ≤ cD) (h864 : 864 * (R₀.L : ℝ) ^ 6 * cc₀ ≤ 1)
    (h486 : 486 * (R₀.L : ℝ) ^ 6 * cc₀ ≤ a₄)
    {aw₀ : ℝ} (ha1 : aw₀ ≤ aw₁) (ha2 : aw₀ ≤ aw₂) (ha5 : aw₀ ≤ a₅) (haV : aw₀ ≤ awV) (has : aw₀ ≤ aws)
    (haP : aw₀ ≤ awP) (haD : aw₀ ≤ awD) (haU : aw₀ ≤ awU) (hag : aw₀ ≤ awg)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {m₅ e₅ mw₅ : ℕ} {Mst₅ cEB γb θΓ Cent : ℝ} (hγb : 0 < γb) (hδ₀1 : δ₀ ≤ 1)
    (hθΓ : 0 < θΓ) (hCent : 0 < Cent) (hB : BIWBody hG R₀ β cc₀ aw₀ δ₀ m₅ e₅ mw₅ Mst₅ cEB γb θΓ Cent)
    {cE₀ : ℝ} (hcE1 : cE₀ ≤ cEB) (hcE2 : cE₀ ≤ cC2) (hcE3 : cE₀ ≤ cq)
    {cG₀ : ℝ} (hcGT : cG₀ ≤ cT) (hcGU : cG₀ ≤ cU) (hcGJ : cG₀ ≤ cJ)
    (hδQ : δ₀ ≤ δ₁) (hδL' : δ₀ ≤ δL) (hδG : δ₀ / 4 ≤ δsf / 2 ^ 17) (hθδ : θΓ ≤ 2 * δ₀)
    {δD : ℝ} (hδDdef : δD = min (θΓ / 8) (δ₀ / 2 ^ 18 / 4))
    {δu : ℝ} (hδu : 0 < δu) (hu1 : δu ≤ δD / 2 ^ 6) (hu2 : δu ≤ δ₀ / 8) (hu3 : δu ≤ δL / 2 ^ 16)
    (hu4 : δu ≤ δ₁ / 8) (hu5 : δu ≤ δv / 2 ^ 9 / 2) (hu6 : δu ≤ δS / 2 / 32) (hu7 : δu ≤ δP / 2 ^ 6 / 32)
    (hu8 : δu ≤ δd / 2 ^ 10 / 2)
    {CY : ℝ} (hCYdef : CY = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 8) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 4) *
      R₀.L * countN2 R₀.L (200 * R₀.L) ^ 2 * Clf ^ 2 * (2 * Bw))
    {K1 : ℝ} (hK1 : 0 ≤ K1) (hK1def : K1 = 4 * (R₀.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N *
      ((R₀.L : ℝ) ^ 7 * (countND (200 * R₀.L) * CY))))
    {A : ℝ} (hA : 0 ≤ A) (hAdef : A = (R₀.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 R₀.L (200 * R₀.L) *
      (8 * (R₀.toContSeq).c1 (1 / 4) θΓ * (R₀.L : ℝ) ^ (2 : ℤ).natAbs * countN2 R₀.L (200 * R₀.L) * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (R₀.L : ℝ) ^ 2) * (Cpu R₀.L * (R₀.L : ℝ) ^ 2) * R₀.L))
    {n0 nΓ nD n38 nM3 nM5 nBs nBp nCw nu nD' n0' n3 : ℕ}
    (hn0 : ∀ S : SeqDom, S.L = R₀.L → n0 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (δ₀))
    (hnΓ : ∀ S : SeqDom, S.L = R₀.L → nΓ ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (θΓ))
    (hnD : ∀ S : SeqDom, S.L = R₀.L → nD ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (δD))
    (hn38 : ∀ S : SeqDom, S.L = R₀.L → n38 ≤ S.mM → ((R₀.toContSeq).r1 (3 / 8) (dsf0 R₀)) ≤ (S.L : ℝ) ^ S.mM)
    (hnM3 : ∀ S : SeqDom, S.L = R₀.L → nM3 ≤ S.mM → (Mst₃) ≤ (S.L : ℝ) ^ S.mM)
    (hnM5 : ∀ S : SeqDom, S.L = R₀.L → nM5 ≤ S.mM → (Mst₅) ≤ (S.L : ℝ) ^ S.mM)
    (hnBs : ∀ S : SeqDom, S.L = R₀.L → nBs ≤ S.mM → (16 * K1 / (δ₀ * γb)) ≤ (S.L : ℝ) ^ S.mM)
    (hnBp : ∀ S : SeqDom, S.L = R₀.L → nBp ≤ S.mM → (36 * A / δ₀) ≤ (S.L : ℝ) ^ S.mM)
    (hnCw : ∀ S : SeqDom, S.L = R₀.L → nCw ≤ S.mM → (2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (R₀.L : ℝ) + 3) ^ 4) * Cw) ≤ (S.L : ℝ) ^ S.mM)
    (hnu : ∀ S : SeqDom, S.L = R₀.L → nu ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (32 * δu))
    (hnD' : ∀ S : SeqDom, S.L = R₀.L → nD' ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4)))
    (hn0' : ∀ S : SeqDom, S.L = R₀.L → n0' ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (2 ^ 14 * δu))
    (hn3 : ∀ S : SeqDom, S.L = R₀.L → n3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (min (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8)))
    (ccube cE cGam cGam' aw : ℝ) (hcc : ccube ≤ cc₀) (hcE : cE ≤ cE₀) (hcGam : cGam ≤ cG₀) (haw : aw ≤ aw₀)
    (mM : ℕ)
    {Kθ Kπ Cπ : ℝ} (hKθ : 0 ≤ Kθ) (hKπ : 0 ≤ Kπ) (hCπ : 0 ≤ Cπ)
    (hLWS : LWBody hG R₀ β (200 * R₀.L) hRW m₂ e₂ mw₂ aw₂ cv δL mM Kθ Kπ Cπ)
    {Cu : ℝ} (hLUS : LUBody hG R₀ β δ₁ m₃ e₃ mw₃ Mst₃ cL cwL Clf mM Cu)
    {Cvx : ℝ} (hCvx : 0 ≤ Cvx) (hVWS : VWBody hG R₀ β (200 * R₀.L) hRW m₆ e₆ mw₆ awV cV δv mM Cvx)
    {CG : ℝ} (hDWS : DWBody hG R₀ β (200 * R₀.L) hRW m₉ e₉ mw₉ awD cD δd mM CG)
    {Cinv : ℝ} (hCinvdef : Cinv = 8 * Cent * (1 + (R₀.toContSeq).c1 (1 / 4) (θΓ / 4)))
    {X : ℝ} (hXdef : X = (R₀.toContSeq).c1 (1 / 2) (δD / 4) * countN2 R₀.L (200 * R₀.L) * ((R₀.toContSeq).c1 (1 / 4) δD * (R₀.L : ℝ) ^ 2 * countN2 R₀.L (200 * R₀.L) * Cinv * ((R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * R₀.L * countN2 R₀.L (200 * R₀.L) ^ 2 * Clf ^ 2)))
    {Y0 : ℝ} (hY0def : Y0 = (R₀.toContSeq).c1 (1 / 2) (δL / 2 ^ 17) * countN2 R₀.L (200 * R₀.L) * Kθ)
    {δT : ℝ} (hδTdef : δT = min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4)
    {BC : ℝ} (hBCdef : BC = Real.exp (32 * δu * (4 * R₀.L * (1 + (R₀.L : ℝ) ^ 2))) * ((2 + 8 * (6 * Cpu R₀.L * (R₀.L : ℝ) ^ 5 / (R₀.L : ℝ) ^ mM)) * ((R₀.L : ℝ) ^ 2 + 2 ^ 12)))
    {BTc : ℝ} (hBTcdef : BTc = Real.exp (δT / 4 * (12 * (R₀.L : ℝ) ^ 2)) * (N * (1 + 16 * Lr (hS R₀) ^ 3 * CbT)))
    {BUc : ℝ} (hBUcdef : BUc = Real.exp (δT / 4 * (12 * (R₀.L : ℝ) ^ 2)) * (1 + 2 * Lr (hS R₀) ^ 3 * CbU))
    {Θ : ℝ} (hΘdef : Θ = useΘ R₀ N (200 * R₀.L) δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ Clf Cvx (2 * Bw'') (max CP 0) BC (max CG 0))
    {XO : ℝ} (hXOdef : XO = useXO R₀ (200 * R₀.L) δu Θ (2 * Bw))
    {XO' : ℝ} (hXO'def : XO' = useXO R₀ (200 * R₀.L) δu Θ (max CG 0))
    {Ĉ : ℝ} (hĈdef : Ĉ = useĈ R₀ N (200 * R₀.L) θΓ Cinv Clf δu XO XO' (max CG 0) Cq K BTc BUc)
    {Yv : ℝ} (hYvdef : Yv = useY R₀ (200 * R₀.L) θΓ Cinv Clf δu Θ XO Ĉ θU CinvU)
    (hY0 : 0 ≤ Y0) (hXK : 0 ≤ X * Kπ) (hBC : 0 ≤ BC) (hBTc : 0 ≤ BTc) (hBUc : 0 ≤ BUc) (hBPP : 0 ≤ max CP 0)
    (hBF : 0 ≤ max CG 0) (hBt : 0 ≤ 2 * Bw'') (hYv : 0 ≤ Yv) (hDen : 0 < 1 + 2 * Y0 + 2 * (X * Kπ) + 2 * Yv)
    (γ : ℝ) (hγ : 0 < γ) (hγU : γ ≤ 1 / (1 + 2 * Y0 + 2 * (X * Kπ) + 2 * Yv)) :
    let RX := 50 * R₀.L
    let RW := 200 * R₀.L
    let δI := min δu θU / 2 ^ 24
    ∀ {rM : ℝ} (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R →
    ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
    (walkSeq S n mw' hmw hC).mM = mM →
    ∀ (hM : 12 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM)
      (hR : 12 * (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R) {e m' : ℕ}
      (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw' hmw hC).mM),
      WalkSetting R₀ (m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇ + m₈ + m₉ + m₁₀ + m₁₁)
        (e₁ + e₂ + e₃ + e₅ + e₆ + e₇ + e₈ + e₉ + e₁₀)
        (mw₁ + mw₂ + mw₃ + mw₅ + mw₆ + mw₇ + mw₈ + mw₉ + mw₁₀ + mw₁₁ + 3 + n0 + nΓ + nD + n38 + nM3 + nM5 + nBs +
          nBp + nCw + nu + nD' + n0' + n3) 0 (walkSeq S n mw' hmw hC) e m' →
      27 * ((20 + 2 * RW) * (walkSeq S n mw' hmw hC).L) ≤ (walkSeq S n mw' hmw hC).R →
    ∀ {ΩD : Set (Tor (ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw' hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
    ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
    USEAt mw' hmw hC hG hD hme heM RW RX hRW (by show 50 * R₀.L ≤ 200 * R₀.L; omega)
    ccube cE cGam cGam' γ β aw rM γr CinvU θU (XO + XO' + 2 * Bw + max CG 0 + Ĉ) δI Sb γb := by
  intro RX RW δI rM S n hSL hnk hR12 mw' hmw hC hmM hM hR e m' hme heM hWSet hsep ΩD hD hWD Sb hSb
  -- the walk sequence
  obtain ⟨hTL, hT10, he, hm, he₀, hmwT, hRe, hnn, hRM, -⟩ := hWSet
  obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10, j11⟩ := idx11 hm
  obtain ⟨k1, k2, k3, k5, k6, k7, k8, k9, k10⟩ := idx9 he₀
  obtain ⟨i1, i2, i3, i5, i6, i7, i8, i9, i10, i11, i3c, in0, inΓ, inD, in38, inM3, inM5, inBs, inBp, inCw, inu, inD',
    in0', in3⟩ := idx24 hmwT
  have hSh : hS S = hS R₀ := by
    show (S.L - 1) / 2 = (R₀.L - 1) / 2
    rw [hSL]
  have hTSh : hS (walkSeq S n mw' hmw hC) = hS R₀ := by
    show ((walkSeq S n mw' hmw hC).L - 1) / 2 = (R₀.L - 1) / 2
    rw [hTL]
  have hLS : ((walkSeq S n mw' hmw hC).L : ℝ) = R₀.L := by exact_mod_cast hTL
  have hSLr : (S.L : ℝ) = R₀.L := by exact_mod_cast hSL
  have hL1S : (1 : ℝ) ≤ (walkSeq S n mw' hmw hC).L := by exact_mod_cast (walkSeq S n mw' hmw hC).Lpos
  have hXRM : ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) :=
    le_trans (le_mul_of_one_le_left (by positivity) (by linarith only [hL1S])) hRM
  have h28T : 28 ≤ (walkSeq S n mw' hmw hC).L := hTL ▸ h28
  have hLT : 10 < (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mT :=
    ten_lt_of hT10 (Nat.one_le_pow _ _ (walkSeq S n mw' hmw hC).Lpos)
  have hM3 : 3 ≤ (walkSeq S n mw' hmw hC).mM := i3c
  have hRM64 : 64 * ((walkSeq S n mw' hmw hC).L : ℝ) ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    have h12 : (12 : ℝ) ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM := by exact_mod_cast hM
    have hL0' : (0 : ℝ) ≤ (walkSeq S n mw' hmw hC).L := by positivity
    have h1 : 21 * ((walkSeq S n mw' hmw hC).L : ℝ) * 12 ≤
        21 * ((walkSeq S n mw' hmw hC).L : ℝ) * ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM :=
      mul_le_mul_of_nonneg_left h12 (by positivity)
    linarith only [h1, hRM, hL0']
  have hsep2 : 27 * ((20 + 2 * 2) * (walkSeq S n mw' hmw hC).L) ≤ (walkSeq S n mw' hmw hC).R :=
    le_trans (Nat.mul_le_mul_left 27 (Nat.mul_le_mul_right _ (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hRW) 20)))
      hsep
  have hR21 : 21 * (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R := by
    have : 21 ≤ 27 * (20 + 2 * RW) := le_trans (by norm_num : 21 ≤ 27 * 20) (Nat.mul_le_mul_left 27 (Nat.le_add_right 20 _))
    calc 21 * (walkSeq S n mw' hmw hC).L ≤ (27 * (20 + 2 * RW)) * (walkSeq S n mw' hmw hC).L :=
          Nat.mul_le_mul_right _ this
      _ = 27 * ((20 + 2 * RW) * (walkSeq S n mw' hmw hC).L) := by ring
      _ ≤ _ := hsep
  have h120 : 120 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mT :=
    le_trans (Nat.mul_le_mul_left 10 hM) hT10.le
  have h16 : (16 : ℝ) ≤ ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT := by
    have h : (120 : ℝ) ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mT := by exact_mod_cast h120
    show (16 : ℝ) ≤ 2 * ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mT
    linarith only [h]
  have hMw : ∀ {k : ℕ} {x : ℝ}, (∀ S : SeqDom, S.L = R₀.L → k ≤ S.mM → x ≤ (S.L : ℝ) ^ S.mM) →
      k ≤ (walkSeq S n mw' hmw hC).mM → x ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM :=
    fun h hk => h _ hTL hk
  have hMst3 : Mst₃ ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM := hMw hnM3 inM3
  have hMst5 : Mst₅ ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM := hMw hnM5 inM5
  have hr38 : (walkSeq S n mw' hmw hC).toContSeq.r1 (3 / 8) (dsf0 (walkSeq S n mw' hmw hC)) ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    rw [r1_congrL hTL, dsf0_congr hTL]
    exact (hMw hn38 in38).trans hXRM
  have hL0S : LargeFor (S := walkSeq S n mw' hmw hC) δ₀ := hn0 _ hTL in0 hRM
  have hLΓ : LargeFor (S := walkSeq S n mw' hmw hC) θΓ := hnΓ _ hTL inΓ hRM
  have hLD : LargeFor (S := walkSeq S n mw' hmw hC) δD := hnD _ hTL inD hRM
  obtain ⟨hr1, hr2, hlog, hBr4, hBr8, hBlog, hpar⟩ := mw_large hδDdef hL0S hLD
  -- the conditions linear in `γ`
  have hγK : γ * (1 + 2 * Y0 + 2 * (X * Kπ) + 2 * Yv) ≤ 1 := by
    rw [le_div_iff₀ hDen] at hγU
    linarith only [hγU]
  have hγ0 : 0 ≤ γ * Yv := mul_nonneg hγ.le hYv
  have hγ1' : 0 ≤ γ * Y0 := mul_nonneg hγ.le hY0
  have hγ2 : 0 ≤ γ * (X * Kπ) := mul_nonneg hγ.le hXK
  have eγ : γ * (1 + 2 * Y0 + 2 * (X * Kπ) + 2 * Yv) = γ + 2 * (γ * Y0) + 2 * (γ * (X * Kπ)) + 2 * (γ * Yv) := by
    ring
  have hγ1 : γ ≤ 1 := by linarith only [hγK, eγ, hγ0, hγ1', hγ2]
  have hγYv : γ * Yv ≤ 1 / 2 := by linarith only [hγK, eγ, hγ0, hγ1', hγ2, hγ]
  have hγK' : γ * (1 + 2 * Y0 + 2 * (X * Kπ)) ≤ 1 := by
    have e2 : γ * (1 + 2 * Y0 + 2 * (X * Kπ)) = γ + 2 * (γ * Y0) + 2 * (γ * (X * Kπ)) := by ring
    linarith only [hγK, eγ, hγ0, e2]
  have hθγ : (R₀.toContSeq).c1 (1 / 2) (δL / 2 ^ 17) * countN2 R₀.L (200 * R₀.L) * (Kθ * γ) ≤ 1 / 2 := by
    have e1 : (R₀.toContSeq).c1 (1 / 2) (δL / 2 ^ 17) * countN2 R₀.L (200 * R₀.L) * (Kθ * γ) = γ * Y0 := by
      rw [hY0def]; ring
    rw [e1]
    have e2 : γ * (1 + 2 * Y0 + 2 * (X * Kπ)) = γ + 2 * (γ * Y0) + 2 * (γ * (X * Kπ)) := by ring
    linarith only [hγK', e2, hγ2, hγ]
  -- the inputs of `lem:minimiser-walks` on the sequence
  obtain ⟨-, -, -, bG, hGf, hGx⟩ :=
    hWS _ hTL hM hR hme heM hT10 he j1 k1 i1 hRe hnn hRM hsep2 hD
  obtain ⟨⟨bR, hRf, hRx⟩, ⟨bP, hPf, hPx⟩, ⟨bPd, hPdf, hPdx⟩,
    ⟨bW, hWl, hWf, hWx⟩, -⟩ :=
    hLWS γ hγ hθγ _ hTL hmM hM hR hme heM hT10 he j2 k2 i2 hRe hnn hRM hsep hD
  obtain ⟨-, hii, -⟩ := hLUS _ hmM hM hR hme heM
    ⟨hTL, hT10, he, j3, k3, i3, hRe, hnn, hRM, hMst3⟩ h16 RW hD (isWide_oldSeq (S := S) n Fact.out)
  obtain ⟨⟨bD, hDf, hDx⟩, -, -, ⟨bQ, hQf, hxQ⟩, -, ⟨bQs, hQsf, hxQs⟩⟩ := hii (walkZ hD RW) (fun _ => rfl)
  have hRX : 32 * (walkSeq S n mw' hmw hC).L ≤ RX := by show 32 * _ ≤ 50 * R₀.L; omega
  have hRXW : RX ≤ RW := by show 50 * R₀.L ≤ 200 * R₀.L; omega
  have hBS := hB _ hM hR hme heM ⟨hTL, hT10, he, j5, k5, i5, hRe, hnn, hRM, hMst5⟩ RX RW hRX hRXW
    hsep hD
  have hFrame : vwFrameHyp hD G cc₀ := vw_frame hD (by rw [hLS]; exact h864) (by rw [hLS]; exact h486)
    (hFW _ hTL hM hR hme heM he j4 hRe hT10 hRM hr38 hD)
  have hFr : FrameProviderD G hD cc₀ := frameD_of_vw hFrame
  have hMwBs : 16 * K1 / (δ₀ * γb) ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM :=
    hMw hnBs inBs
  have hMwBp : 36 * A / δ₀ ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM := hMw hnBp inBp
  have hBs := mw_bs (N := N) R₀ hTL RW hδ₀ hγb hCYdef hK1 hK1def hMwBs
  have hBp := mw_bp (N := N) R₀ hTL RW hδ₀ hCYdef hA hAdef hMwBp
  have hsmall := mw_small R₀ hTL RW hδDdef hXdef hγK' hY0 hγ (Cinv := Cinv) (Clf := Clf) (Kπ := Kπ)
  -- the other families on the sequence
  obtain ⟨-, -, ⟨bL, hLf, hLx⟩, -⟩ :=
    hVWS γ hγ _ hTL hmM hM hR hme heM hT10 he j6 k6 i6 hRe hnn hRM hsep hD
  have hCwS : 2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * ((walkSeq S n mw' hmw hC).L : ℝ) + 3) ^ 4) * Cw ≤
      ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM := by
    have h := hMw hnCw inCw
    rw [hLS] at h ⊢
    exact h
  obtain ⟨-, hSWEii⟩ := hSWE _ hTL hM hR hme heM hT10 he j7 k7 i7 hRe hnn hRM hCwS RW hD
  choose ω3 hω3 hT3 using hSWEii
  obtain ⟨⟨bPP, hPPf, hPPx⟩, -⟩ :=
    hPW _ hTL hM hR hme heM hT10 he j8 k8 i8 hRe hnn hRM hsep hD
  obtain ⟨bGW, hGWl, hGWf, hGWx⟩ :=
    hDWS _ hTL hmM hM hR hme heM hT10 he j9 k9 i9 hRe hnn hRM hsep hD
  have hRM3 : 8 * ((walkSeq S n mw' hmw hC).L : ℝ) ^ 3 ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    have hL2 : ((walkSeq S n mw' hmw hC).L : ℝ) ^ 2 ≤ ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM :=
      pow_le_pow_right₀ hL1S (le_trans (by norm_num) hM3)
    have hL0S : (0 : ℝ) ≤ (walkSeq S n mw' hmw hC).L := by positivity
    have h1 := mul_le_mul_of_nonneg_left hL2 hL0S
    have e : ((walkSeq S n mw' hmw hC).L : ℝ) ^ 3 = ((walkSeq S n mw' hmw hC).L : ℝ) *
        ((walkSeq S n mw' hmw hC).L : ℝ) ^ 2 := by ring
    have h2 : (0 : ℝ) ≤ ((walkSeq S n mw' hmw hC).L : ℝ) * ((walkSeq S n mw' hmw hC).L : ℝ) ^
        (walkSeq S n mw' hmw hC).mM := by positivity
    rw [e]
    linarith only [h1, hRM, h2]
  have hCf := C_family hD hM3 hLT hRM3 RW hβ0.le hβ1.le γ (δ := 32 * δu) (by positivity) hFrame (walkZ hD RW)
    (fun _ => rfl)
  have hCf' := hCf.mono_const (B' := BC) (le_of_eq (by rw [hBCdef, hLS, hmM, hTL]))
  -- the one-cube families and the unit maps on `𝔔_{ΓX}`
  have hRW0 : RW ≠ 0 := by show 200 * R₀.L ≠ 0; omega
  have hRWX : RW ≠ RX := by show 200 * R₀.L ≠ 50 * R₀.L; omega
  have h𝔔s : ∀ {c : ℝ}, cGam ≤ c → ∀ q,
      QGamXT (hM := hM) (hR := hR) (N := N) G ccube cE RX cGam RW n cGam' γ β q 0 ⊆ QSmall G c 9 q :=
    fun hc q _ hΦ => qSmall_mono_c hc (qGam_zero_sub G ccube cE RX cGam q (qGam'_sub hRW0 hRWX q 0
      (qGamXT_sub_qGam' q 0 hΦ)))
  have hRMT : 2 * ((walkSeq S n mw' hmw hC).L : ℝ) ≤
      (((walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM : ℕ) : ℝ) := by
    have h1 : ((walkSeq S n mw' hmw hC).L : ℝ) * 1 ≤
        ((walkSeq S n mw' hmw hC).L : ℝ) * ((walkSeq S n mw' hmw hC).L : ℝ) ^ (walkSeq S n mw' hmw hC).mM :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ hL1S) (by positivity)
    linarith only [h1, hRM, hL1S]
  have hRM1 : (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R * (walkSeq S n mw' hmw hC).L ^
      (walkSeq S n mw' hmw hC).mM := L_le_RM hR
  have hRL : 16 * (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R :=
    le_trans (Nat.mul_le_mul_right _ (by norm_num)) hR21
  have hR2 : 2 * S.L ≤ (walkSeq S n mw' hmw hC).R := by
    have : (walkSeq S n mw' hmw hC).L = S.L := rfl
    omega
  have hR3 : 3 ≤ S.R := by have := S.three_le_L; omega
  have hR4 : 4 ≤ S.R := by have := S.three_le_L; omega
  have hML : S.L ^ 3 ≤ S.L ^ mw' := Nat.pow_le_pow_right S.Lpos (by
    have : (walkSeq S n mw' hmw hC).mM = mw' := rfl
    omega)
  let ω1 : DCube hD → RWalk hD RW := fun q => walk1 hD RW q.1 q.2 0 (Nat.zero_le _)
  have hω1 : ∀ q, (ω1 q).cubes = [(q.1, 0)] := fun q => rfl
  have hFT' := hFT S hSh hnk mw' hmw hC hD hnn hR2 hRMT hML hR3 hRL hRM1 _ (h𝔔s (hcGam.trans hcGT)) ω1 hω1
    (δ := min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4) (by positivity)
  have hFU' := hFU S hSh hnk mw' hmw hC hD hnn hR2 hRMT hML hR3 hRL hRM1 _ (h𝔔s (hcGam.trans hcGU)) ω1 hω1
    (δ := min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4) (by positivity)
  have hJ := hJU S hSh hnk mw' hmw hC hD hnn hR2 hRMT hML hR4 (RW := RW) _ (h𝔔s (hcGam.trans hcGJ))
  have eBT : Real.exp (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 * (12 * (S.L : ℝ) ^ 2)) *
      (N * (1 + 16 * Lr (hS R₀) ^ 3 * CbT)) = BTc := by rw [hBTcdef, hδTdef, hSLr]
  have eBU : Real.exp (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 * (12 * (S.L : ℝ) ^ 2)) *
      (1 + 2 * Lr (hS R₀) ^ 3 * CbU) = BUc := by rw [hBUcdef, hδTdef, hSLr]
  rw [eBT] at hFT'
  rw [eBU] at hFU'
  -- the rates and the numbers
  have hlogL : 0 ≤ Real.log ((walkSeq S n mw' hmw hC).L : ℝ) := Real.log_nonneg hL1S
  have hδI1 : δI ≤ δu / 16 := by
    have := min_le_left δu θU
    show min δu θU / 2 ^ 24 ≤ δu / 16
    linarith only [this, hδu]
  have hD8 : δD ≤ θΓ / 8 := hδDdef ▸ min_le_left _ _
  obtain ⟨hδI1, hδI2, hδI3⟩ := deltaI_le hδu hθU hu1 hD8
  have hYv' : γ * useY R₀ (200 * R₀.L) θΓ Cinv Clf δu Θ XO Ĉ θU CinvU ≤ 1 / 2 := hYvdef ▸ hγYv
  obtain ⟨hYT, hCIT⟩ := use_num_W hTL N (200 * R₀.L) hΘdef hXOdef hXO'def hĈdef hYv'
  dsimp only [RX, RW, δI] at hRXW ⊢
  -- the expansions of `Q`, `Q^*`, and `D_0` cut to `Ω_D`
  have hxQ' := fun Φ : Quad (walkSeq S n mw' hmw hC) N => exp_sigF1 (E := LBond (walkSeq S n mw' hmw hC) → Mat) hD
    (fun Φ => Qseq (walkSeq S n mw' hmw hC) (fun _ => True) (fun W => LogM (W : Mat)) Φ.U) Φ
  have hxQs' := fun Φ : Quad (walkSeq S n mw' hmw hC) N => exp_sigDat
    (E := Form1 N (SequenceAverages.N0 (walkSeq S n mw' hmw hC))) hD
    (fun Φ => QseqStar (walkSeq S n mw' hmw hC) (fun _ => True) (fun W => LogM (W : Mat)) Φ.U) Φ
  have hxD0' := fun Φ : Quad (walkSeq S n mw' hmw hC) N => exp_sigD0
    (E := Form1 N (SequenceAverages.N0 (walkSeq S n mw' hmw hC))) hD
    (fun Φ => D0L (aC (walkSeq S n mw' hmw hC)) Φ.U) Φ
  have hfin := use_seq (CI := XO + XO' + 2 * Bw + max CG 0 + Ĉ) (β := β) (γ := γ) (Cπ := Cπ) (Kπ := Kπ) (cv := cv) (δL := δL) (bP := bP) (bPd := bPd) (bW := bW)
    (ωT3 := supWalkRev hD (200 * R₀.L)) (KQ := uaKQ hD) (KQs := uaKQs hD) (ωG := gwsW hD 2 two_le_two_nat)
    (KG := gwsK hme heM hD G hG 2 two_le_two_nat) (ωPd := uaωPd hD (200 * R₀.L) hRW) (KPd := uaKPd hG hD hme heM (200 * R₀.L) hRW)
    (ωW := uaωW hD (200 * R₀.L) hRW) (KW := uaKW hG hD hme heM (200 * R₀.L) hRW) (ωR := lwTRW hD (200 * R₀.L) hRW) (KR := lwTRK hG hme heM hD (200 * R₀.L) hRW)
    (KD := uaKD hD) (ωL := vwTLW hD (200 * R₀.L) hRW) (KL := vwTLK hG hme heM hD (200 * R₀.L) hRW)
    (ωPP := pwPW (supWalk hD (200 * R₀.L)) (sbiWT hD (200 * R₀.L) hRW)) (KPP := uaKPP hG hD hme heM (200 * R₀.L) hRW) (ωGW := dwTW hD (200 * R₀.L) hRW)
    (KGW := dwTK hme heM hD G hG (200 * R₀.L) hRW) (ωTc := walkZ hD (200 * R₀.L)) (ωUc := walkZ hD (200 * R₀.L)) mw' hmw hC hG hRW h28T hsep hLT hM3 hRM64 hnn hD (50 * R₀.L) hRXW hβ0.le hβ1.le hγ.le hδ₀ hδ₀1 hθΓ hθδ hCπ hClf hBw
    hKπ hCent (le_of_eq (by rw [hCinvdef, CoreLean.SFBounds.c1_congr hTL])) hKC2 (le_of_eq (by unfold cse; rw [hLS]))
    (hC2 _ hTSh hnn) (hQG _ hTSh hnn) hFr hcE1 hcE2 hcE3 hc1 hc2 hc3 ha1 ha2 hδL' hδQ hδG hr1 hr2 hlog
    (hδDdef ▸ hLD) hLΓ hL0S hBr4 hBr8 hBlog hpar hsmall
    (fun Φ hWC x c => hQ5 _ hTL hR21 hnn aw₀ ha5 Φ.U hWC x c)
    hQf (fun q Φ Φ' h => by simp only [uaKQ, h]) (fun Φ _ => hxQ' Φ)
    hQsf (fun q Φ Φ' h => by simp only [uaKQs, h]) (fun Φ _ => hxQs' Φ)
    hGf (fun Φ h1 h2 => hGx Φ ⟨h1, h2⟩)
    hPf hPdf hWl hWf (fun Φ h1 h2 h3 h4 => hPx Φ ⟨h1, h2, h3, h4⟩) (fun Φ h1 h2 h3 h4 => hPdx Φ ⟨h1, h2, h3, h4⟩)
    (fun Φ h1 h2 h3 h4 => hWx Φ ⟨h1, h2, h3, h4⟩)
    (by
      intro CY' I ωY bY KY h1 h2 h3 h4 h5 h6 h7
      exact (hBS CY' ωY bY KY h1 h2 h3 h4 h5 h6).2.2.2 h7)
    hBs hBp
    hcc hcE haw hγ1 hnk hR2 hRMT hML hRL hRMT hRW0 hRWX hδu (hnu _ hTL inu hRM)
    (by rw [← hδDdef]; linarith only [hu1]) (by linarith only [hu2])
    (haw.trans haU) (haw.trans hag)
    (fun Φ hW => (hVU _ hTL hM hR hme heM hT10 he j10 k10 i10 hRe hnn hRM hD Φ.U hW).2)
    (fun Φ hW => by
      obtain ⟨g1, g2, -, g4⟩ := hgoodS _ hTL hTSh hM hR hme heM i11 hT10 he j11 hRe hRM hnn hD Φ.U hW
      exact ⟨g1, g2, g4⟩)
    hKθ (hcc.trans hc2) (haw.trans ha2) (by linarith only [hu3]) hRf hRx
    hClf (by linarith only [hu4]) hDf (fun Φ _ => hxD0' Φ)
    hCvx (hcc.trans hcV₀) (haw.trans haV) (by linarith only [hu5]) hLf hLx
    hBt (hcc.trans hcs₀) (haw.trans has) (by linarith only [hu6])
    (uaW3 hD hme heM)
    (fun μ => (hT3 μ).1.congr_walks (fun j => hω3 μ j))
    (fun μ Φ h => vw_T3_exp μ ((hT3 μ).2 Φ h))
    hBPP (hcc.trans hcP₀) (haw.trans haP) (by linarith only [hu7]) (hPPf.mono_const (le_max_left _ _)) hPPx
    hBC hcc hCf'
    hBF (hcc.trans hcD₀) (haw.trans haD) (by linarith only [hu8]) hGWl (hGWf.mono_const (le_max_left _ _)) hGWx
    (hnD' _ hTL inD' hRM) (hn0' _ hTL in0' hRM) hCq hK hJ hBTc hBUc
    hFT' hFU' Sb hSb (rM := rM) hγr hCinvU hθU
    (hn3 _ hTL in3 hRM) hδI1 hδI2 hδI3
  -- the two sides agree up to reducible unfolding of implicit arguments
  delta USEAt
  with_reducible exact hfin hYT hCIT

open Classical in
/-- **`lem:unit-second-entry` after `m_M`**: the proof of `unit_second_entry_T'` from the choice of `m_M` on, from
the statements of its lemmata at their constants. -/
theorem use_after_mM {G : GaugeGroup N} (hG : G.LieInput) (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) (β : ℝ) (hβ0 : 0 < β)
    (hβ1 : β < 1) (CinvU θU γr : ℝ) (hCinvU : 0 ≤ CinvU) (hθU : 0 < θU) (hγr : 0 < γr) (hL0 : (0 : ℝ) < R₀.L)
    (hRW : 2 ≤ 200 * R₀.L) (hN2R : 0 ≤ countN2 R₀.L (200 * R₀.L))
    {m₁ e₁ mw₁ : ℕ} {aw₁ cw₁ Bsf Bw δsf : ℝ} (hBw : 0 ≤ Bw) (hWS : WSBody hG R₀ β 2 two_le_two_nat m₁ e₁ mw₁ aw₁ cw₁ Bsf Bw δsf)
    {m₂ e₂ mw₂ : ℕ} {aw₂ cv δL : ℝ}
    (hLW : ∀ mM : ℕ, ∃ Kθ Kπ Cπ : ℝ, 0 ≤ Kθ ∧ 0 ≤ Kπ ∧ 0 ≤ Cπ ∧
      LWBody hG R₀ β (200 * R₀.L) hRW m₂ e₂ mw₂ aw₂ cv δL mM Kθ Kπ Cπ)
    {δ₁ : ℝ} {m₃ e₃ mw₃ : ℕ} {Mst₃ cL cwL Clf : ℝ} (hClf : 0 ≤ Clf)
    (hLU : ∀ mM : ℕ, ∃ Cu : ℝ, Clf ≤ Cu ∧ LUBody hG R₀ β δ₁ m₃ e₃ mw₃ Mst₃ cL cwL Clf mM Cu)
    {m₄ : ℕ} {a₄ : ℝ} (hFW : FWBody hG R₀.L m₄ a₄)
    {cC2 KC2 : ℝ} (hKC2 : 0 ≤ KC2) (hC2 : C2Body hG (hS R₀) cC2 KC2)
    {cq : ℝ} (hQG : QGBody hG (hS R₀) cq)
    {a₅ : ℝ} (hQ5 : Q5Body hG R₀.L a₅)
    {m₆ e₆ mw₆ : ℕ} {awV cV δv : ℝ}
    (hVW : ∀ mM : ℕ, ∃ Cvx : ℝ, 0 ≤ Cvx ∧ VWBody hG R₀ β (200 * R₀.L) hRW m₆ e₆ mw₆ awV cV δv mM Cvx)
    {m₇ e₇ mw₇ : ℕ} {aws cs Bw0 Bw'' Cw δS : ℝ} (hBw'' : 0 ≤ Bw'')
    (hSWE : SWEBody hG R₀ β m₇ e₇ mw₇ aws cs Bw0 Bw'' Cw δS)
    {m₈ e₈ mw₈ : ℕ} {awP cP CP δP : ℝ} (hPW : PWBody hG R₀ β (200 * R₀.L) hRW m₈ e₈ mw₈ awP cP CP δP)
    {m₉ e₉ mw₉ : ℕ} {awD cD δd : ℝ}
    (hDW : ∀ mM : ℕ, ∃ CG : ℝ, DWBody hG R₀ β (200 * R₀.L) hRW m₉ e₉ mw₉ awD cD δd mM CG)
    {m₁₀ e₁₀ mw₁₀ : ℕ} {awU : ℝ} (hVU : VUBody hG R₀ m₁₀ e₁₀ mw₁₀ awU)
    {m₁₁ mw₁₁ : ℕ} {awg : ℝ} (hgoodS : GCBody hG (hS R₀) R₀.L m₁₁ mw₁₁ awg)
    {cU CbU : ℝ} (hCbU : 0 ≤ CbU) (hFU : CUBody hG (hS R₀) cU CbU)
    {cT CbT : ℝ} (hCbT : 0 ≤ CbT) (hFT : CTBody hG (hS R₀) cT CbT)
    {cJ Cq K : ℝ} (hCq : 0 ≤ Cq) (hK : 0 ≤ K) (hJU : JUBody hG (hS R₀) cJ Cq K)
    {cc₀ : ℝ} (hc1 : cc₀ ≤ cw₁) (hc2 : cc₀ ≤ cv) (hc3 : cc₀ ≤ cL) (hcV₀ : cc₀ ≤ cV) (hcs₀ : cc₀ ≤ cs)
    (hcP₀ : cc₀ ≤ cP) (hcD₀ : cc₀ ≤ cD) (h864 : 864 * (R₀.L : ℝ) ^ 6 * cc₀ ≤ 1)
    (h486 : 486 * (R₀.L : ℝ) ^ 6 * cc₀ ≤ a₄)
    {aw₀ : ℝ} (ha1 : aw₀ ≤ aw₁) (ha2 : aw₀ ≤ aw₂) (ha5 : aw₀ ≤ a₅) (haV : aw₀ ≤ awV) (has : aw₀ ≤ aws)
    (haP : aw₀ ≤ awP) (haD : aw₀ ≤ awD) (haU : aw₀ ≤ awU) (hag : aw₀ ≤ awg)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) {m₅ e₅ mw₅ : ℕ} {Mst₅ cEB γb θΓ Cent : ℝ} (hγb : 0 < γb) (hδ₀1 : δ₀ ≤ 1)
    (hθΓ : 0 < θΓ) (hCent : 0 < Cent) (hB : BIWBody hG R₀ β cc₀ aw₀ δ₀ m₅ e₅ mw₅ Mst₅ cEB γb θΓ Cent)
    {cE₀ : ℝ} (hcE1 : cE₀ ≤ cEB) (hcE2 : cE₀ ≤ cC2) (hcE3 : cE₀ ≤ cq)
    {cG₀ : ℝ} (hcGT : cG₀ ≤ cT) (hcGU : cG₀ ≤ cU) (hcGJ : cG₀ ≤ cJ)
    (hδQ : δ₀ ≤ δ₁) (hδL' : δ₀ ≤ δL) (hδG : δ₀ / 4 ≤ δsf / 2 ^ 17) (hθδ : θΓ ≤ 2 * δ₀)
    {δD : ℝ} (hδDdef : δD = min (θΓ / 8) (δ₀ / 2 ^ 18 / 4))
    {δu : ℝ} (hδu : 0 < δu) (hu1 : δu ≤ δD / 2 ^ 6) (hu2 : δu ≤ δ₀ / 8) (hu3 : δu ≤ δL / 2 ^ 16)
    (hu4 : δu ≤ δ₁ / 8) (hu5 : δu ≤ δv / 2 ^ 9 / 2) (hu6 : δu ≤ δS / 2 / 32) (hu7 : δu ≤ δP / 2 ^ 6 / 32)
    (hu8 : δu ≤ δd / 2 ^ 10 / 2)
    {CY : ℝ} (hCYdef : CY = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 8) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 4) *
      R₀.L * countN2 R₀.L (200 * R₀.L) ^ 2 * Clf ^ 2 * (2 * Bw))
    {K1 : ℝ} (hK1 : 0 ≤ K1) (hK1def : K1 = 4 * (R₀.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N *
      ((R₀.L : ℝ) ^ 7 * (countND (200 * R₀.L) * CY))))
    {A : ℝ} (hA : 0 ≤ A) (hAdef : A = (R₀.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 R₀.L (200 * R₀.L) *
      (8 * (R₀.toContSeq).c1 (1 / 4) θΓ * (R₀.L : ℝ) ^ (2 : ℤ).natAbs * countN2 R₀.L (200 * R₀.L) * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (R₀.L : ℝ) ^ 2) * (Cpu R₀.L * (R₀.L : ℝ) ^ 2) * R₀.L))
    {n0 nΓ nD n38 nM3 nM5 nBs nBp nCw nu nD' n0' n3 : ℕ}
    (hn0 : ∀ S : SeqDom, S.L = R₀.L → n0 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (δ₀))
    (hnΓ : ∀ S : SeqDom, S.L = R₀.L → nΓ ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (θΓ))
    (hnD : ∀ S : SeqDom, S.L = R₀.L → nD ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (δD))
    (hn38 : ∀ S : SeqDom, S.L = R₀.L → n38 ≤ S.mM → ((R₀.toContSeq).r1 (3 / 8) (dsf0 R₀)) ≤ (S.L : ℝ) ^ S.mM)
    (hnM3 : ∀ S : SeqDom, S.L = R₀.L → nM3 ≤ S.mM → (Mst₃) ≤ (S.L : ℝ) ^ S.mM)
    (hnM5 : ∀ S : SeqDom, S.L = R₀.L → nM5 ≤ S.mM → (Mst₅) ≤ (S.L : ℝ) ^ S.mM)
    (hnBs : ∀ S : SeqDom, S.L = R₀.L → nBs ≤ S.mM → (16 * K1 / (δ₀ * γb)) ≤ (S.L : ℝ) ^ S.mM)
    (hnBp : ∀ S : SeqDom, S.L = R₀.L → nBp ≤ S.mM → (36 * A / δ₀) ≤ (S.L : ℝ) ^ S.mM)
    (hnCw : ∀ S : SeqDom, S.L = R₀.L → nCw ≤ S.mM → (2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (R₀.L : ℝ) + 3) ^ 4) * Cw) ≤ (S.L : ℝ) ^ S.mM)
    (hnu : ∀ S : SeqDom, S.L = R₀.L → nu ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (32 * δu))
    (hnD' : ∀ S : SeqDom, S.L = R₀.L → nD' ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4)))
    (hn0' : ∀ S : SeqDom, S.L = R₀.L → n0' ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (2 ^ 14 * δu))
    (hn3 : ∀ S : SeqDom, S.L = R₀.L → n3 ≤ S.mM →
      21 * (S.L : ℝ) * (S.L : ℝ) ^ S.mM ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) → LargeFor (S := S) (min (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8)))
    (ccube cE cGam cGam' aw : ℝ) (hcc : ccube ≤ cc₀) (hcE : cE ≤ cE₀) (hcGam : cGam ≤ cG₀) (haw : aw ≤ aw₀)
    (mM : ℕ) :
    let RX := 50 * R₀.L
    let RW := 200 * R₀.L
    let δI := min δu θU / 2 ^ 24
    ∃ (CI γU : ℝ), 0 ≤ CI ∧ 0 < γU ∧
    ∀ γ : ℝ, 0 < γ → γ ≤ γU →
    ∀ {rM : ℝ} (S : SeqDom) (n : ℕ), S.L = R₀.L → n < S.k → 27 ≤ S.R →
    ∀ (mw' : ℕ) (hmw : mw' ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw'),
    (walkSeq S n mw' hmw hC).mM = mM →
    ∀ (hM : 12 ≤ (walkSeq S n mw' hmw hC).L ^ (walkSeq S n mw' hmw hC).mM)
      (hR : 12 * (walkSeq S n mw' hmw hC).L ≤ (walkSeq S n mw' hmw hC).R) {e m' : ℕ}
      (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw' hmw hC).mM),
      WalkSetting R₀ (m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇ + m₈ + m₉ + m₁₀ + m₁₁)
        (e₁ + e₂ + e₃ + e₅ + e₆ + e₇ + e₈ + e₉ + e₁₀)
        (mw₁ + mw₂ + mw₃ + mw₅ + mw₆ + mw₇ + mw₈ + mw₉ + mw₁₀ + mw₁₁ + 3 + n0 + nΓ + nD + n38 + nM3 + nM5 + nBs +
          nBp + nCw + nu + nD' + n0' + n3) 0 (walkSeq S n mw' hmw hC) e m' →
      27 * ((20 + 2 * RW) * (walkSeq S n mw' hmw hC).L) ≤ (walkSeq S n mw' hmw hC).R →
    ∀ {ΩD : Set (Tor (ellT (walkSeq S n mw' hmw hC).L (walkSeq S n mw' hmw hC).mT))} (hD : GridDirichlet (walkSeq S n mw' hmw hC) hM hR ΩD) [Fact (S.IsWide ΩD)],
    ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)), Sb ⊆ bStarO S n →
    USEAt mw' hmw hC hG hD hme heM RW RX hRW (by show 50 * R₀.L ≤ 200 * R₀.L; omega)
    ccube cE cGam cGam' γ β aw rM γr CinvU θU CI δI Sb γb := by
  intro RX RW δI
  obtain ⟨Kθ, Kπ, Cπ, hKθ, hKπ, hCπ, hLWS⟩ := hLW mM
  obtain ⟨Cu, -, hLUS⟩ := hLU mM
  obtain ⟨Cvx, hCvx, hVWS⟩ := hVW mM
  obtain ⟨CG, hDWS⟩ := hDW mM
  -- the constants after `m_M`
  obtain ⟨Cinv, hCinvdef⟩ : ∃ c : ℝ, c = 8 * Cent * (1 + (R₀.toContSeq).c1 (1 / 4) (θΓ / 4)) := ⟨_, rfl⟩
  have hCinv0 : 0 ≤ Cinv := by
    rw [hCinvdef]
    have := c1_nonnegS R₀ (1 / 4) (θΓ / 4)
    positivity
  obtain ⟨X, hXdef⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 2) (δD / 4) * countN2 R₀.L (200 * R₀.L) *
      ((R₀.toContSeq).c1 (1 / 4) δD * (R₀.L : ℝ) ^ 2 * countN2 R₀.L (200 * R₀.L) * Cinv *
        ((R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18 / 2) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 2 ^ 18) * R₀.L *
          countN2 R₀.L (200 * R₀.L) ^ 2 * Clf ^ 2)) := ⟨_, rfl⟩
  have hX : 0 ≤ X := by
    rw [hXdef]
    have := c1_nonnegS R₀ (1 / 2) (δD / 4)
    have := c1_nonnegS R₀ (1 / 4) δD
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 2 ^ 18 / 2)
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 2 ^ 18)
    positivity
  obtain ⟨Y0, hY0def⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 2) (δL / 2 ^ 17) * countN2 R₀.L (200 * R₀.L) * Kθ :=
    ⟨_, rfl⟩
  have hY0 : 0 ≤ Y0 := by
    rw [hY0def]
    have := c1_nonnegS R₀ (1 / 2) (δL / 2 ^ 17)
    positivity
  have hXK : 0 ≤ X * Kπ := mul_nonneg hX hKπ
  obtain ⟨δT, hδTdef⟩ : ∃ δ : ℝ, δ = min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 := ⟨_, rfl⟩
  have hδT : 0 < δT := hδTdef ▸ div_pos (lt_min (by positivity) (by positivity)) (by positivity)
  obtain ⟨BC, hBCdef⟩ : ∃ c : ℝ, c = Real.exp (32 * δu * (4 * R₀.L * (1 + (R₀.L : ℝ) ^ 2))) *
      ((2 + 8 * (6 * Cpu R₀.L * (R₀.L : ℝ) ^ 5 / (R₀.L : ℝ) ^ mM)) * ((R₀.L : ℝ) ^ 2 + 2 ^ 12)) := ⟨_, rfl⟩
  have hBC : 0 ≤ BC := by
    rw [hBCdef]
    have hCpu : 0 ≤ Cpu R₀.L := by have := three_le_Cpu R₀.L; linarith
    positivity
  obtain ⟨BTc, hBTcdef⟩ : ∃ c : ℝ, c = Real.exp (δT / 4 * (12 * (R₀.L : ℝ) ^ 2)) *
      (N * (1 + 16 * Lr (hS R₀) ^ 3 * CbT)) := ⟨_, rfl⟩
  obtain ⟨BUc, hBUcdef⟩ : ∃ c : ℝ, c = Real.exp (δT / 4 * (12 * (R₀.L : ℝ) ^ 2)) *
      (1 + 2 * Lr (hS R₀) ^ 3 * CbU) := ⟨_, rfl⟩
  have hLr := Lr_pos (hS R₀)
  have hBTc : 0 ≤ BTc := by rw [hBTcdef]; positivity
  have hBUc : 0 ≤ BUc := by rw [hBUcdef]; positivity
  have hBPP : 0 ≤ max CP 0 := le_max_right _ _
  have hBF : 0 ≤ max CG 0 := le_max_right _ _
  have hBt : 0 ≤ 2 * Bw'' := by linarith
  obtain ⟨Θ, hΘdef⟩ : ∃ x : ℝ, x = useΘ R₀ N (200 * R₀.L) δ₀ θΓ Cinv Clf Cπ KC2 Bw δu Kθ Clf Cvx (2 * Bw'')
      (max CP 0) BC (max CG 0) := ⟨_, rfl⟩
  have hΘ : 0 ≤ Θ := hΘdef ▸ useΘ_nonneg R₀ N _ hCinv0 hClf hCπ hKC2 hBw hKθ hClf hCvx hBt hBPP hBC hBF
  obtain ⟨XO, hXOdef⟩ : ∃ x : ℝ, x = useXO R₀ (200 * R₀.L) δu Θ (2 * Bw) := ⟨_, rfl⟩
  obtain ⟨XO', hXO'def⟩ : ∃ x : ℝ, x = useXO R₀ (200 * R₀.L) δu Θ (max CG 0) := ⟨_, rfl⟩
  have hXO : 0 ≤ XO := hXOdef ▸ useXO_nonneg R₀ _ hΘ (by linarith)
  have hXO' : 0 ≤ XO' := hXO'def ▸ useXO_nonneg R₀ _ hΘ hBF
  obtain ⟨Ĉ, hĈdef⟩ : ∃ x : ℝ, x = useĈ R₀ N (200 * R₀.L) θΓ Cinv Clf δu XO XO' (max CG 0) Cq K BTc BUc := ⟨_, rfl⟩
  have hĈ : 0 ≤ Ĉ := hĈdef ▸ useĈ_nonneg R₀ N _ hCinv0 hClf hXO hXO' hBF hCq hK hBTc hBUc
  obtain ⟨Yv, hYvdef⟩ : ∃ x : ℝ, x = useY R₀ (200 * R₀.L) θΓ Cinv Clf δu Θ XO Ĉ θU CinvU := ⟨_, rfl⟩
  have hYv : 0 ≤ Yv := hYvdef ▸ useY_nonneg R₀ _ hCinv0 hClf hΘ hXO hĈ hCinvU
  have hDen : 0 < 1 + 2 * Y0 + 2 * (X * Kπ) + 2 * Yv := by linarith
  refine ⟨XO + XO' + 2 * Bw + max CG 0 + Ĉ, 1 / (1 + 2 * Y0 + 2 * (X * Kπ) + 2 * Yv), by linarith,
    by positivity, ?_⟩
  intro γ hγ hγU
  exact use_perS_final (hG := hG) (R₀ := R₀) (h28 := h28) (β := β) (hβ0 := hβ0) (hβ1 := hβ1) (CinvU := CinvU) (θU := θU) (γr := γr)
    (hCinvU := hCinvU) (hθU := hθU) (hγr := hγr) (hL0 := hL0) (hRW := hRW) (hN2R := hN2R) (hCbU := hCbU)
    (hCbT := hCbT) (hBw := hBw) (hWS := hWS) (hLW := hLW) (hClf := hClf) (hLU := hLU) (hFW := hFW)
    (hKC2 := hKC2) (hC2 := hC2) (hQG := hQG) (hQ5 := hQ5) (hVW := hVW) (hBw'' := hBw'') (hSWE := hSWE)
    (hPW := hPW) (hDW := hDW) (hVU := hVU) (hgoodS := hgoodS) (hFU := hFU) (hFT := hFT) (hCq := hCq)
    (hK := hK) (hJU := hJU) (hc1 := hc1) (hc2 := hc2) (hc3 := hc3) (hcV₀ := hcV₀) (hcs₀ := hcs₀)
    (hcP₀ := hcP₀) (hcD₀ := hcD₀) (h864 := h864) (h486 := h486) (ha1 := ha1) (ha2 := ha2) (ha5 := ha5)
    (haV := haV) (has := has) (haP := haP) (haD := haD) (haU := haU) (hag := hag) (hδ₀ := hδ₀) (hγb := hγb)
    (hδ₀1 := hδ₀1) (hθΓ := hθΓ) (hCent := hCent) (hB := hB) (hcE1 := hcE1) (hcE2 := hcE2) (hcE3 := hcE3)
    (hcGT := hcGT) (hcGU := hcGU) (hcGJ := hcGJ) (hδQ := hδQ) (hδL' := hδL') (hδG := hδG) (hθδ := hθδ)
    (hδDdef := hδDdef) (hδu := hδu) (hu1 := hu1) (hu2 := hu2) (hu3 := hu3) (hu4 := hu4) (hu5 := hu5)
    (hu6 := hu6) (hu7 := hu7) (hu8 := hu8) (hCYdef := hCYdef) (hK1 := hK1) (hK1def := hK1def) (hA := hA)
    (hAdef := hAdef) (hn0 := hn0) (hnΓ := hnΓ) (hnD := hnD) (hn38 := hn38) (hnM3 := hnM3) (hnM5 := hnM5)
    (hnBs := hnBs) (hnBp := hnBp) (hnCw := hnCw) (hnu := hnu) (hnD' := hnD') (hn0' := hn0') (hn3 := hn3)
    (ccube := ccube) (cE := cE) (cGam := cGam) (cGam' := cGam') (aw := aw) (hcc := hcc) (hcE := hcE)
    (hcGam := hcGam) (haw := haw) (mM := mM) (hKθ := hKθ) (hKπ := hKπ) (hCπ := hCπ) (hLWS := hLWS)
    (hLUS := hLUS) (hCvx := hCvx) (hVWS := hVWS) (hDWS := hDWS) (hCinvdef := hCinvdef) (hXdef := hXdef)
    (hY0def := hY0def) (hδTdef := hδTdef) (hBCdef := hBCdef) (hBTcdef := hBTcdef) (hBUcdef := hBUcdef)
    (hΘdef := hΘdef) (hXOdef := hXOdef) (hXO'def := hXO'def) (hĈdef := hĈdef) (hYvdef := hYvdef) (hY0 := hY0)
    (hXK := hXK) (hBC := hBC) (hBTc := hBTc) (hBUc := hBUc) (hBPP := hBPP) (hBF := hBF) (hBt := hBt)
    (hYv := hYv) (hDen := hDen) (γ := γ) (hγ := hγ) (hγU := hγU)

open Classical in
/-- **`lem:unit-second-entry`** (core l. 10780) on a wide Dirichlet domain `Ω_D`. -/
theorem unit_second_entry_T' {G : GaugeGroup N} (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) : UnitSecondEntryStatementT' G hG := by
  intro R₀ h28 β hβ0 hβ1 CinvU θU γr hCinvU hθU hγr
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (NeZero.ne N)
  have hL1' : 1 < R₀.L := by omega
  have hL3 : 3 ≤ R₀.L := by omega
  have hL0 : (0 : ℝ) < R₀.L := by exact_mod_cast (by omega : 0 < R₀.L)
  have hh₀ : 1 ≤ SequenceAverages.hS R₀ := by unfold SequenceAverages.hS; omega
  have hLh : R₀.L = 2 * hS R₀ + 1 := L_eq R₀
  have h28' : 28 ≤ 2 * hS R₀ + 1 := by omega
  have hRW : 2 ≤ 200 * R₀.L := by omega
  -- the lemmata of the proof
  obtain ⟨m₁, e₁, mw₁, aw₁, cw₁, Bsf, Bw, δsf, haw₁, hcw₁, hBsf, hBsfBw, hδsf, hWS⟩ :=
    walk_structure_T G hGc hG hconn R₀ h28 β hβ0 hβ1 2 two_le_two_nat
  have hBw : 0 ≤ Bw := hBsf.le.trans hBsfBw
  obtain ⟨m₂, e₂, mw₂, aw₂, cv, δL, haw₂, hcv, hδL, hLW⟩ :=
    landau_walks_T' G hGc hG hconn R₀ h28 β hβ0 hβ1 (200 * R₀.L) hRW
  obtain ⟨δ₁, hδ₁def⟩ : ∃ δ : ℝ, δ = min (δsf / 2 ^ 15) δL := ⟨_, rfl⟩
  have hδ₁ : 0 < δ₁ := hδ₁def ▸ lt_min (by positivity) hδL
  obtain ⟨m₃, e₃, mw₃, Mst₃, cL, cwL, Clf, hcL, -, hClf, hLU⟩ := local_units hG hGc hconn R₀ h28 β hβ0 hβ1 δ₁ hδ₁
  obtain ⟨m₄, -, a₄, ha₄, hFW⟩ := frame_walk_data G hGc hG hconn R₀.L hL3
  obtain ⟨cC2, KC2, hcC2, hKC2, hC2⟩ := c2Small_of G hGc (SequenceAverages.hS R₀) hh₀
  obtain ⟨cq, hcq, hQG⟩ := WalkLocalTransports.qgood1_small G hGc (SequenceAverages.hS R₀) hh₀
  obtain ⟨a₅, ha₅, hQ5⟩ := hQ_of_walkConfig hG hGc hconn R₀.L hL3
  obtain ⟨m₆, e₆, mw₆, awV, cV, δv, hawV, hcV, hδv, hVW⟩ :=
    vertex_walks_T G hGc hG hconn R₀ h28 β hβ0 hβ1 (200 * R₀.L) hRW
  obtain ⟨m₇, e₇, mw₇, aws, cs, Bw0, Bw'', Cw, δS, haws, hcs, -, hBw'', hCw, hδS, hSWE⟩ :=
    scalar_walk_expansion_T G hGc hG hconn R₀ h28 β hβ0 hβ1
  obtain ⟨m₈, e₈, mw₈, awP, cP, CP, δP, hawP, hcP, hδP, hPW⟩ :=
    projection_walks_T G hGc hG hconn R₀ h28 β hβ0 hβ1 (200 * R₀.L) hRW
  obtain ⟨m₉, e₉, mw₉, awD, cD, δd, hawD, hcD, hδd, hDW⟩ :=
    divergence_walks_T' G hGc hG hconn R₀ h28 β hβ0 hβ1 (200 * R₀.L) hRW
  obtain ⟨m₁₀, e₁₀, mw₁₀, -, -, awU, hawU, hVU⟩ := vector_unit_at_config R₀ G hGc hG hconn
  obtain ⟨m₁₁, mw₁₁, awg, hawg, hgoodS⟩ := good_config G hGc hG hconn (hS R₀) hh₀ R₀.L hL3
  obtain ⟨cU, CbU, hcU, hCbU, hFU⟩ := termCU_family G hGc hN (hS R₀) hh₀ h28'
  obtain ⟨cT, CbT, hcT, hCbT, hFT⟩ := termCT_family G hGc hN (hS R₀) hh₀ h28'
  obtain ⟨cJ, Cq, K, hcJ, hCq, hK, hJU⟩ := jterm_unit_inputs G hGc hN (hS R₀) hh₀ h28'
  -- `c⁰_cube` and `a⁰_w`
  have hL6 : (0 : ℝ) < (R₀.L : ℝ) ^ 6 := by positivity
  obtain ⟨cF, hcFdef⟩ : ∃ c : ℝ, c = min (1 / (864 * (R₀.L : ℝ) ^ 6)) (a₄ / (486 * (R₀.L : ℝ) ^ 6)) := ⟨_, rfl⟩
  have hcF : 0 < cF := hcFdef ▸ lt_min (by positivity) (by positivity)
  obtain ⟨cc₀, hcc₀def⟩ : ∃ c : ℝ, c = min (min (min cw₁ cv) (min cL cF)) (min (min cV cs) (min cP cD)) := ⟨_, rfl⟩
  have hcc₀ : 0 < cc₀ := hcc₀def ▸ lt_min (lt_min (lt_min hcw₁ hcv) (lt_min hcL hcF))
    (lt_min (lt_min hcV hcs) (lt_min hcP hcD))
  have hc1 : cc₀ ≤ cw₁ := hcc₀def ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hc2 : cc₀ ≤ cv := hcc₀def ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hc3 : cc₀ ≤ cL := hcc₀def ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcFc : cc₀ ≤ cF := hcc₀def ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hcV₀ : cc₀ ≤ cV := hcc₀def ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcs₀ : cc₀ ≤ cs := hcc₀def ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hcP₀ : cc₀ ≤ cP := hcc₀def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcD₀ : cc₀ ≤ cD := hcc₀def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have h864 : 864 * (R₀.L : ℝ) ^ 6 * cc₀ ≤ 1 := by
    have h := hcFc.trans (hcFdef ▸ min_le_left _ _ : cF ≤ 1 / (864 * (R₀.L : ℝ) ^ 6))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have h486 : 486 * (R₀.L : ℝ) ^ 6 * cc₀ ≤ a₄ := by
    have h := hcFc.trans (hcFdef ▸ min_le_right _ _ : cF ≤ a₄ / (486 * (R₀.L : ℝ) ^ 6))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  obtain ⟨aw₀, haw₀def⟩ : ∃ a : ℝ, a = min (min (min aw₁ aw₂) (min a₅ awV))
      (min (min aws awP) (min awD (min awU awg))) := ⟨_, rfl⟩
  have haw₀ : 0 < aw₀ := haw₀def ▸ lt_min (lt_min (lt_min haw₁ haw₂) (lt_min ha₅ hawV))
    (lt_min (lt_min haws hawP) (lt_min hawD (lt_min hawU hawg)))
  have ha1 : aw₀ ≤ aw₁ := haw₀def ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have ha2 : aw₀ ≤ aw₂ := haw₀def ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have ha5 : aw₀ ≤ a₅ := haw₀def ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haV : aw₀ ≤ awV := haw₀def ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have has : aw₀ ≤ aws := haw₀def ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have haP : aw₀ ≤ awP := haw₀def ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have haD : aw₀ ≤ awD := haw₀def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have haU : aw₀ ≤ awU := haw₀def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hag : aw₀ ≤ awg := haw₀def ▸ (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  -- `lem:block-inverse-walks` at `(c⁰_cube, a⁰_w)`
  obtain ⟨δs, hδs, hBIW⟩ := block_inverse_walks_T3 hG hGc hconn R₀ h28 β hβ0 hβ1 cc₀ hcc₀ aw₀ haw₀
  obtain ⟨δ₀, hδ₀def⟩ : ∃ δ : ℝ, δ = min δ₁ δs := ⟨_, rfl⟩
  have hδ₀ : 0 < δ₀ := hδ₀def ▸ lt_min hδ₁ hδs
  obtain ⟨m₅, e₅, mw₅, Mst₅, cEB, γb, θΓ, Cent, hcEB, hγb, hδ₀1, hθΓ, hθΓδ, hCent, hB⟩ :=
    hBIW δ₀ hδ₀ (hδ₀def ▸ min_le_right _ _)
  obtain ⟨cE₀, hcE₀def⟩ : ∃ c : ℝ, c = min cEB (min cC2 cq) := ⟨_, rfl⟩
  have hcE₀ : 0 < cE₀ := hcE₀def ▸ lt_min hcEB (lt_min hcC2 hcq)
  have hcE1 : cE₀ ≤ cEB := hcE₀def ▸ min_le_left _ _
  have hcE2 : cE₀ ≤ cC2 := hcE₀def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcE3 : cE₀ ≤ cq := hcE₀def ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨cG₀, hcG₀def⟩ : ∃ c : ℝ, c = min cT (min cU cJ) := ⟨_, rfl⟩
  have hcG₀ : 0 < cG₀ := hcG₀def ▸ lt_min hcT (lt_min hcU hcJ)
  have hcGT : cG₀ ≤ cT := hcG₀def ▸ min_le_left _ _
  have hcGU : cG₀ ≤ cU := hcG₀def ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hcGJ : cG₀ ≤ cJ := hcG₀def ▸ (min_le_right _ _).trans (min_le_right _ _)
  -- the rates
  have hδQ : δ₀ ≤ δ₁ := hδ₀def ▸ min_le_left _ _
  have hδL' : δ₀ ≤ δL := hδQ.trans (hδ₁def ▸ min_le_right _ _)
  have hδG : δ₀ / 4 ≤ δsf / 2 ^ 17 := by
    have h : δ₀ ≤ δsf / 2 ^ 15 := hδQ.trans (hδ₁def ▸ min_le_left _ _)
    calc δ₀ / 4 ≤ δsf / 2 ^ 15 / 4 := div_le_div_of_nonneg_right h (by norm_num)
      _ = δsf / 2 ^ 17 := by ring
  have hθδ : θΓ ≤ 2 * δ₀ := by linarith
  obtain ⟨δD, hδDdef⟩ : ∃ δ : ℝ, δ = min (θΓ / 8) (δ₀ / 2 ^ 18 / 4) := ⟨_, rfl⟩
  have hδD : 0 < δD := hδDdef ▸ lt_min (by positivity) (by positivity)
  obtain ⟨δu, hδudef⟩ : ∃ δ : ℝ, δ = min (min (min (δD / 2 ^ 6) (δ₀ / 8)) (min (δL / 2 ^ 16) (δ₁ / 8)))
      (min (min (δv / 2 ^ 9 / 2) (δS / 2 / 32)) (min (δP / 2 ^ 6 / 32) (δd / 2 ^ 10 / 2))) := ⟨_, rfl⟩
  have hδu : 0 < δu := hδudef ▸ lt_min (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity))) (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (by positivity) (by positivity)))
  have hu1 : δu ≤ δD / 2 ^ 6 := hδudef ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu2 : δu ≤ δ₀ / 8 := hδudef ▸ (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu3 : δu ≤ δL / 2 ^ 16 := hδudef ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu4 : δu ≤ δ₁ / 8 := hδudef ▸ (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hu5 : δu ≤ δv / 2 ^ 9 / 2 := hδudef ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hu6 : δu ≤ δS / 2 / 32 := hδudef ▸ (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hu7 : δu ≤ δP / 2 ^ 6 / 32 := hδudef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hu8 : δu ≤ δd / 2 ^ 10 / 2 := hδudef ▸ (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  -- the constant of `Y` and the numbers of the thresholds of BIW4
  have hN2R : 0 ≤ countN2 R₀.L (200 * R₀.L) := by unfold countN2; positivity
  have hNDR : 0 ≤ countND (200 * R₀.L) := by unfold countND; positivity
  obtain ⟨CY, hCYdef⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 4) (δ₀ / 8) * (R₀.toContSeq).c1 (1 / 4) (δ₀ / 4) *
      R₀.L * countN2 R₀.L (200 * R₀.L) ^ 2 * Clf ^ 2 * (2 * Bw) := ⟨_, rfl⟩
  have hCY : 0 ≤ CY := by
    rw [hCYdef]
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 8)
    have := c1_nonnegS R₀ (1 / 4) (δ₀ / 4)
    have h2 : 0 ≤ 2 * Bw := by linarith
    positivity
  obtain ⟨K1, hK1def⟩ : ∃ c : ℝ, c = 4 * (R₀.toContSeq).c1 (1 / 2) (δ₀ / 16 / 2) * (Real.sqrt N *
      ((R₀.L : ℝ) ^ 7 * (countND (200 * R₀.L) * CY))) := ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by
    rw [hK1def]
    have := c1_nonnegS R₀ (1 / 2) (δ₀ / 16 / 2)
    positivity
  obtain ⟨A, hAdef⟩ : ∃ c : ℝ, c = (R₀.toContSeq).c1 (1 / 2) (θΓ / 4) * countN2 R₀.L (200 * R₀.L) *
      (8 * (R₀.toContSeq).c1 (1 / 4) θΓ * (R₀.L : ℝ) ^ (2 : ℤ).natAbs * countN2 R₀.L (200 * R₀.L) * (8 * Cent) *
        (CY + (1 + Real.sqrt N) * γb * (R₀.L : ℝ) ^ 2) * (Cpu R₀.L * (R₀.L : ℝ) ^ 2) * R₀.L) := ⟨_, rfl⟩
  have hA : 0 ≤ A := by
    rw [hAdef]
    have := c1_nonnegS R₀ (1 / 2) (θΓ / 4)
    have := c1_nonnegS R₀ (1 / 4) θΓ
    have hCpu : 0 ≤ Cpu R₀.L := by have := three_le_Cpu R₀.L; linarith
    positivity
  -- the thresholds on `m_M`
  obtain ⟨n0, hn0⟩ := largeFor_thr R₀ hL1' hδ₀
  obtain ⟨nΓ, hnΓ⟩ := largeFor_thr R₀ hL1' hθΓ
  obtain ⟨nD, hnD⟩ := largeFor_thr R₀ hL1' hδD
  obtain ⟨n38, hn38⟩ := mM_thr R₀ hL1' ((R₀.toContSeq).r1 (3 / 8) (dsf0 R₀))
  obtain ⟨nM3, hnM3⟩ := mM_thr R₀ hL1' Mst₃
  obtain ⟨nM5, hnM5⟩ := mM_thr R₀ hL1' Mst₅
  obtain ⟨nBs, hnBs⟩ := mM_thr R₀ hL1' (16 * K1 / (δ₀ * γb))
  obtain ⟨nBp, hnBp⟩ := mM_thr R₀ hL1' (36 * A / δ₀)
  obtain ⟨nCw, hnCw⟩ := mM_thr R₀ hL1' (2 * ((5 : ℝ) ^ 4 + 3 ^ 4 + (2 * (R₀.L : ℝ) + 3) ^ 4) * Cw)
  obtain ⟨nu, hnu⟩ := largeFor_thr R₀ hL1' (by positivity : (0 : ℝ) < 32 * δu)
  obtain ⟨nD', hnD'⟩ := largeFor_thr R₀ hL1' (δ := min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4))
    (lt_min (by positivity) (by positivity))
  obtain ⟨n0', hn0'⟩ := largeFor_thr R₀ hL1' (by positivity : (0 : ℝ) < 2 ^ 14 * δu)
  obtain ⟨n3, hn3⟩ := largeFor_thr R₀ hL1'
    (δ := min (min (θΓ / 8) (2 ^ 14 * δu / 2 ^ 18 / 4) / 2 ^ 4 / 4 / 2 / 2) (θU / 8))
    (lt_min (by positivity) (by positivity))
  refine ⟨m₁ + m₂ + m₃ + m₄ + m₅ + m₆ + m₇ + m₈ + m₉ + m₁₀ + m₁₁, e₁ + e₂ + e₃ + e₅ + e₆ + e₇ + e₈ + e₉ + e₁₀,
    mw₁ + mw₂ + mw₃ + mw₅ + mw₆ + mw₇ + mw₈ + mw₉ + mw₁₀ + mw₁₁ + 3 + n0 + nΓ + nD + n38 + nM3 + nM5 + nBs + nBp +
      nCw + nu + nD' + n0' + n3, 0, cc₀, cE₀, cG₀, aw₀, δu, γb, hcc₀, hcE₀, hcG₀, haw₀, hδu, ?_⟩
  intro RX RW ccube cE cGam cGam' aw hccube hcc hcE0 hcE hcGam0 hcGam hcGam'0 hcGam' haw0 haw δI mM
  exact use_after_mM (hG := hG) (R₀ := R₀) (h28 := h28) (β := β) (hβ0 := hβ0) (hβ1 := hβ1) (CinvU := CinvU) (θU := θU) (γr := γr)
    (hCinvU := hCinvU) (hθU := hθU) (hγr := hγr) (hL0 := hL0) (hRW := hRW) (hN2R := hN2R) (hCbU := hCbU)
    (hCbT := hCbT) (hBw := hBw) (hWS := hWS) (hLW := hLW) (hClf := hClf) (hLU := hLU) (hFW := hFW)
    (hKC2 := hKC2) (hC2 := hC2) (hQG := hQG) (hQ5 := hQ5) (hVW := hVW) (hBw'' := hBw'') (hSWE := hSWE)
    (hPW := hPW) (hDW := hDW) (hVU := hVU) (hgoodS := hgoodS) (hFU := hFU) (hFT := hFT) (hCq := hCq)
    (hK := hK) (hJU := hJU) (hc1 := hc1) (hc2 := hc2) (hc3 := hc3) (hcV₀ := hcV₀) (hcs₀ := hcs₀)
    (hcP₀ := hcP₀) (hcD₀ := hcD₀) (h864 := h864) (h486 := h486) (ha1 := ha1) (ha2 := ha2) (ha5 := ha5)
    (haV := haV) (has := has) (haP := haP) (haD := haD) (haU := haU) (hag := hag) (hδ₀ := hδ₀) (hγb := hγb)
    (hδ₀1 := hδ₀1) (hθΓ := hθΓ) (hCent := hCent) (hB := hB) (hcE1 := hcE1) (hcE2 := hcE2) (hcE3 := hcE3)
    (hcGT := hcGT) (hcGU := hcGU) (hcGJ := hcGJ) (hδQ := hδQ) (hδL' := hδL') (hδG := hδG) (hθδ := hθδ)
    (hδDdef := hδDdef) (hδu := hδu) (hu1 := hu1) (hu2 := hu2) (hu3 := hu3) (hu4 := hu4) (hu5 := hu5)
    (hu6 := hu6) (hu7 := hu7) (hu8 := hu8) (hCYdef := hCYdef) (hK1 := hK1) (hK1def := hK1def) (hA := hA)
    (hAdef := hAdef) (hn0 := hn0) (hnΓ := hnΓ) (hnD := hnD) (hn38 := hn38) (hnM3 := hnM3) (hnM5 := hnM5)
    (hnBs := hnBs) (hnBp := hnBp) (hnCw := hnCw) (hnu := hnu) (hnD' := hnD') (hn0' := hn0') (hn3 := hn3)
    (ccube := ccube) (cE := cE) (cGam := cGam) (cGam' := cGam') (aw := aw) (hcc := hcc) (hcE := hcE)
    (hcGam := hcGam) (haw := haw) (mM := mM)

end WalkFamilies
end CoreLean

end
