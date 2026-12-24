module

public import CoreLean.RAF33
public import CoreLean.StepDataExist
public import CoreLean.DD5
public import CoreLean.RetainedUnitLatticeFinal
public import CoreLean.RetainedUnitFormTrivialReblock

@[expose] public section

/-! # `prop:action-fluctuation`

**`prop:action-fluctuation`** in the setting of `def:step-setting`, for the old sequence regarded with the block size
`M₁ = L^{m₁}` (`S₁ = retainedBaseReblock S m₁`, the same domains with the block size `M₁`), with the constants of
`thm:minimiser` (`a^v₀, a^v₁, B₃, R₂`), of `thm:critical` (`C_pf, a₄, B_H, C₆`), a bound `a₈` of the fields and a range
`ε_*` of the regularity constant of the data, chosen in this order. For step data `D` with `ε₁ ≤ ε_*` and the coordinate
setting `σ` of `prop:unit-linearising`(iv): there is a chart `d` of `thm:critical` for the old sequence at
`(U_{n+1}, J(U_{n+1}))` such that
* for every `B'` with values in `𝔤`, `‖B'‖_∞ ≤ a₈`, vanishing off `𝖻(𝒪)`, and every minimal configuration `U_n` of the
  old sequence for the data with `e^{iB'}V^{(n)}` at scale `n`, (a)–(c) hold (`ActionFluctuationConclusion`, with the
  constraint field `𝔟 = ΛB'`);
* the last statement: `‖⟨H₁𝔟(B̃), J⟩‖ ≤ C‖B̃‖²` for `B' = B'(B̃) = CB̃ − hD̃(CB̃)`, `B̃` with values in `𝔤^c`,
  `‖B̃‖ ≤ a₈`.
For all regular data with a small regularity constant there are step data with these constants (`StepDataExist`).
The range `ε_*` contains the repaired condition `4L²B₃ε₁ ≤ a^v₁` (FINDINGS, 10 Dec 2026).
* `reblockOf`, `action_fluctuation`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open CompressedInverse SequenceOperators ConcretePairing SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The sequence `S` regarded with the block size `L^m`. -/
abbrev reblockOf (S : SeqDom) (m : ℕ) (hm : m ≤ S.mM) : SeqDom :=
  retainedBaseReblock S m hm (retained_base_cells hm)

/-- **`prop:action-fluctuation`.** -/
theorem action_fluctuation {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) {rM : ℝ} (hrM : 0 < rM) :
    ∃ (m₁ R₂ : ℕ) (aV0 aV1 B₃ εs a₈ Cpf a₄ B_H C₆ a₅ B₅ : ℝ), 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < εs ∧ 0 < a₈ ∧
      0 < a₄ ∧ 0 ≤ B_H ∧ a₈ ≤ a₅ ∧ B_H * a₈ ≤ a₄ ∧ StepDataExist hG R₀.L aV0 aV1 B₃ εs ∧
    ∀ (S : SeqDom) (n : ℕ) (hm : m₁ ≤ S.mM), S.L = R₀.L → n < S.k → R₂ ≤ (reblockOf S m₁ hm).R →
      10 * S.L ^ S.mM < S.L ^ S.mT → S.Ω (n + 2) = ∅ → (oldSeq S n).IsWide Set.univ →
    ∀ D : StepData hG S aV0 aV1 B₃ εs,
    ∀ {r : ℝ}, (∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie) →
      rM ≤ r / (16 * Lr (hS S)) →
    ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, σ.Vref = averaged S D.U n →
      (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) → σ.IsReal →
    ∃ d : @RetainedCriticalSolutionData N _ G (oldSeq (reblockOf S m₁ hm) n) hG D.U (Cpf * (B₃ * D.ε₁)) a₄ B_H C₆,
      ChartFacts d a₅ B₅ ∧
      (∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ a₈) →
        (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
        ∀ Un : Config N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)),
          MinimalField (oldSeq (reblockOf S m₁ hm) n) hG aV0 (movedData (reblockOf S m₁ hm) n D.U B') Un →
          ActionFluctuationConclusion hG d Un (constraintRowL (reblockOf S m₁ hm) n B')) ∧
      (∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ a₈) →
        (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
        (∀ μ x, retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B') μ x ∈ G.lie) ∧
        ∀ Un : Config N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)),
          MinimalField (oldSeq (reblockOf S m₁ hm) n) hG aV0 (movedData (reblockOf S m₁ hm) n D.U B') Un →
          ∃ w : Site (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)) → GLN, (∀ x, w x ∈ G.carrier) ∧
            Un = (expMul (aC (oldSeq (reblockOf S m₁ hm) n))
              (retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B')) D.U).gauge w) ∧
      (∀ (B' : Form1 N (nn (hS S) S.mT S.k n)) (b : ℝ), b ≤ a₈ → (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b) →
        (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
        ∀ Un : Config N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)),
          MinimalField (oldSeq (reblockOf S m₁ hm) n) hG aV0 (movedData (reblockOf S m₁ hm) n D.U B') Un →
          CriticalField (oldSeq (reblockOf S m₁ hm) n) hG Un ∧
          RegularField (oldSeq (reblockOf S m₁ hm) n) hG Un
            (B₃ * (2 * ((S.L : ℝ) ^ (2 : ℕ) * (B₃ * D.ε₁)) + 8 * b))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, B ν z ∈ G.lieC) → ‖B‖ ≤ a₈ →
        ‖pairForm1 (aC (oldSeq (reblockOf S m₁ hm) n))
          (retainedCriticalLiftOne (S := oldSeq (reblockOf S m₁ hm) n) hG D.U
            (constraintRowL (reblockOf S m₁ hm) n (Bprime σ B)))
          (current (aC (oldSeq (reblockOf S m₁ hm) n)) hG D.U)‖ ≤ C * ‖B‖ ^ 2 := by
  classical
  -- the constants, in the order of choices
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  have hh : 1 ≤ hS R₀ := by have := SequenceAverages.L_eq R₀; omega
  obtain ⟨mReg, hRegular⟩ := RetainedVariational.retained_critical_regular_at_least R₀ hG hGc hconn
  obtain ⟨a₃, m_ch, ha₃, hside⟩ := delta2_symm_side hG hGc hconn R₀.L hL3
  obtain ⟨m₁, R₁, ρs, c₄, cBox, Cpf, c₅, a₅, cb, CJ, B₅, C₃, a₄, B_H, C₆, hM, h21, hCpf, hB₅, hCJ, ha₄, hBH,
    hNear, hOrbitT⟩ := RetainedVariational.retained_minimal_orbit_nearbyF_at_least R₀ hG (max mReg (max m_ch 1)) hGc hconn
  obtain ⟨R₂, aV0, aV1, B₃, hR₁₂, hρ₂, haV0, haV1, hB₃, h2B, haV0c4, -, hbox0, h5c, hLreg, hcb2, h1024, hc4,
    hOrbM⟩ := hOrbitT (hRegular m₁ R₁ (le_of_max_le_left hM))
  have hOrb := fun S h1 h2 h3 h4 V hV ε₁ e f g => (hOrbM S h1 h2 h3 h4 V hV ε₁ e f g).1
  obtain ⟨εR, hεR, hRegR⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc (hS R₀) hh
  obtain ⟨cP, hcP, hPlaqData⟩ := regularData_of_plaq G hGc (hS R₀) hh
  set Lr' : ℝ := (R₀.L : ℝ) with hLr'
  have hL1 : (1 : ℝ) ≤ Lr' := by rw [hLr']; exact_mod_cast R₀.Lpos
  have hL0 : (0 : ℝ) < Lr' := by linarith
  have hc₄ : 0 < c₄ := by
    have h := haV0.trans_le haV0c4
    exact (div_pos_iff_of_pos_right (by positivity)).1 h
  have ha₅ : 0 < a₅ := by
    have h1 : 0 < 2 * (((R₀.L ^ m₁ : ℕ) : ℝ) + 1) * Cpf * aV0 := by positivity
    exact h1.trans_le (h5c.trans (min_le_right _ _))
  have hCpf0 : (0 : ℝ) < Cpf := by linarith
  set εs : ℝ := min (aV1 / (4 * Lr' ^ 2 * B₃)) (min (εR / (Lr' ^ 2 * B₃)) (min (cP / (Lr' ^ 2 * B₃))
    (a₃ / (Lr' ^ m₁ * Cpf * B₃)))) with hεs
  have hεs0 : 0 < εs := by
    rw [hεs]
    refine lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  set a₈ : ℝ := min (aV1 / 16) (min (1 / 2) (min a₅ (min (a₄ / (B_H + 1))
    (a7 (hS R₀) rM / (2 + 4 * Lr (hS R₀) ^ 3 * Cul (hS R₀) rM))))) with ha₈
  have hCul : 0 ≤ Cul (hS R₀) rM := by unfold Cul; positivity
  have hLrp := Lr_pos (hS R₀)
  have ha70 := a7_pos (h := hS R₀) hrM
  have ha₈0 : 0 < a₈ := by
    rw [ha₈]
    refine lt_min (by positivity) (lt_min (by norm_num) (lt_min ha₅ (lt_min (by positivity) (by positivity))))
  have hBa : B_H * a₈ ≤ a₄ := by
    have h1 : a₈ ≤ a₄ / (B_H + 1) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have h := (le_div_iff₀ (by linarith only [hBH] : (0 : ℝ) < B_H + 1)).1 h1
    linarith only [h, ha₈0]
  refine ⟨m₁, R₂, aV0, aV1, B₃, εs, a₈, Cpf, a₄, B_H, C₆, a₅, B₅, haV1, hB₃, hεs0, ha₈0, ha₄, hBH.le,
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), hBa,
    stepDataExist_of_orbit hG hGc hconn R₀ haV0 haV1 hB₃ hεs0 hOrb, ?_⟩
  intro S n hm hSL hn hR₂ h10 hΩ2 hW D r hLog hrMG σ hσV hσc hσb hreal
  -- the sequence regarded with the block size `M₁`
  set S₁ := reblockOf S m₁ hm with hS₁
  set T := oldSeq S₁ n with hT
  have hhS : hS S = hS R₀ := hS_eq_of_L hSL
  have hLS : (S.L : ℝ) = Lr' := by rw [hLr']; exact_mod_cast hSL
  have hLpos : 0 < S.L := S.Lpos
  have hmT : 1 ≤ S.mT := S.one_le_mT
  have hh1 : 1 ≤ hS S := hhS ▸ hh
  have hRR : S₁.R * S₁.L ^ S₁.mM = S.R * S.L ^ S.mM := by
    show S.R * S.L ^ (S.mM - m₁) * S.L ^ m₁ = S.R * S.L ^ S.mM
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  have h21S : 21 * S.L ≤ S₁.R := by rw [hSL]; exact h21.trans (hR₁₂.trans hR₂)
  have hRle : S₁.R ≤ S.R * S.L ^ S.mM := by
    rw [← hRR]; exact Nat.le_mul_of_pos_right _ (pow_pos hLpos _)
  have hRM4S : 4 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hRM2 : 2 * S₁.L ≤ S₁.R * S₁.L ^ S₁.mM := by rw [hRR]; show 2 * S.L ≤ _; omega
  have hRM4 : 4 * S₁.L ≤ S₁.R * S₁.L ^ S₁.mM := by rw [hRR]; exact hRM4S
  have h10m : 10 * S.L ^ m₁ < S.L ^ S.mT :=
    lt_of_le_of_lt (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hLpos hm)) h10
  -- the regularity constant `α = B₃ε₁`
  set α := B₃ * D.ε₁ with hα
  have hε0 := D.ε₁_nonneg
  have hB0 : (0 : ℝ) < B₃ := by linarith
  have hα0 : 0 ≤ α := by positivity
  have hεs1 : D.ε₁ ≤ εs := D.ε₁_BF
  have hα4 : 4 * α ≤ aV1 := by have := D.ε₁_small; rw [hα]; linarith only [this]
  have haV1V0 : aV1 ≤ aV0 := by
    have := mul_le_mul_of_nonneg_right hB₃ haV1.le
    linarith only [this, h2B, haV1]
  have hαV0 : α ≤ aV0 := by linarith only [hα4, haV1V0, hα0]
  have hεs_a : D.ε₁ ≤ aV1 / (4 * Lr' ^ 2 * B₃) := hεs1.trans (min_le_left _ _)
  have hεs_R : D.ε₁ ≤ εR / (Lr' ^ 2 * B₃) := hεs1.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hεs_c : D.ε₁ ≤ cP / (Lr' ^ 2 * B₃) :=
    hεs1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hεs_3 : D.ε₁ ≤ a₃ / (Lr' ^ m₁ * Cpf * B₃) :=
    hεs1.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hrep : 4 * Lr' ^ 2 * α ≤ aV1 := by
    have := (le_div_iff₀ (by positivity)).1 hεs_a; rw [hα]; linarith only [this]
  have hLαR : Lr' ^ 2 * α ≤ εR := by
    have := (le_div_iff₀ (by positivity)).1 hεs_R; rw [hα]; linarith only [this]
  have hLαc : Lr' ^ 2 * α ≤ cP := by
    have := (le_div_iff₀ (by positivity)).1 hεs_c; rw [hα]; linarith only [this]
  have hLα3 : Lr' ^ m₁ * (Cpf * α) ≤ a₃ := by
    have := (le_div_iff₀ (by positivity)).1 hεs_3; rw [hα]; linarith only [this]
  -- the bound `a₈`
  have ha₈1 : a₈ ≤ aV1 / 16 := min_le_left _ _
  have ha₈h : a₈ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hb5 : a₈ ≤ a₅ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have ha₈4 : a₈ ≤ a₄ / (B_H + 1) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ha₈7 : a₈ ≤ a7 (hS R₀) rM / (2 + 4 * Lr (hS R₀) ^ 3 * Cul (hS R₀) rM) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hblog : a₈ < Real.log 2 := lt_of_le_of_lt ha₈h (by have := Real.log_two_gt_d9; linarith only [this])
  have hb4 : B_H * a₈ ≤ a₄ := by
    have h := (le_div_iff₀ (by linarith only [hBH] : (0 : ℝ) < B_H + 1)).1 ha₈4
    linarith only [h, ha₈0]
  have hsum : Cpf * α + a₈ ≤ 2 * Cpf * aV1 := by
    have e1 := mul_le_mul_of_nonneg_left hα4 hCpf0.le
    have e2 := mul_le_mul_of_nonneg_right hCpf haV1.le
    have e3 : 0 ≤ Cpf * aV1 := by positivity
    linarith only [e1, e2, e3, ha₈1]
  have hs1 : (S₁.L : ℝ) * B₅ * (Cpf * α + a₈) < c₄ := by
    have hL' : (S₁.L : ℝ) = Lr' := hLS
    rw [hL']
    have h1 : Lr' * B₅ * (Cpf * α + a₈) ≤ Lr' * B₅ * (2 * Cpf * aV1) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    have h2 := hc4.trans (min_le_left _ _)
    linarith only [h1, h2, hc₄]
  have hs2 : (1 + 10 * B₅) * (Cpf * α + a₈) ≤ cb := by
    have h1 : (1 + 10 * B₅) * (Cpf * α + a₈) ≤ (1 + 10 * B₅) * (2 * Cpf * aV1) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith only [h1, hcb2]
  have hs3 : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * α + a₈) ≤ 1 := by
    have h1 : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * α + a₈) ≤ 512 * (B₅ + Real.sqrt N * Cpf) * (2 * Cpf * aV1) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    linarith only [h1, h1024]
  have hregL3 : (S₁.L : ℝ) ^ 3 * ((1 + CJ) * (1 + 10 * B₅) * (Cpf * α + a₈)) ≤ aV0 := by
    have hL' : (S₁.L : ℝ) = Lr' := hLS
    rw [hL']
    have h1 : Lr' ^ 3 * ((1 + CJ) * (1 + 10 * B₅) * (Cpf * α + a₈)) ≤
        Lr' ^ 3 * ((1 + CJ) * (1 + 10 * B₅) * (2 * Cpf * aV1)) := by gcongr
    linarith only [h1, hLreg]
  have hreg : (1 + CJ) * (1 + 10 * B₅) * (Cpf * α + a₈) ≤ aV0 := by
    have hL3' : (1 : ℝ) ≤ (S₁.L : ℝ) ^ 3 := by
      have hL' : (S₁.L : ℝ) = Lr' := hLS
      rw [hL']; exact one_le_pow₀ hL1
    have h0 : 0 ≤ (1 + CJ) * (1 + 10 * B₅) * (Cpf * α + a₈) := by positivity
    have h1 := mul_nonneg (sub_nonneg.2 hL3') h0
    linarith only [h1, hregL3]
  -- the regularity of `U_{n+1}` and the chart of the old sequence
  have hUS : RegularField S₁ hG D.U α := D.U_regular
  have hUG : LatticeKappa.IsGField G D.U := D.U_regular.1
  have hRegT : RegularField T hG D.U α := regularField_oldSeq hG S₁ n hUS
  have hTL : T.L = R₀.L := hSL
  have hTLr : (T.L : ℝ) = Lr' := hLS
  have hρ : max ρs (4 * (T.L : ℝ)) ≤ ((T.R * T.L ^ m₁ : ℕ) : ℝ) := by
    have e : T.R * T.L ^ m₁ = S.R * S.L ^ S.mM := hRR
    rw [e]
    apply max_le
    · refine hρ₂.trans ?_
      have hp : R₂ * R₀.L ^ m₁ ≤ S.R * S.L ^ S.mM := by
        rw [← hRR, ← hSL]; exact Nat.mul_le_mul_right _ hR₂
      exact_mod_cast hp
    · rw [hTLr, ← hLS]; exact_mod_cast hRM4S
  have hT10 : 10 * T.L ^ T.mM < T.L ^ T.mT := h10m
  have hM₁ : (((R₀.L ^ m₁ : ℕ) : ℝ)) = Lr' ^ m₁ := by rw [hLr']; push_cast; rfl
  have hbox : (20 * (T.L : ℝ) + 3 * R₁) * (T.L : ℝ) ^ m₁ * (T.L : ℝ) ^ 3 * α ≤ cBox := by
    rw [hTLr]
    have h1 : (20 * Lr' + 3 * R₁) * Lr' ^ m₁ * Lr' ^ 3 * α ≤ (20 * Lr' + 3 * R₁) * Lr' ^ m₁ * Lr' ^ 3 * aV0 :=
      mul_le_mul_of_nonneg_left hαV0 (by positivity)
    refine h1.trans ?_
    have h2 := hbox0
    simp only [hM₁] at h2
    exact h2
  have h5 : (((T.L ^ m₁ : ℕ) : ℝ) + 1) * Cpf * α ≤ a₅ := by
    have e : (((T.L ^ m₁ : ℕ) : ℝ)) = Lr' ^ m₁ := by push_cast; rw [hTLr]
    rw [e]
    have h2 := h5c.trans (min_le_right _ _)
    rw [hM₁] at h2
    have h1 : (Lr' ^ m₁ + 1) * Cpf * α ≤ (Lr' ^ m₁ + 1) * Cpf * aV0 :=
      mul_le_mul_of_nonneg_left hαV0 (by positivity)
    have h3 : 0 ≤ (Lr' ^ m₁ + 1) * Cpf * aV0 := by positivity
    linarith only [h1, h2, h3]
  have h4 : (T.L : ℝ) ^ 2 * α ≤ c₄ := by
    rw [hTLr]
    have h1 := (le_div_iff₀ (by positivity : (0 : ℝ) < Lr' ^ 2)).1 haV0c4
    have h2 := mul_le_mul_of_nonneg_left hαV0 (sq_nonneg Lr')
    linarith only [h1, h2]
  obtain ⟨hRW, hPair⟩ := hNear T hTL rfl hρ hT10 D.U α hα0 hRegT hbox h5 h4
  -- criticality for the old sequence
  have hCritT : CriticalField T hG D.U := critical_oldSeq hG S₁ hn hΩ2 hRM2 D.critical
  -- the symmetry of `Δ^{(2)}`
  have hm₁1 : 1 ≤ m₁ := le_of_max_le_right (le_of_max_le_right hM)
  have hmT2 : 2 ≤ S.mT := by
    by_contra hc
    have h1 : S.L ^ S.mT ≤ S.L ^ 1 := Nat.pow_le_pow_right hLpos (by omega)
    have h2 : S.L ^ 1 ≤ S.L ^ S.mM := Nat.pow_le_pow_right hLpos (hm₁1.trans hm)
    omega
  have hnl : ∀ l, 4 * hS T + 4 ≤ nn (hS T) T.mT T.k l := by
    intro l
    show 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l
    unfold nn
    rw [← SequenceAverages.L_eq]
    have h2 : S.L ^ 2 ≤ S.L ^ (S.mT + (S.k - l)) := Nat.pow_le_pow_right (by omega) (by omega)
    have hLe := SequenceAverages.L_eq S
    have hL3S := S.three_le_L
    nlinarith only [h2, hLe, hL3S]
  have hRW' : T.toDomSeq.RegWide G T.mM D.U (Cpf * α) Set.univ := fun j hj c s hc hZ => by
    obtain ⟨u, A, h1, h2, h3, -⟩ := hRW j hj c s hc hZ
    exact ⟨u, A, h1, h2, h3, fun h' => by cases h'⟩
  have hDT : ∀ (hM' : 12 ≤ T.L ^ T.mM) (hR' : 12 * T.L ≤ T.R),
      WalkBridge.GridDirichlet T hM' hR' (Set.univ : Set (Tor (ellT T.L T.mT))) := fun hM' hR' =>
    gridDirichlet_reblock (oldSeq S n) m₁ hm (retained_base_cells (S := oldSeq S n) hm) (Or.inl rfl) hM' hR'
  have hWT : T.IsWide (Set.univ : Set (Tor (ellT T.L T.mT))) := hW
  have h21T : 21 * T.L ≤ T.R := h21S
  have hsm : (T.L : ℝ) ^ T.mM * (Cpf * α) ≤ a₃ := by
    show (T.L : ℝ) ^ m₁ * (Cpf * α) ≤ a₃
    rw [hTLr]; exact hLα3
  have hΔ₂ := hside T hTL hT10 (le_of_max_le_left (le_of_max_le_right hM)) h21T hnl Set.univ hWT hDT D.U (Cpf * α) (by positivity)
    hUG hRW' hsm
  -- the averages of `U_{n+1}` are `G`-valued on the bonds of `Ω_n`
  have hRegR' : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) εR := hhS ▸ hRegR
  have hLαRS : (S.L : ℝ) ^ 2 * α ≤ εR := by rw [hLS]; exact hLαR
  have hAvgG : ∀ μ x, levelPoint S₁ n x ∈ S₁.Ω n ∨ levelPoint S₁ n (x + unit _ μ) ∈ S₁.Ω n →
      averaged S₁ D.U n μ x ∈ G.carrier := fun μ x hIn =>
    RetainedStraddlingRegularity.retained_average_mem_G_on_domain_bond S hG D.U hRegR' D.U_regular hα0 hLαRS
      hRM4S hn.le x μ hIn
  -- the orbit of `thm:minimiser` for the moved data
  have hLD : ∀ c, layerData S₁ D.U c ∈ G.carrier := fun c => by
    have e : layerData S D.U c = D.V c := congrFun D.minimal.1.2 c
    show layerData S D.U c ∈ G.carrier
    rw [e]; exact D.V_G c
  have hPlT : ∀ i μ ν x, μ ≠ ν → PlaqIn (T.ef ⁻¹' T.Ω i) μ ν x →
      hs ((plaq D.U μ ν x : Mat) - 1) ≤ α * (a0 T / sp T.L T.k i) ^ 2 := by
    intro i μ ν x hμν hP
    by_cases hi : i ≤ T.k
    · exact (hRegT.2 i hi).1 μ ν x hμν hP
    · exfalso
      have hi' : ¬ i ≤ S.k := hi
      have e : T.Ω i = ∅ := oldSeq_Ω_gt S₁ (by omega)
      have := hP.1
      rw [Set.mem_preimage, e] at this
      exact this
  have hhT : hS T = hS R₀ := hhS
  have hLαcT : (T.L : ℝ) ^ 2 * α ≤ cP := by rw [hTLr]; exact hLαc
  have hRM2T : 2 * T.L ≤ T.R * T.L ^ T.mM := hRM2
  have hDdata := hPlaqData T hhT hRM2T D.U hUG α hα0 hLαcT hPlT
  have hOrbMB : ∀ (B' : Form1 N (nn (hS S₁) S₁.mT S₁.k n)) (b : ℝ), b ≤ a₈ → (∀ μ x, B' μ x ∈ G.lie) →
      (∀ μ x, ‖B' μ x‖ ≤ b) →
      (∀ μ x, ¬ (levelPoint S₁ n x ∈ S₁.Ω (n + 1) ∨ levelPoint S₁ n (x + unit _ μ) ∈ S₁.Ω (n + 1)) →
        B' μ x = 0) →
      RetainedMinimalOrbitAt hG T R₀.L m₁ R₂ aV0 aV1 B₃ (2 * ((T.L : ℝ) ^ 2 * α) + 8 * b)
        (movedData S₁ n D.U B') InteriorSchauder.CI ∧
      RetainedMinimalCriticalAt hG T aV0 (movedData S₁ n D.U B') := by
    intro B' b hba hBl hb hsupp
    have hb00 : 0 ≤ b := (norm_nonneg _).trans (hb 0 0)
    have hBO : ∀ μ x, B' μ x ≠ 0 →
        levelPoint S₁ n x ∈ S₁.Ω (n + 1) ∨ levelPoint S₁ n (x + unit _ μ) ∈ S₁.Ω (n + 1) := by
      intro μ x h
      by_contra hc
      exact h (hsupp μ x hc)
    have hmv := regularData_moved hG S₁ hn hRM4 D.U hRegR' hUS hα0 hLαRS hDdata B' hBl hb
      (hba.trans (ha₈h.trans (by norm_num))) hBO
    have hVG : ∀ c, movedData S₁ n D.U B' c ∈ G.carrier := oldData_mem_G S₁ hn.le D.U B' hBl hLD hAvgG
    have hε0' : 0 ≤ 2 * ((T.L : ℝ) ^ 2 * α) + 8 * b := by positivity
    have hεV : 2 * ((T.L : ℝ) ^ 2 * α) + 8 * b ≤ aV1 := by rw [hTLr]; linarith only [hrep, ha₈1, hba]
    exact hOrbM T hTL rfl hR₂ hT10 (movedData S₁ n D.U B') hVG _ hε0' hεV hmv
  -- (a)–(c) and the last statement
  have hOrbB := fun B' a b c => (hOrbMB B' a₈ le_rfl a b c).1
  have hMCB := fun B' a b c => (hOrbMB B' a₈ le_rfl a b c).2
  obtain ⟨d, hfacts, hall⟩ := step_abc_gauge (S := S₁) D.V_G D.minimal hn hAvgG hPair hCritT hΔ₂ ha₄
    hblog hb5 hb4 hs1 hs2 hs3 hCpf0.le hB₅ hCJ hBH.le hreg hOrbB hMCB
  have ha8' : (2 + 4 * Lr (hS S₁) ^ 3 * Cul (hS S₁) rM) * a₈ ≤ a7 (hS S₁) rM := by
    show (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a₈ ≤ a7 (hS S) rM
    rw [hhS]
    have := (le_div_iff₀ (by positivity)).1 ha₈7
    linarith only [this]
  have hlast := action_fluctuation_last hGc (S := S₁) D.V_G D.minimal hn hΩ2 hRM2 hh1 hmT σ hσV hσc hσb hreal
    hLog hrM hrMG ha8' ha₈0 hAvgG hPair hCritT hΔ₂ ha₄ ha₈0 hblog hb5 hb4 hs1 hs2 hs3 hCpf0.le hα0 hB₅ hCJ
    hBH.le hregL3
  refine ⟨d, hfacts, fun B' a b c => (hall B' a b c).1, fun B' a b c => (hall B' a b c).2, ?_, hlast⟩
  -- a minimal configuration is critical, and lies on the orbit of the one of `thm:minimiser`
  intro B' b hba hBl hb hsupp Un hUn
  obtain ⟨⟨U₁, hU₁, -, hiff, -⟩, hMC⟩ := hOrbMB B' b hba hBl hb hsupp
  have hc : CriticalField T hG Un := hMC Un hUn
  obtain ⟨u, hu, -, hUu⟩ := (hiff Un).1 ⟨hUn.1, hUn.2.1, hc⟩
  refine ⟨hc, ?_⟩
  have hR := hU₁.gauge (AverageHolo.carrier_le_complexified G hGc hconn) u hu
  rw [← hUu] at hR
  exact hR

end

end RetainedUnit
end CoreLean
