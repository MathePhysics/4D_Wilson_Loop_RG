module

public import CoreLean.P3B13a
public import CoreLean.WalkSupport
public import CoreLean.RAF13
public import CoreLean.RAF6
public import CoreLean.RAF30
public import CoreLean.RAF33
public import CoreLean.StepDataExist

@[expose] public section

/-! # `prop:action-fluctuation`

**`prop:action-fluctuation`** in the setting of `def:step-setting`, for the old sequence regarded with the block size
`M₁ = L^{m₁}` (`S₁ = retainedBaseReblock S m₁`, the same domains with the block size `M₁`), with the constants of
`thm:minimiser` (`a^v₀, a^v₁, B₃, R₂`), of `thm:critical` (`C_pf, a₄, B_H, C₆`), a bound `a₈` of the fields and a range
`ε_*` of the regularity constant of the data, chosen in this order. For step data `D` with `ε₁ ≤ ε_*` and the coordinate
setting `σ` of `prop:unit-linearising`(iv): there is a chart `d` of `thm:critical` for the old sequence at
`(U_{n+1}, J(U_{n+1}))` such that
* for every `B'` with values in `𝔤`, `‖B'‖_∞ ≤ a₈`, vanishing off `𝖻(𝒪)`, and every minimal configuration `U_n` of the
  old sequence on the support `W` for the data with `e^{iB'}V^{(n)}` at scale `n`, (a)–(c) hold
  (`ActionFluctuationConclusion`, with the constraint field `𝔟 = ΛB'` and the action of the support);
* the last statement: `⟨H₁ΛCB̃, J⟩ = 0` for `B̃` with values in `𝔤^c`, so that `⟨H₁𝔟(B̃), J⟩` vanishes to the second order.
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

/-- **`prop:action-fluctuation`**, on a wide Dirichlet domain `Ω` and a support `W` of the step.

The constants are chosen in this order: `a^v₀, a^v₁, B₃` of the orbit theorem on supports, below the given number `ā` and above the given number `C`, the chart `C_pf, a₄, B_H, C₆,
a₅, B₅` of `thm:critical` at the block size `L^{m₁}`, and then the smallness `ε_*` of the data and `a₈` of the fluctuation
field. At the background `U = U_{n+1}` of the step data there is a chart `d` of the old sequence with the facts of
`thm:critical`, and for every `B'` on `𝖻(𝒪)` with values in `𝔤` and `|B'| ≤ a₈`, and every minimal configuration `U_n` on the
support for the moved data: the action of `U_n` is `eq:action-fluctuation`; `𝓗(ΛB')` has values in `𝔤`, and `U_n` is a gauge
transform of `e^{ia₀𝓗(ΛB')}U` on the support, by the principal admissible transformation if `U_n` is in the axial gauge
relative to `U`; `U_n` is critical and regular on the support. The linear part vanishes in the
coordinates `B̃`. -/
theorem action_fluctuation {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) {rM : ℝ} (hrM : 0 < rM) {ā : ℝ} (hā : 0 < ā) (C : ℝ) :
    ∃ (m₁ R₂ Nw : ℕ) (aV0 aV1 B₃ εs a₈ Cpf a₄ B_H C₆ a₅ B₅ : ℝ), 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < εs ∧ 0 < a₈ ∧
      0 < a₄ ∧ 0 ≤ B_H ∧ a₈ ≤ a₅ ∧ B_H * a₈ ≤ a₄ ∧ StepDataExist hG R₀.L aV0 aV1 B₃ εs ∧ OrbitBound ā C aV0 aV1 B₃ ∧
    ∀ (S : SeqDom) (n : ℕ) (hm : m₁ ≤ S.mM), S.L = R₀.L → n < S.k → R₂ ≤ (reblockOf S m₁ hm).R →
      10 * S.L ^ S.mM < S.L ^ S.mT → S.Ω (n + 2) = ∅ →
    ∀ (Ω : Set (Tor (ellT S.L S.mT))) (W : Set (Site (SequenceAverages.N0 S))), S.IsWide Ω →
      (∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) (((S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k 0) ∧
        Ω = ⋃ x ∈ C, cell (((S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k 0) x) →
    ∀ {mw RW : ℕ}, WalkFamilies.IsWalkSupport S n mw RW Ω W → Nw ≤ S.L ^ mw →
    ∀ D : StepData hG S aV0 aV1 B₃ εs W,
    ∀ {r : ℝ}, (∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie) →
      rM ≤ r / (16 * Lr (hS S)) →
    ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, σ.Vref = averaged S D.U n →
      (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) → σ.IsReal →
    ∃ d : @RetainedCriticalSolutionData N _ G (oldSeq (reblockOf S m₁ hm) n) hG D.U (Cpf * (B₃ * D.ε₁)) a₄ B_H C₆ Ω,
      ChartFacts d a₅ B₅ ∧
      (∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ a₈) →
        (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
        (∀ μ x, retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B') μ x ∈ G.lie) ∧
        ∀ Un : Config N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)),
          SupportedMinimalField (oldSeq (reblockOf S m₁ hm) n) hG W aV0 (movedData (reblockOf S m₁ hm) n D.U B')
            (restrictSupport (oldSeq (reblockOf S m₁ hm) n) W Un) →
          ActionFluctuationConclusion hG d W Un (constraintRowL (reblockOf S m₁ hm) n B') ∧
          ∃ w : Site (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)) → GLN, (∀ x, w x ∈ G.carrier) ∧
            (InAxialGauge (oldSeq (reblockOf S m₁ hm) n) .mean D.U Un → w = principalAdmissibleTransformation (oldSeq (reblockOf S m₁ hm) n) .mean D.U
              (expMul (aC (oldSeq (reblockOf S m₁ hm) n))
                (retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B')) D.U)) ∧
            restrictSupport (oldSeq (reblockOf S m₁ hm) n) W Un = restrictSupport (oldSeq (reblockOf S m₁ hm) n) W
              ((expMul (aC (oldSeq (reblockOf S m₁ hm) n))
                (retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B')) D.U).gauge w)) ∧
      (∀ (B' : Form1 N (nn (hS S) S.mT S.k n)) (b : ℝ), b ≤ a₈ → (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b) →
        (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
        ∀ Un : Config N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)),
          SupportedMinimalField (oldSeq (reblockOf S m₁ hm) n) hG W aV0 (movedData (reblockOf S m₁ hm) n D.U B')
            (restrictSupport (oldSeq (reblockOf S m₁ hm) n) W Un) →
          SupportedCriticalField (oldSeq (reblockOf S m₁ hm) n) hG W
            (restrictSupport (oldSeq (reblockOf S m₁ hm) n) W Un) ∧
          SupportedRegularField (oldSeq (reblockOf S m₁ hm) n) hG W
            (restrictSupport (oldSeq (reblockOf S m₁ hm) n) W Un)
            (B₃ * (2 * ((S.L : ℝ) ^ (2 : ℕ) * (B₃ * D.ε₁)) + 8 * b))) ∧
      ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, B ν z ∈ G.lieC) →
        linPart (S := oldSeq (reblockOf S m₁ hm) n) (Ω := Ω) hG D.U
          (constraintRowL (reblockOf S m₁ hm) n (σ.Cmap B)) = 0 := by
  classical
  -- the constants, in the order of choices
  have hL3 : 3 ≤ R₀.L := R₀.three_le_L
  have hh : 1 ≤ hS R₀ := by have := SequenceAverages.L_eq R₀; omega
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  obtain ⟨m', R₂o, aV0, aV1, B₃, haV0, haV1, hB₃, hbd, hOrb⟩ := exists_supportedOrbitAt hG hGc hconn R₀ hā C
  obtain ⟨P, m₁, R₁, -, -, -, -, -, -, -, -, -, hmm, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨ρ, c, Cpf, a₄, B_H, C₆, a₅, B₅, hc, hCpf, ha₄, hBH, -, ha₅, hB₅, hChart⟩, -⟩ :=
    retained_critical_supported_uniform_with_chart_facts R₀ hG hGc hconn m'
  obtain ⟨cs, Cs, hcs, hCs, hMove⟩ := exists_moved_configuration hG hGc hconn R₀.L hL3
  obtain ⟨cs', Cs', hcs', hCs', hZero⟩ := lift_current_Cmap_zero_real hG hGc hconn R₀.L hL3
  obtain ⟨εR, hεR, hRegR⟩ := RetainedRegionalRegularAverages.retained_regional_regular_averages G hGc (hS R₀) hh
  obtain ⟨cP, hcP, hPlaqData⟩ := supported_regular_data_of_plaq G hGc (hS R₀) hh
  obtain ⟨ℓ, hℓ⟩ : ∃ x : ℝ, x = (R₀.L : ℝ) := ⟨_, rfl⟩
  have hL1 : (1 : ℝ) ≤ ℓ := by rw [hℓ]; exact_mod_cast R₀.Lpos
  have hL0 : (0 : ℝ) < ℓ := zero_lt_one.trans_le hL1
  have hCpf0 : (0 : ℝ) < Cpf := zero_lt_one.trans_le hCpf
  have hB₃0 : (0 : ℝ) < B₃ := zero_lt_one.trans_le hB₃
  have hCs0 : (0 : ℝ) < Cs := zero_lt_one.trans_le hCs
  have hCs0' : (0 : ℝ) < Cs' := zero_lt_one.trans_le hCs'
  obtain ⟨K, hK⟩ : ∃ x : ℝ, x = 1 + B₅ * Cpf := ⟨_, rfl⟩
  have hK0 : 0 < K := by rw [hK]; positivity
  -- the bound of the size of the moved configuration
  obtain ⟨cT, hcT0, hcT1, hcT2, hcT3, hcT4⟩ : ∃ cT : ℝ, 0 < cT ∧ cT ≤ cs ∧ Cs * cT ≤ aV0 ∧ cT ≤ cs' ∧
      ℓ ^ 3 * (Cs' * cT) ≤ aV0 := by
    refine ⟨min cs (min (aV0 / Cs) (min cs' (aV0 / (ℓ ^ 3 * Cs')))), by positivity, min_le_left _ _, ?_,
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_⟩
    · have h := (le_div_iff₀ hCs0).1 ((min_le_right cs _).trans (min_le_left (aV0 / Cs) (min cs' (aV0 / (ℓ ^ 3 * Cs')))))
      linarith only [h]
    · have h := (le_div_iff₀ (by positivity : 0 < ℓ ^ 3 * Cs')).1 ((min_le_right cs _).trans
        ((min_le_right (aV0 / Cs) _).trans (min_le_right cs' (aV0 / (ℓ ^ 3 * Cs')))))
      linarith only [h]
  -- the regularity constant `α = B₃ε₁`
  obtain ⟨αs, hαs0, hα1, hα2, hα3, hα4, hα5, hα6⟩ : ∃ αs : ℝ, 0 < αs ∧ αs * (4 * ℓ ^ 2) ≤ aV1 ∧ αs * ℓ ^ 2 ≤ εR ∧
      αs * ℓ ^ 2 ≤ cP ∧ αs ≤ c ∧ αs * ((ℓ ^ m₁ + 1) * Cpf) ≤ a₅ ∧ αs * (2 * K) ≤ cT := by
    refine ⟨min (aV1 / (4 * ℓ ^ 2)) (min (εR / ℓ ^ 2) (min (cP / ℓ ^ 2) (min c (min (a₅ / ((ℓ ^ m₁ + 1) * Cpf))
      (cT / (2 * K)))))), by positivity, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact (le_div_iff₀ (by positivity)).1 (min_le_left _ _)
    · exact (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_left _ _))
    · exact (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    · exact (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
    · exact (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  -- the bound `a₈` of the fluctuation field
  obtain ⟨a₈, ha₈0, h81, h82, h83, h84, h85, h86⟩ : ∃ a₈ : ℝ, 0 < a₈ ∧ a₈ ≤ aV1 / 16 ∧ a₈ ≤ 1 / 2 ∧ a₈ ≤ a₅ ∧
      B_H * a₈ ≤ a₄ ∧ a₈ ≤ cs ∧ B₅ * a₈ ≤ cT / 2 := by
    refine ⟨min (aV1 / 16) (min (1 / 2) (min a₅ (min (a₄ / B_H) (min cs (cT / (2 * (B₅ + 1))))))), by positivity,
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)), ?_,
      (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _)))), ?_⟩
    · have h := (le_div_iff₀ hBH).1 ((min_le_right (aV1 / 16) _).trans ((min_le_right (1 / 2) _).trans
        ((min_le_right a₅ _).trans (min_le_left (a₄ / B_H) (min cs (cT / (2 * (B₅ + 1))))))))
      linarith only [h]
    · have hx : 0 < min (aV1 / 16) (min (1 / 2) (min a₅ (min (a₄ / B_H) (min cs (cT / (2 * (B₅ + 1))))))) := by positivity
      have h := (le_div_iff₀ (by positivity : 0 < 2 * (B₅ + 1))).1 ((min_le_right (aV1 / 16) _).trans
        ((min_le_right (1 / 2) _).trans ((min_le_right a₅ _).trans ((min_le_right (a₄ / B_H) _).trans
          (min_le_right cs (cT / (2 * (B₅ + 1))))))))
      linarith only [h, hx]
  refine ⟨m₁, max R₂o (max ⌈ρ⌉₊ (21 * R₀.L)), max ((24 + 5 * R₁) * R₀.L ^ m₁) (max (R₂o * R₀.L ^ m') 3), aV0, aV1, B₃,
    αs / B₃, a₈, Cpf, a₄, B_H, C₆, a₅, B₅, haV1, hB₃, by positivity, ha₈0, ha₄, hBH.le, h83, h84,
    stepDataExist_of_orbit hG hGc hconn R₀ haV0 haV1 hB₃ (by positivity) hOrb, hbd, ?_⟩
  intro S n hm hSL hn hR₂ h10 hΩ2 Ω W hWide hcells mw RW hSup hNw
  -- the support as the set of the fine sites over a set of the torus
  have hΩW : S.ef ⁻¹' Ω ⊆ W := fun x hx => hSup.near_domain x (S.ef x) hx (by
    rw [dist_self]
    have := Lattices.sp_pos (k := S.k) S.Lpos 0
    positivity)
  obtain ⟨Wt, rfl, hWt⟩ : ∃ Wt : Set (Tor (ellT S.L S.mT)), S.ef ⁻¹' Wt = W ∧ ∀ x ∉ Wt, ∃ z, S.ef z = x ∧ z ∉ W :=
    ⟨WalkFamilies.latSupport S W, Set.ext fun _ => WalkFamilies.ef_mem_latSupport,
      fun x hx => by
        by_contra h
        push Not at h
        exact hx fun z hz => h z hz⟩
  intro D r hLog hrMG σ hσV hσc hσb hreal
  -- the sequence with the block size `L^{m₁}`
  obtain ⟨S₁, hS₁⟩ : ∃ S₁, S₁ = reblockOf S m₁ hm := ⟨_, rfl⟩
  have hhS : hS S = hS R₀ := hS_eq_of_L hSL
  have hLS : (S.L : ℝ) = ℓ := by rw [hℓ]; exact_mod_cast hSL
  have hLpos : 0 < S.L := S.Lpos
  have hmT : 1 ≤ S.mT := S.one_le_mT
  have hRR : S.R * S.L ^ (S.mM - m₁) * S.L ^ m₁ = S.R * S.L ^ S.mM := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm]
  have hR₂' : max R₂o (max ⌈ρ⌉₊ (21 * R₀.L)) ≤ S.R * S.L ^ (S.mM - m₁) := hR₂
  have hRo : R₂o ≤ S.R * S.L ^ (S.mM - m₁) := (le_max_left _ _).trans hR₂'
  have hRle : S.R * S.L ^ (S.mM - m₁) ≤ S.R * S.L ^ S.mM := by
    rw [← hRR]; exact Nat.le_mul_of_pos_right _ (pow_pos hLpos _)
  have hRρ : ρ ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) :=
    (Nat.le_ceil ρ).trans (Nat.cast_le.2 (((le_max_left _ _).trans (le_max_right _ _)).trans (hR₂'.trans hRle)))
  have hR21 : 21 * S.L ≤ S.R * S.L ^ S.mM := by
    have h := ((le_max_right _ _).trans (le_max_right _ _)).trans (hR₂'.trans hRle)
    omega
  have hRM4 : 4 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hRM2 : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hRM4₁ : 4 * S₁.L ≤ S₁.R * S₁.L ^ S₁.mM := by
    subst hS₁; exact hRM4.trans_eq hRR.symm
  have hRM2₁ : 2 * S₁.L ≤ S₁.R * S₁.L ^ S₁.mM := by
    subst hS₁; exact hRM2.trans_eq hRR.symm
  subst hS₁
  -- the size of the support
  have hN1 : (24 + 5 * R₁) * S.L ^ m₁ ≤ S.L ^ mw := by rw [hSL] at hNw ⊢; exact (le_max_left _ _).trans hNw
  have hN2 : R₂o * S.L ^ m' ≤ S.L ^ mw := by
    rw [hSL] at hNw ⊢; exact ((le_max_left _ _).trans (le_max_right _ _)).trans hNw
  have hN3 : 3 ≤ S.L ^ mw := ((le_max_right _ _).trans (le_max_right _ _)).trans hNw
  have hD3 : ∀ x, ∀ y ∈ S.ef ⁻¹' Ω, dist (S.ef x) (S.ef y) ≤ 3 * sp S.L S.k 0 → x ∈ S.ef ⁻¹' Wt := fun x y hy hd =>
    hSup.near_domain x (S.ef y) hy (hd.trans (by
      have h1 : (3 : ℝ) ≤ ((S.L ^ mw : ℕ) : ℝ) := by exact_mod_cast hN3
      have h2 := mul_le_mul_of_nonneg_right h1 (Lattices.sp_pos (k := S.k) S.Lpos 0).le
      have h3 : (0 : ℝ) ≤ 3 * sp S.L S.k 0 := mul_nonneg zero_le_three (Lattices.sp_pos S.Lpos 0).le
      have h4 : (1 : ℝ) ≤ 2 * ((RW : ℝ) + 12) := by have : (0 : ℝ) ≤ RW := Nat.cast_nonneg _; linarith only [this]
      exact h2.trans (le_mul_of_one_le_left (h3.trans h2) h4)))
  have hW3 : ∀ x, ∀ y ∈ S.Ω 1, dist (S.ef x) y ≤ 3 * sp S.L S.k 1 → x ∈ S.ef ⁻¹' Wt := fun x y hy hd => hΩW (by
    rcases hWide with h | h
    · rw [h]; trivial
    · exact h _ ⟨y, hy, hd.trans (mul_le_mul_of_nonneg_right (by norm_num) (Lattices.sp_pos S.Lpos 1).le)⟩)
  have hWc : SupportCollar S (S.ef ⁻¹' Wt) := supportCollar_of_three hW3
  have hWcT : SupportCollar (oldSeq S n) (S.ef ⁻¹' Wt) := fun x y hy hd => by
    by_cases h1n : 1 ≤ n
    · rw [oldSeq_Ω_le S h1n] at hy; exact hWc x y hy hd
    · rw [oldSeq_Ω_gt S (by omega)] at hy; exact hy.elim
  -- the background
  obtain ⟨α, hα⟩ : ∃ x : ℝ, x = B₃ * D.ε₁ := ⟨_, rfl⟩
  have hα0 : 0 ≤ α := by rw [hα]; exact mul_nonneg hB₃0.le D.ε₁_nonneg
  have hαs : α ≤ αs := by
    have h := (le_div_iff₀ hB₃0).1 D.ε₁_BF
    rw [hα]; linarith only [h]
  have hUG := D.U_G
  have hUr : RetainedBaseFieldBounds (S := S) hG (S.ef ⁻¹' Wt) D.U α := by rw [hα]; exact D.field_bounds
  have hUrT : RetainedBaseFieldBounds (S := oldSeq S n) hG (S.ef ⁻¹' Wt) D.U α :=
    WalkFamilies.baseFieldBounds_oldSeq hG S n hUr
  have hcritT : CriticalField (oldSeq S n) hG D.U := critical_oldSeq hG S hn hΩ2 hRM2 (D.critical_of_collar hWc hRM2)
  have hext : retainedBaseGaugeExtension (S := oldSeq S n) (S.ef ⁻¹' Wt) D.U = D.U := by
    funext μ x
    unfold retainedBaseGaugeExtension
    split_ifs with h
    · rfl
    · exact (D.U_outside μ x h).symm
  have hℓ2 : 0 < ℓ ^ 2 := by positivity
  have hLα : (S.L : ℝ) ^ 2 * α ≤ αs * ℓ ^ 2 := by
    rw [hLS, mul_comm]; exact mul_le_mul_of_nonneg_right hαs hℓ2.le
  -- the chart at the background
  have hd : ∃ d : @RetainedCriticalSolutionData N _ G (oldSeq (reblockOf S m₁ hm) n) hG D.U (Cpf * α) a₄ B_H C₆ Ω,
      ChartFacts d a₅ B₅ := by
    have h := hChart (oldSeq (reblockOf S m₁ hm) n) hSL rfl (by
        refine hRρ.trans_eq ?_
        exact congrArg _ hRR.symm)
      (by
        show (16 : ℝ) ≤ 2 * (S.L : ℝ) ^ S.mT
        have h1 : 1 ≤ S.L ^ S.mM := Nat.one_le_pow _ _ hLpos
        have h2 : (8 : ℝ) ≤ (S.L : ℝ) ^ S.mT := by exact_mod_cast (by omega : 8 ≤ S.L ^ S.mT)
        linarith only [h2])
      (by
        exact (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hLpos hm)).trans_lt h10)
      Ω (WalkFamilies.isWide_oldSeq n hWide)
      (fun x y hy hx => retained_nested_wide_margin (S := oldSeq S n) Ω (WalkFamilies.isWide_oldSeq n hWide) y hy (S.ef x) hx) hcells
      (S.ef ⁻¹' Wt) (hSup.neighbourhood hN1) D.U α hα0 (hαs.trans hα4) (fun i x _ => hUG i x) hUrT
    dsimp only at h
    rw [show retainedBaseGaugeExtension (S := oldSeq (reblockOf S m₁ hm) n) (S.ef ⁻¹' Wt) D.U = D.U from hext] at h
    obtain ⟨⟨d, hf⟩, -⟩ := h (by
      rw [← hℓ]
      have h1 := mul_le_mul_of_nonneg_right hαs (by positivity : 0 ≤ (ℓ ^ m₁ + 1) * Cpf)
      linarith only [h1, hα5])
    exact ⟨d, ⟨hf, hcritT, WalkFamilies.isWide_oldSeq n hWide, hRM2₁⟩⟩
  rw [← hα]
  obtain ⟨d, hd⟩ := hd
  -- the size of the moved configuration
  have hsz (b : ℝ) (hb : b ≤ a₈) : α + B₅ * (Cpf * α + b) ≤ cT := by
    have h1 := mul_le_mul_of_nonneg_right hαs (by positivity : 0 ≤ 2 * K)
    have h2 := mul_le_mul_of_nonneg_left hb hB₅
    have h3 : α + B₅ * (Cpf * α + b) = α * K + B₅ * b := by rw [hK]; ring
    rw [h3]; linarith only [h1, h2, hα6, h86]
  -- the data of the background and of the moved field
  have hPC := parentChart_of_support hG hW3 (hhS ▸ hRegR) hUG hUr hα0 (hLα.trans hα2) hRM4
  have hDdata : SupportedRegularData (oldSeq S n) (S.ef ⁻¹' Wt) (layerData (oldSeq S n) D.U)
      (2 * ((S.L : ℝ) ^ 2 * α)) :=
    hPlaqData (oldSeq S n) hhS (S.ef ⁻¹' Wt) hWcT hRM2 D.U hUG α hα0 (hLα.trans hα3) (fun i μ ν x _ hP => by
      by_cases hi : i ≤ S.k
      · exact (hUrT i hi).1 μ ν x ⟨hP.1.symm, hP.2.1.symm, hP.2.2.1.symm, hP.2.2.2.symm⟩
      · have e : (oldSeq S n).Ω i = ∅ := oldSeq_Ω_gt S (by omega)
        have h := hP.1.1
        rw [Set.mem_preimage, e] at h
        exact h.elim)
  -- the orbit of the minimal configurations for the moved data
  have hm'M : m' ≤ S.mM := hmm.trans hm
  have hRR' : S.R * S.L ^ (S.mM - m') * S.L ^ m' = S.R * S.L ^ S.mM := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hm'M]
  have hcol : RetainedSupportWideCollar (oldSeq (reblockOf S m' hm'M) n) m' R₂o Wt := fun x hx y hy => by
    obtain ⟨z, rfl, hz⟩ := hWt x hx
    by_contra hle
    by_cases h1n : 1 ≤ n
    · refine hz (hSup.near_layer 1 le_rfl h1n z y ?_ ((not_lt.1 hle).trans ?_))
      · have e : (oldSeq S n).Ω 1 = S.Ω 1 := oldSeq_Ω_le S h1n
        rw [← e]; exact hy
      · have h1 : (R₂o : ℝ) * (S.L : ℝ) ^ m' ≤ ((S.L ^ mw : ℕ) : ℝ) := by exact_mod_cast hN2
        have h2 := mul_le_mul_of_nonneg_right h1 (Lattices.sp_pos (k := S.k) S.Lpos 1).le
        have h3 : (0 : ℝ) ≤ ((S.L ^ mw : ℕ) : ℝ) * sp S.L S.k 1 :=
          mul_nonneg (Nat.cast_nonneg _) (Lattices.sp_pos S.Lpos 1).le
        have h4 : (1 : ℝ) ≤ 2 * ((RW : ℝ) + 12) := by have : (0 : ℝ) ≤ RW := Nat.cast_nonneg _; linarith only [this]
        exact h2.trans (le_mul_of_one_le_left h3 h4)
    · have e : (oldSeq S n).Ω 1 = ∅ := oldSeq_Ω_gt S (by omega)
      have hy' : y ∈ (oldSeq S n).Ω 1 := hy
      rw [e] at hy'
      exact hy'
  have hRo' : R₂o ≤ S.R * S.L ^ (S.mM - m') :=
    hRo.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hLpos (by omega)))
  have h10' : 10 * S.L ^ m' < S.L ^ S.mT := (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right hLpos hm'M)).trans_lt h10
  have hmain : ∀ (B' : Form1 N (nn (hS S) S.mT S.k n)) (b : ℝ), b ≤ a₈ → (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      (∀ μ x, retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B') μ x ∈ G.lie) ∧
      ∀ Un : Config N (SequenceAverages.N0 S),
        SupportedMinimalField (oldSeq S n) hG (S.ef ⁻¹' Wt) aV0 (movedData S n D.U B')
          (restrictSupport (oldSeq S n) (S.ef ⁻¹' Wt) Un) →
        actionOn (oldSeq S n) (S.ef ⁻¹' Wt) Un = actionOn (oldSeq S n) (S.ef ⁻¹' Wt)
          (AverageHolo.moveC D.U (aC (oldSeq S n) •
            retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B'))) ∧
        (∃ w : Site (SequenceAverages.N0 S) → GLN, (∀ x, w x ∈ G.carrier) ∧
          (InAxialGauge (oldSeq S n) .mean D.U Un → w = principalAdmissibleTransformation (oldSeq S n) .mean D.U
            (AverageHolo.moveC D.U (aC (oldSeq S n) •
              retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B')))) ∧
          restrictSupport (oldSeq S n) (S.ef ⁻¹' Wt) Un = restrictSupport (oldSeq S n) (S.ef ⁻¹' Wt)
            ((AverageHolo.moveC D.U (aC (oldSeq S n) •
              retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B'))).gauge w)) ∧
        SupportedCriticalField (oldSeq S n) hG (S.ef ⁻¹' Wt) (restrictSupport (oldSeq S n) (S.ef ⁻¹' Wt) Un) ∧
        SupportedRegularField (oldSeq S n) hG (S.ef ⁻¹' Wt) (restrictSupport (oldSeq S n) (S.ef ⁻¹' Wt) Un)
          (B₃ * (2 * ((S.L : ℝ) ^ (2 : ℕ) * α) + 8 * b)) := by
    intro B' b hba hBl hb hsupp
    have hb0 : 0 ≤ b := (norm_nonneg _).trans (hb 0 0)
    have hsz' := hsz b hba
    obtain ⟨hAl, hFr, -, u, hu, hData, hXC, hup, hAx⟩ := hMove (reblockOf S m₁ hm) n hSL hRM4₁ hn.le (S.ef ⁻¹' Wt) Ω hWc hWide
      hΩW D.U α hα0 hUG hUrT (mul_nonneg hCpf0.le hα0) hB₅ d hd.conf B' b hb0 hb hBl hsupp (hba.trans h83) (hba.trans h85)
      (hsz'.trans hcT1)
    refine ⟨hAl, fun Un hUn => ?_⟩
    have hFG : LatticeKappa.IsGField G (AverageHolo.moveC D.U (aC (oldSeq S n) •
        retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B'))) := fun μ x => G.carrier.mul_mem
      (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hAl μ x) (a0 S))) (hUG μ x)
    have hF0 : RetainedBaseFieldBounds (S := oldSeq S n) hG (S.ef ⁻¹' Wt) (AverageHolo.moveC D.U (aC (oldSeq S n) •
        retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B'))) aV0 :=
      plaquette_base_bounds_mono (S := oldSeq S n) hG _ _ ((mul_le_mul_of_nonneg_left hsz' hCs0.le).trans hcT2) hFr
    have hVG : ∀ c, movedData S n D.U B' c ∈ G.carrier := oldData_mem_G S hn.le D.U B' hBl
      (fun c => hPC.layerData_mem c) (fun μ x hIn => hPC.bond hn.le x μ hIn)
    have hreg := regularData_moved S hn hRM4 D.U hPC hDdata B' hBl hb (hba.trans (h82.trans (by norm_num)))
      (fun μ x h => by_contra fun hc => h (hsupp μ x hc))
    have hO := hOrb (oldSeq (reblockOf S m' hm'M) n) hSL rfl hRo' h10' Wt hcol (movedData S n D.U B') hVG
      (2 * ((S.L : ℝ) ^ 2 * α) + 8 * b) (by positivity) (by linarith only [hLα, hα1, hba, h81]) hreg
    obtain ⟨e1, ⟨w, hw, hwu, hg⟩, e3⟩ := supported_orbit_of_critical (S := oldSeq (reblockOf S m' hm'M) n) hComplex hO hWcT
      (hRM2.trans_eq hRR'.symm) hFG hF0 hu hData hXC hAx hUn
    exact ⟨e1, ⟨w, hw, fun h => ((hwu h).trans hup).trans
      (principalAdmissibleTransformation_reblock S n m₁ hm (retained_base_cells hm) .mean D.U _), hg⟩, e3⟩
  refine ⟨d, hd, fun B' hBl hb hsupp => ?_, fun B' b hba hBl hb hsupp Un hUn =>
    ((hmain B' b hba hBl hb hsupp).2 Un hUn).2.2, fun B hB => ?_⟩
  · -- the action and the gauge transform
    obtain ⟨hAl, h⟩ := hmain B' a₈ le_rfl hBl hb hsupp
    refine ⟨hAl, fun Un hUn => ?_⟩
    obtain ⟨hA, ⟨w, hw, hwu, hg⟩, -⟩ := h Un hUn
    have hrl : ∀ c : retainedLayerBonds (oldSeq (reblockOf S m₁ hm) n) Ω,
        constraintRowL (reblockOf S m₁ hm) n B' c ∈ G.lie := fun c => by
      rw [show constraintRowL (reblockOf S m₁ hm) n B' c = _ from constraintRowL_apply (reblockOf S m₁ hm) n B' c]
      split_ifs
      · rw [← Complex.ofReal_inv]; exact G.smul_mem_lie (hBl _ _) _
      · exact G.zero_mem_lie
    have hrn := constraintRowL_norm_le (reblockOf S m₁ hm) (n := n) (Ω := Ω) B' ha₈0.le hb
    refine ⟨action_fluctuation_chart_d (S := oldSeq (reblockOf S m₁ hm) n) d hd.conf hd.crit_on hd.func hd.pot hd.cur hd.inv
      hd.fine hd.layer hd.wideDom hd.size hd.covQ hd.qlie hd.symm hd.fixedOne ha₄ hUG hD3 _ hrl (hrn.trans h83)
      ((mul_le_mul_of_nonneg_left hrn hBH.le).trans h84) hA, w, hw, fun h => ((hwu h).trans
        (principalAdmissibleTransformation_reblock S n m₁ hm (retained_base_cells hm) .mean D.U _).symm).trans
        (congrArg (principalAdmissibleTransformation (oldSeq (reblockOf S m₁ hm) n) .mean D.U)
          (expMul_eq_moveC (S := oldSeq (reblockOf S m₁ hm) n) D.U _)).symm, ?_⟩
    exact hg.trans (congrArg (fun V : Config N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)) =>
      restrictSupport (oldSeq (reblockOf S m₁ hm) n) (S.ef ⁻¹' Wt) (V.gauge w))
        (expMul_eq_moveC (S := oldSeq (reblockOf S m₁ hm) n) D.U _)).symm
  · -- the linear part
    have hx : α + B₅ * (Cpf * α) ≤ cT / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hαs (by positivity : 0 ≤ 2 * K)
      have h3 : α + B₅ * (Cpf * α) = α * K := by rw [hK]; ring
      rw [h3]; linarith only [h1, hα6]
    refine lift_current_Cmap_zero (S := reblockOf S m₁ hm) σ (fun X hX => ?_) B hB
    refine hZero (reblockOf S m₁ hm) n hSL hRM4₁ hn hΩ2 hmT (S.ef ⁻¹' Wt) Ω hWc hWide hD3 D.U α hα0 hUG hUrT aV0 D.V
      D.minimal_on σ hσV hσc hσb hreal hLog hrM hrMG (mul_nonneg hCpf0.le hα0) hB₅ ha₄ ha₅ d hd ?_ ?_ X hX
    · linarith only [hx, hcT0, hcT3]
    · have h1 := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ ℓ ^ 3 * Cs')
      have h2 : (0 : ℝ) < ℓ ^ 3 * (Cs' * cT) := by positivity
      show (S.L : ℝ) ^ 3 * (Cs' * (α + B₅ * (Cpf * α))) < aV0
      rw [hLS]
      linarith only [h1, h2, hcT4]

end

end RetainedUnit
end CoreLean
