module

public import CoreLean.RemEfReal
public import CoreLean.RemSmallRows
public import CoreLean.RetainedStraddlingRegularity
public import CoreLean.RetainedVariationalAveraging

@[expose] public section

/-! # The inputs of `prop:localised-action`(i) at a chart of `prop:action-fluctuation`

The proof of `prop:localised-action`(i) at the data of a step: the background `U = U_{n+1}` with its chart `d` of
`prop:action-fluctuation` (`ChartFacts`) and the coordinate setting `σ` with `V^{ref} = Mⁿ(U)`.
* `vref_isReal`: `V^{ref}` is a gauge field on the bonds of the setting (`retained_average_mem_G_on_domain_bond`);
* `goodAt_step`: `Mⁿ(U)` is good at the blocks of `Γ_{n+1}`, below a threshold on `L²α`
  (`variationalRowCharts_of_plaquettes` at the bond of the layer `Γ_{n+1}` which starts at `y`);
* `ChartFacts.fluct_inputs`: `𝖶` is holomorphic at `0` and vanishes to the third order there, the critical solution is
  holomorphic at `0`, and `E_f = E_g` (`eq:fluctuation-weight`) at the small `𝔤`-valued `A` (`potential_order_chart`,
  `EfF_real`);
* `ChartFacts.weight`: `eq:fluctuation-weight` at every real `A` where the action expansion holds;
* `rows_uniform`: the rows and `B'` are small with `g‖A‖`, uniformly in the sequence;
* `ChartFacts.min_inputs`: the facts on a minimal `U_n` of the old sequence for the moved data. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal
  CompressedInverse SequenceOperators ConcretePairing SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "logM" => (fun W : Matˣ => LogM (W : Mat))

/-- **The setting is real**: `V^{ref} = Mⁿ(U)` is a gauge field on `𝖻(𝒪)` and equal to the fixed field on the others. -/
theorem vref_isReal (S : SeqDom) (hG : G.LieInput) {n : ℕ} (hn : n < S.k) {rM : ℝ}
    (U : Config N (SequenceAverages.N0 S)) {ε α : ℝ}
    (hRegional : RetainedRegionalRegularAverages.RegionalAveragesAt G (hS S) ε)
    (hU : RegularField S hG U α) (hα : 0 ≤ α) (hαε : (S.L : ℝ) ^ (2 : ℕ) * α ≤ ε)
    (hRM : 4 * S.L ≤ S.R * S.L ^ S.mM)
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hV : σ.Vref = averaged S U n)
    (hσb : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n) : σ.IsReal := by
  intro b hb
  rcases hb with hb | hb
  · rw [hV]
    refine RetainedStraddlingRegularity.retained_average_mem_G_on_domain_bond S hG U hRegional hU hα hαε hRM hn.le
      b.2 b.1 ?_
    rcases (hσb b).1 hb with h | h
    · exact Or.inl (S.Ω_succ n h)
    · exact Or.inr (S.Ω_succ n h)
  · rw [σ.Vref_fixed b hb]
    exact σ.fixed_G b hb

/-- **`Mⁿ(U)` is good at the blocks of `Γ_{n+1}`** for a regular `U` with `L²α` small. -/
theorem goodAt_step (G : GaugeGroup N) (hG : G.LieInput) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (S : SeqDom), hS S = h → 2 * S.L ≤ S.R * S.L ^ S.mM →
      ∀ {n : ℕ}, n < S.k → S.Ω (n + 2) = ∅ →
      ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → (S.L : ℝ) ^ (2 : ℕ) * α ≤ δ → RegularField S hG U α →
      ∀ y : Site (nn (hS S) S.mT S.k (n + 1)), levelPoint S (n + 1) y ∈ S.Γ (n + 1) →
        GoodAt (averaged S U n) (up (hS S) S.mT S.k n y) (hS S) := by
  obtain ⟨δ, hδ, H⟩ := variationalRowCharts_of_plaquettes G hGc h hh
  refine ⟨δ, hδ, fun S hSh hRM n hn hΩ U α hα hαδ hU y hy => ?_⟩
  have hTL : levelPoint S (n + 1) y ∈ S.TL (n + 1) := hy.1.2
  let c : LBond S := ⟨(n + 1, levelPoint S (n + 1) y, 0), hn, hTL, Or.inl hy.1.1, hy.2, by
    show _ ∉ S.Ω (n + 1 + 1)
    rw [show n + 1 + 1 = n + 2 from rfl, hΩ]
    exact Set.notMem_empty _⟩
  have h1 : SFCov.QGood1 (hS S) S.mT S.k U (n + 1) 0 (crd S (n + 1) (levelPoint S (n + 1) y)) :=
    H S hSh hRM U α hα hαδ hU.1 (fun j hj => (hU.2 j hj).1) c
  rw [RetainedInteriorStraddling.levelCoordinates S hn] at h1
  exact h1.1

variable {hG : G.LieInput} {S : SeqDom} {n m₁ : ℕ} {hm : m₁ ≤ S.mM} {U : Config N (SequenceAverages.N0 (oldSeq S n))}
  {α₀ a₄ B_H C₆ a₅ B₅ : ℝ} {d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆}

/-- **The inputs of the fluctuation part at a chart** (see the module documentation). -/
theorem ChartFacts.fluct_inputs (hd : ChartFacts d a₅ B₅) (hGc : IsClosed G.mats) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅)
    (hBH : 0 ≤ B_H) {rM : ℝ} (hrM : 0 < rM) (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k)
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hσ : σ.IsReal) (hbO : ∀ b ∈ σ.bset, b ∈ bO S n) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrMG : rM ≤ r / (16 * Lr (hS S))) {C a₈ : ℝ} (ha₈ : 0 < a₈)
    (hRAF : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, B ν z ∈ G.lieC) → ‖B‖ ≤ a₈ →
      ‖pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq (reblockOf S m₁ hm) n) hG U
        (constraintRowL S n (Bprime σ B))) (current (aC (oldSeq S n)) hG U)‖ ≤ C * ‖B‖ ^ (2 : ℕ))
    (g : ℝ) :
    (AnalyticAt ℂ (Wfun hG d) 0 ∧ RetainedPotentialCubic (Wfun hG d)) ∧
      AnalyticAt ℂ (retainedCriticalSolution d) 0 ∧
      ∃ r₀ > 0, ∀ A : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, A μ x ∈ G.lie) → ‖A‖ < r₀ →
        EfF hG S n m₁ hm σ U d g A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n σ U (σ.Cmap ((g : ℂ) • A)) +
          ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A)) := by
  refine ⟨potential_order_chart hG d hd.conf hd.crit hd.pot hd.one ha₄, ?_, ?_⟩
  · refine (hd.sol 0 (fun c => (G.lieCSubmodule hG).zero_mem) ?_).1
    have h0 : retainedLinearisingLayerNorm (S := oldSeq (reblockOf S m₁ hm) n) Set.univ (fun _ => 1)
        (0 : retainedLayerBonds (oldSeq (reblockOf S m₁ hm) n) Set.univ → Mat) = 0 := by
      refine le_antisymm (Real.sSup_le ?_ le_rfl) (Real.sSup_nonneg ?_)
      · rintro _ ⟨c, rfl⟩; simp
      · rintro _ ⟨c, rfl⟩; simp
    rw [h0, mul_zero]
    exact ha₄.le
  set K := 2 * Lr (hS S) ^ (3 : ℕ) * Cul (hS S) rM with hKd
  have hK : 0 ≤ K := by
    have hL := Lr_pos (hS S)
    have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
    positivity
  have ha7 := a7_pos (h := hS S) hrM
  set b := min (a7 (hS S) rM / (2 + 2 * K)) a₈ with hb
  have hb0 : 0 < b := lt_min (by positivity) ha₈
  have hbK : (2 + 2 * K) * b ≤ a7 (hS S) rM := by
    have := min_le_left (a7 (hS S) rM / (2 + 2 * K)) a₈
    rwa [← hb, le_div_iff₀' (by positivity)] at this
  -- `‖B'(B)‖` is small with `B`
  have hq : Continuous fun A : Form1 N (nn (hS S) S.mT S.k n) =>
      (1 + K) * ‖(g : ℂ) • A‖ + K * ((1 + K) * ‖(g : ℂ) • A‖) ^ (2 : ℕ) := by fun_prop
  have hq' : Continuous fun A : Form1 N (nn (hS S) S.mT S.k n) =>
      B_H * ((1 + K) * ‖(g : ℂ) • A‖ + K * ((1 + K) * ‖(g : ℂ) • A‖) ^ (2 : ℕ)) := by fun_prop
  have hn : Continuous fun A : Form1 N (nn (hS S) S.mT S.k n) => ‖(g : ℂ) • A‖ := by fun_prop
  have e1 := hq.continuousAt.eventually_lt (x₀ := 0) continuousAt_const (by simpa using ha₅)
  have e2 := hq'.continuousAt.eventually_lt (x₀ := 0) continuousAt_const (by simpa using ha₄)
  have e3 := hn.continuousAt.eventually_lt (x₀ := 0) continuousAt_const (by simpa using hb0)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  refine ⟨r₀, hr₀, fun A hA hAn => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hball (show dist A 0 < r₀ by rwa [dist_zero_right])
  have hB := norm_Bprime_quad σ hh hmT hj hrM ((g : ℂ) • A) (by
    have h4 : (1 + K) * ‖(g : ℂ) • A‖ ≤ (2 + 2 * K) * b :=
      mul_le_mul (by linarith only [hK]) h3.le (norm_nonneg _) (by positivity)
    exact h4.trans hbK)
  refine EfF_real hG hGc S n m₁ hm σ U d hh hmT hj hrM hd hσ hLog hrMG (a8 := b) ?_ hbO (C := C) (a₈' := b) hb0 ?_
    (fun B hB hBn => hRAF B hB (hBn.trans (min_le_right _ _))) g A hA h3.le hBH (hB.trans h1.le)
    ((mul_le_mul_of_nonneg_left hB hBH).trans h2.le)
  · rw [show 4 * Lr (hS S) ^ 3 * Cul (hS S) rM = 2 * K by rw [hKd]; ring]
    exact hbK
  · exact (mul_le_mul_of_nonneg_right (by linarith only [hK]) hb0.le).trans hbK

/-- **`eq:fluctuation-weight`** at a chart, for the real `A` and a configuration `U_n` with the action of
`prop:action-fluctuation` at `𝔟 = ΛB'`. -/
theorem ChartFacts.weight (hd : ChartFacts d a₅ B₅) (hGc : IsClosed G.mats) {rM : ℝ} (hrM : 0 < rM) (hh : 1 ≤ hS S)
    (hmT : 1 ≤ S.mT) (hj : n < S.k) (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hσ : σ.IsReal)
    (hbO : ∀ b ∈ σ.bset, b ∈ bO S n) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrMG : rM ≤ r / (16 * Lr (hS S))) {C a₈ : ℝ} (ha₈ : 0 < a₈)
    (hRAF : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, B ν z ∈ G.lieC) → ‖B‖ ≤ a₈ →
      ‖pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq (reblockOf S m₁ hm) n) hG U
        (constraintRowL S n (Bprime σ B))) (current (aC (oldSeq S n)) hG U)‖ ≤ C * ‖B‖ ^ (2 : ℕ))
    (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) (hA : ∀ μ x, A μ x ∈ G.lie)
    (Un : Config N (SequenceAverages.N0 (oldSeq S n)))
    (hact : action Un = action U + (linPart (S := oldSeq (reblockOf S m₁ hm) n) hG U (constraintRowL S n (Bprime σ ((g : ℂ) • A))) +
      quadPart (S := oldSeq (reblockOf S m₁ hm) n) hG U (constraintRowL S n (Bprime σ ((g : ℂ) • A))) +
      Wfun hG d (constraintRowL S n (Bprime σ ((g : ℂ) • A))))) :
    -((g : ℂ) ^ 2)⁻¹ * (action Un - action U + gaugeFix S n σ.Vref (Bprime σ ((g : ℂ) • A))) +
        ((∑ c ∈ σ.cset, Jc σ hG (σ.Cmap ((g : ℂ) • A)) c) +
          ∑ b ∈ σ.bset, Complex.log (detC hG (Bprime σ ((g : ℂ) • A) b.1 b.2))) =
      -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * unitForm hG S n Set.univ U (current (aC (oldSeq S n)) hG U) σ (σ.Cmap ((g : ℂ) • A)) +
        fluctRemainder hG S n m₁ hm σ U d g A := by
  obtain ⟨hU, hsymm⟩ := hd.forms hj σ hbO
  have hgA : ∀ ν z, ((g : ℂ) • A) ν z ∈ G.lie := fun ν z => G.smul_mem_lie (hA ν z) g
  have hCg : ∀ ν z, σ.Cmap ((g : ℂ) • A) ν z ∈ G.lie := Cmap_mem_lie σ hh hmT hj hG hGc hσ hLog hrM hrMG hgA
  have hunit := hU (σ.Cmap ((g : ℂ) • A)) (fun ν z hb => Cmap_support σ _ hb) (fun ν z => G.lie_subset_lieC (hCg ν z))
  have hK : 0 < 1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cul (hS S) rM := by
    have hL := Lr_pos (hS S)
    have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
    positivity
  have hb0 : 0 < min (a7 (hS S) rM / (1 + 2 * Lr (hS S) ^ (3 : ℕ) * Cul (hS S) rM)) a₈ :=
    lt_min (div_pos (a7_pos hrM) hK) ha₈
  rw [liftOne_reblock hG S n m₁ hm U] at hRAF
  have hzero := lin_current_zero hG S σ hh hmT hj hrM U hb0
    ((mul_le_mul_of_nonneg_left (min_le_left _ _) hK.le).trans_eq (mul_div_cancel₀ _ hK.ne'))
    (fun B hB hBn => hRAF B hB (hBn.trans (min_le_right _ _))) ((g : ℂ) • A) (fun ν z => G.lie_subset_lieC (hgA ν z))
  exact fluctuation_weight_core hG S n m₁ hm σ U d g A Un hact hunit hzero hsymm

/-- **The rows and `B'` are small with `g‖A‖`, uniformly in the sequence**: for `η > 0` there is `ε > 0` which depends on
`h`, `r_M`, `G`, and `η`, such that for `‖B‖ < ε` the layer norm of `PΛB'(B)` and `‖B'(B)‖` are below `η` and
`(2 + 2K)‖B‖ ≤ a₇`. -/
theorem rows_uniform (hG : G.LieInput) (h : ℕ) (hh : 1 ≤ h) {rM : ℝ} (hrM : 0 < rM) {η : ℝ} (hη : 0 < η) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (S : SeqDom), hS S = h → 1 ≤ S.mT → ∀ {n : ℕ}, n < S.k →
      ∀ (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (B : Form1 N (nn (hS S) S.mT S.k n)), ‖B‖ < ε →
        (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖B‖ ≤ a7 (hS S) rM ∧ ‖Bprime σ B‖ < η ∧
        retainedLinearisingLayerNorm (S := oldSeq S n) Set.univ (fun _ => 1)
          (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG (constraintRowL S n (Bprime σ B))) < η := by
  set K := 2 * Lr h ^ 3 * Cul h rM with hKd
  set P := ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖
  have hK : 0 ≤ K := by
    have hL := Lr_pos h
    have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
    positivity
  have ha7 := a7_pos (h := h) hrM
  have e1 : ∀ᶠ x in 𝓝 (0 : ℝ), P * ((1 + K) * x + K * ((1 + K) * x) ^ 2) < η :=
    (show Continuous fun x : ℝ => P * ((1 + K) * x + K * ((1 + K) * x) ^ 2) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using hη)
  have e2 : ∀ᶠ x in 𝓝 (0 : ℝ), (1 + K) * x + K * ((1 + K) * x) ^ 2 < η :=
    (show Continuous fun x : ℝ => (1 + K) * x + K * ((1 + K) * x) ^ 2 by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using hη)
  have e3 : ∀ᶠ x in 𝓝 (0 : ℝ), (2 + 4 * Lr h ^ 3 * Cul h rM) * x < a7 h rM :=
    (show Continuous fun x : ℝ => (2 + 4 * Lr h ^ 3 * Cul h rM) * x by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using ha7)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (e1.and (e2.and e3))
  refine ⟨ε, hε, fun S hSh hmT n hj σ B hB => ?_⟩
  subst hSh
  obtain ⟨h1, h2, h3⟩ := hball (show dist ‖B‖ 0 < ε by rwa [Real.dist_0_eq_abs, abs_of_nonneg (norm_nonneg B)])
  have hB1 : (1 + K) * ‖B‖ ≤ a7 (hS S) rM := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg B)) h3.le
    linarith only [hK, hKd]
  exact ⟨h3.le, (norm_Bprime_quad σ hh hmT hj hrM B hB1).trans_lt h2,
    (rows_layerNorm_le hG S n σ hh hmT hj hrM B hB1).trans_lt h1⟩

/-- **The facts on `U_n`** of the old-terms part of (i), at a real field `B̃ = gA` with `(2 + 2K)‖B̃‖ ≤ a₇` and
`‖B'(B̃)‖ ≤ b`: `𝓗_n(𝔟) = 𝓗(P𝔟) − 𝓗(0)` is `𝔤`-valued, and `U_n` is the gauge transform of `e^{ia₀𝓗_n(𝔟)}U`; `B'` is
`𝔤`-valued and vanishes off `𝖻(𝒪)`. The hypotheses `hall`, `hMC` are those of `action_fluctuation`. -/
theorem ChartFacts.min_inputs (hd : ChartFacts d a₅ B₅) (hGc : IsClosed G.mats) {rM : ℝ} (hrM : 0 < rM)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k)
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hσ : σ.IsReal) (hbO : ∀ b ∈ σ.bset, b ∈ bO S n) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrMG : rM ≤ r / (16 * Lr (hS S))) {aV0 a₈ b α B₃ : ℝ} (hb : b ≤ a₈)
    (hall : ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ a₈) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      (∀ μ x, retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B') μ x ∈ G.lie) ∧
      ∀ Un : Config N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)),
        MinimalField (oldSeq (reblockOf S m₁ hm) n) hG aV0 (movedData (reblockOf S m₁ hm) n U B') Un →
        ∃ w : Site (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)) → GLN, (∀ x, w x ∈ G.carrier) ∧
          Un = (expMul (aC (oldSeq (reblockOf S m₁ hm) n))
            (retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B')) U).gauge w)
    (hMC : ∀ (B' : Form1 N (nn (hS S) S.mT S.k n)) (b : ℝ), b ≤ a₈ → (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ b) →
      (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      ∀ Un : Config N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)),
        MinimalField (oldSeq (reblockOf S m₁ hm) n) hG aV0 (movedData (reblockOf S m₁ hm) n U B') Un →
        CriticalField (oldSeq (reblockOf S m₁ hm) n) hG Un ∧
        RegularField (oldSeq (reblockOf S m₁ hm) n) hG Un (B₃ * (2 * ((S.L : ℝ) ^ (2 : ℕ) * α) + 8 * b)))
    (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) (hA : ∀ μ x, A μ x ∈ G.lie)
    (hAn : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM)
    (hBn : ‖Bprime σ ((g : ℂ) • A)‖ ≤ b)
    (Un : Config N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)))
    (hUn : MinimalField (oldSeq (reblockOf S m₁ hm) n) hG aV0
      (movedData (reblockOf S m₁ hm) n U (Bprime σ ((g : ℂ) • A))) Un) :
    (∀ μ x, (retainedCriticalSolution (S := oldSeq (reblockOf S m₁ hm) n) d
          (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
            (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) -
        retainedCriticalSolution (S := oldSeq (reblockOf S m₁ hm) n) d 0) μ x ∈ G.lie) ∧
      (∃ u : Site (SequenceAverages.N0 S) → Matˣ, (∀ x, u x ∈ G.carrier) ∧
        Un = (expMul (aC S) (retainedCriticalSolution (S := oldSeq (reblockOf S m₁ hm) n) d
            (rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
              (constraintRowL S n (Bprime σ ((g : ℂ) • A)))) -
          retainedCriticalSolution (S := oldSeq (reblockOf S m₁ hm) n) d 0) U).gauge u) ∧
      RegularField (oldSeq S n) hG Un (B₃ * (2 * ((S.L : ℝ) ^ (2 : ℕ) * α) + 8 * b)) ∧
      CriticalField (oldSeq S n) hG Un := by
  have hgA : ∀ ν z, ((g : ℂ) • A) ν z ∈ G.lie := fun ν z => G.smul_mem_lie (hA ν z) g
  have hB' : ∀ ν z, Bprime σ ((g : ℂ) • A) ν z ∈ G.lie :=
    Bprime_mem_lie σ hh hmT hj hG hGc hσ hLog hrM hrMG hAn hgA le_rfl
  have hBp : ∀ μ x, ‖Bprime σ ((g : ℂ) • A) μ x‖ ≤ b := fun μ x =>
    ((norm_le_pi_norm (Bprime σ ((g : ℂ) • A) μ) x).trans (norm_le_pi_norm _ μ)).trans hBn
  have hs : ∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) →
      Bprime σ ((g : ℂ) • A) μ x = 0 := by
    intro μ x hx
    refine Bprime_support σ _ fun hb => ?_
    have h : (μ, x) ∈ bO S n := hbO (μ, x) hb
    rcases h with h | h
    · exact hx (Or.inl h)
    · exact hx (Or.inr h)
  have hrow : rowsProj (ι := retainedLayerBonds (oldSeq S n) Set.univ) hG
      (constraintRowL S n (Bprime σ ((g : ℂ) • A))) = constraintRowL S n (Bprime σ ((g : ℂ) • A)) :=
    rowsProj_of_mem hG fun c => G.lie_subset_lieC (constraintRow_mem_lie S n hB' c)
  have h0 : retainedCriticalSolution (S := oldSeq (reblockOf S m₁ hm) n) d 0 = 0 := (hd.conf.2.2 hd.crit).2.2
  obtain ⟨h1, h2⟩ := hall _ hB' (fun μ x => (hBp μ x).trans hb) hs
  obtain ⟨h3, h4⟩ := hMC _ b hb hB' hBp hs Un hUn
  rw [hrow, h0, sub_zero]
  exact ⟨h1, h2 Un hUn, h4, h3⟩

end RetainedUnit
end CoreLean
