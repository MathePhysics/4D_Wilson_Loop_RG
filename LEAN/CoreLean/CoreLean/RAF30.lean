module

public import CoreLean.RAF29

@[expose] public section

/-! # `prop:action-fluctuation`, RAF30: the linear part vanishes on the real coordinates

Proof of `prop:action-fluctuation`, *the last statement*, the real case: for `B̃` with values in `𝔤`, the moved fields
`B'_t = B'(tB̃) = C(tB̃) − hD̃(C(tB̃))`, `t` real and small, satisfy the hypotheses of `step_min_at` (RAF29):
`B'_t` has values in `𝔤` (`Bprime_mem_lie`), vanishes off `𝖻(𝒪)` (`Bprime_support`), is small, and keeps the averages
of the bonds of `Γ_{n+1}` (`fluct_avg`). Their constraint fields are `ΛC(tB̃) − R(tB̃)`, `R = Λ∘h∘D̃∘C` of the second
order (RAF28), and `lift_current_zero_of_min` (RAF27) gives `⟨H₁ΛCB̃, J⟩ = 0`.
* `Bprime_small`, `lift_current_Cmap_zero_real`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open CompressedInverse SequenceOperators ConcretePairing SFBounds
open Filter Topology
open scoped Matrix.Norms.L2Operator

set_option quotPrecheck false

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "ΩT[" S "," n "]" => (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))

/-- **`B'(B)` is small with `B`.** -/
theorem Bprime_small [NeZero N] {h m k j : ℕ} {G : GaugeGroup N} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j)
    (hh : 1 ≤ h) (hm : 1 ≤ m) (hj : j < k) (hrM : 0 < rM) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B in 𝓝 (0 : Form1 N (nn h m k j)), ‖Bprime σ B‖ ≤ ε := by
  have ha7 := a7_pos (h := h) hrM
  have hCul : 0 ≤ Cul h rM := by unfold Cul; positivity
  set K := 2 * Lr h ^ 3 * Cul h rM with hK
  have hK0 : 0 ≤ K := by have := Lr_pos h; positivity
  set δ := min (a7 h rM) (ε / (2 * (1 + K * a7 h rM))) with hδ
  have hδ0 : 0 < δ := lt_min ha7 (by positivity)
  set C' : Form1 N (nn h m k j) →L[ℂ] Form1 N (nn h m k j) := LinearMap.toContinuousLinearMap (CmapL σ) with hC'
  have hc : ∀ᶠ B in 𝓝 (0 : Form1 N (nn h m k j)), ‖C' B‖ < δ := by
    have h0 : ‖C' 0‖ < δ := by rw [map_zero, norm_zero]; exact hδ0
    exact (continuous_norm.comp C'.continuous).continuousAt.eventually (gt_mem_nhds h0)
  filter_upwards [hc] with B hB
  have hCB : C' B = σ.Cmap B := rfl
  rw [hCB] at hB
  have hBa : ‖σ.Cmap B‖ ≤ a7 h rM := hB.le.trans (min_le_left _ _)
  have hD := (coord_linearising_ii_props σ hh hm hj hrM).2.2.2.1 (σ.Cmap B) hBa
  have hH := norm_hmap_le σ hh hm hj hrM (M := Cul h rM * ‖σ.Cmap B‖ ^ 2) (by positivity) (fun c _ => hD c)
  have hn0 := norm_nonneg (σ.Cmap B)
  calc ‖Bprime σ B‖ ≤ ‖σ.Cmap B‖ + ‖σ.hmap (Dset σ (a7 h rM) (σ.Cmap B))‖ := norm_sub_le _ _
    _ ≤ ‖σ.Cmap B‖ + K * ‖σ.Cmap B‖ ^ 2 := by rw [hK]; nlinarith
    _ = ‖σ.Cmap B‖ * (1 + K * ‖σ.Cmap B‖) := by ring
    _ ≤ δ * (1 + K * a7 h rM) := by
        apply mul_le_mul hB.le _ (by positivity) hδ0.le
        nlinarith
    _ ≤ ε / (2 * (1 + K * a7 h rM)) * (1 + K * a7 h rM) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    _ ≤ ε := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [mul_nonneg hK0 ha7.le]

/-- **`⟨H₁ΛCB̃, J⟩ = 0` for `B̃` with values in `𝔤`.** -/
theorem lift_current_Cmap_zero_real {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} (hGc : IsClosed G.mats)
    {S : SeqDom} {aV0 : ℝ} {U : Config N (SequenceAverages.N0 S)} {V : LBond S → GLN}
    (hVG0 : ∀ c, V c ∈ G.carrier) (hmin : MinimalField S hG aV0 V U) {n : ℕ} (hn : n < S.k)
    (hΩ2 : S.Ω (n + 2) = ∅) (hRM : 2 * S.L ≤ S.R * S.L ^ S.mM) (hh : 1 ≤ hS S) (hm : 1 ≤ S.mT)
    {rM r a8 : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (hσV : σ.Vref = averaged S U n) (hσc : ∀ c, c ∈ σ.cset ↔ c ∈ cO S n) (hσb : ∀ b, b ∈ σ.bset ↔ b ∈ bO S n)
    (hreal : σ.IsReal)
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S))) (ha8 : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a8 ≤ a7 (hS S) rM)
    (ha8p : 0 < a8)
    (hAvgG : ∀ μ x, levelPoint S n x ∈ S.Ω n ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω n →
      averaged S U n μ x ∈ G.carrier)
    {α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ : ℝ}
    (hPair : RetainedNearbyCriticalPairFAt hG (oldSeq S n) U α Cpf a₄ B_H C₆ a₅ B₅ c₄ cb CJ)
    (hCritT : CriticalField (oldSeq S n) hG U)
    (hΔ₂ : ∀ A C : Form1 N (SequenceAverages.N0 (oldSeq S n)),
      pairForm1 (aC (oldSeq S n)) (dirichletDelta2 (S := oldSeq S n) hG ΩT[S, n] U
        (current (aC (oldSeq S n)) hG U) A) C =
      pairForm1 (aC (oldSeq S n)) A (dirichletDelta2 (S := oldSeq S n) hG ΩT[S, n] U
        (current (aC (oldSeq S n)) hG U) C))
    (ha₄ : 0 < a₄) {b₀ : ℝ} (hb₀ : 0 < b₀) (hblog : b₀ < Real.log 2)
    (hb5 : b₀ ≤ a₅) (hb4 : B_H * b₀ ≤ a₄) (hs1 : (S.L : ℝ) * B₅ * (Cpf * α + b₀) < c₄)
    (hs2 : (1 + 10 * B₅) * (Cpf * α + b₀) ≤ cb) (hs3 : 512 * (B₅ + Real.sqrt N * Cpf) * (Cpf * α + b₀) ≤ 1)
    (hCpf : 0 ≤ Cpf) (hα : 0 ≤ α) (hB₅ : 0 ≤ B₅) (hCJ : 0 ≤ CJ) (hBH : 0 ≤ B_H)
    (hreg : (S.L : ℝ) ^ 3 * ((1 + CJ) * (1 + 10 * B₅) * (Cpf * α + b₀)) ≤ aV0)
    (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ ν z, B ν z ∈ G.lie) :
    pairForm1 (aC (oldSeq S n))
      (retainedCriticalLiftOne (S := oldSeq S n) hG U (constraintRowL S n (σ.Cmap B)))
      (current (aC (oldSeq S n)) hG U) = 0 := by
  obtain ⟨d, hconf, -, -, hFunc, hPot, hInv, hCur, hFine, hLay, -, -, ⟨B₁, δ₁, hFl⟩, hQc, hFA, hV⟩ := hPair
  set C' : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) :=
    LinearMap.toContinuousLinearMap (CmapL σ) with hC'
  have hCB : ∀ X, C' X = σ.Cmap X := fun X => rfl
  set Λ' := (constraintRowL (N := N) S n).comp C' with hΛ'
  set Rm := fun X : Form1 N (nn (hS S) S.mT S.k n) =>
    constraintRowL S n (σ.hmap (Dset σ (a7 (hS S) rM) (C' X))) with hRm
  have hBp : ∀ X, Λ' X - Rm X = constraintRowL S n (Bprime σ X) := by
    intro X
    rw [hΛ', hRm, ContinuousLinearMap.comp_apply, ← map_sub, hCB]
    rfl
  have ha7 := a7_pos (h := hS S) hrM
  -- the remainder is of the second order
  have hR : ∀ᶠ X in 𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n)),
      ‖Rm X‖ ≤ (‖constraintRowL (N := N) S n‖ * (2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖C'‖ ^ 2) * ‖X‖ ^ 2 := by
    have hc : ∀ᶠ X in 𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n)), ‖C' X‖ < a7 (hS S) rM := by
      have h0 : ‖C' 0‖ < a7 (hS S) rM := by rw [map_zero, norm_zero]; exact ha7
      exact (continuous_norm.comp C'.continuous).continuousAt.eventually (gt_mem_nhds h0)
    filter_upwards [hc] with X hX
    have h1 := rem_bound S σ hh hm hn hrM (C' X) hX.le
    have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
    have hLr := Lr_pos (hS S)
    have h2 : ‖C' X‖ ^ 2 ≤ (‖C'‖ * ‖X‖) ^ 2 := by
      gcongr; exact C'.le_opNorm X
    calc ‖Rm X‖ ≤ ‖constraintRowL (N := N) S n‖ * (2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖C' X‖ ^ 2 := h1
      _ ≤ ‖constraintRowL (N := N) S n‖ * (2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * (‖C'‖ * ‖X‖) ^ 2 := by gcongr
      _ = _ := by ring
  -- the minimum along `t ↦ tB`
  have hLD : ∀ c, layerData S U c ∈ G.carrier := fun c => by rw [hmin.1.2]; exact hVG0 c
  have hT : Tendsto (fun t : ℝ => (t : ℂ) • B) (𝓝 0) (𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n))) := by
    have hcont : Continuous (fun t : ℝ => (t : ℂ) • B) := (Complex.continuous_ofReal.smul continuous_const)
    simpa using hcont.tendsto 0
  have hsmall1 : ∀ᶠ X in 𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n)), ‖X‖ ≤ a8 := by
    have h0 : ‖(0 : Form1 N (nn (hS S) S.mT S.k n))‖ < a8 := by rw [norm_zero]; exact ha8p
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h0)] with X hX
    exact hX.le
  have hsmall2 := Bprime_small σ hh hm hn hrM hb₀
  have hmin : ∀ᶠ t : ℝ in 𝓝 0,
      (∀ c, (Λ' ((t : ℂ) • B) - Rm ((t : ℂ) • B)) c ∈ G.lie) ∧
      retainedLinearisingLayerNorm ΩT[S, n] (fun _ => 1) (Λ' ((t : ℂ) • B) - Rm ((t : ℂ) • B)) ≤ a₅ ∧
      B_H * retainedLinearisingLayerNorm ΩT[S, n] (fun _ => 1) (Λ' ((t : ℂ) • B) - Rm ((t : ℂ) • B)) ≤ a₄ ∧
      (action U).re ≤ (action (AverageHolo.moveC U (aC (oldSeq S n) •
        retainedCriticalSolution d (Λ' ((t : ℂ) • B) - Rm ((t : ℂ) • B))))).re ∧
      (action (AverageHolo.moveC U (aC (oldSeq S n) •
        retainedCriticalSolution d (Λ' ((t : ℂ) • B) - Rm ((t : ℂ) • B))))).im = 0 ∧
      (action U).im = 0 := by
    filter_upwards [hT.eventually hsmall1, hT.eventually hsmall2] with t ht1 ht2
    rw [hBp]
    set Bt := (t : ℂ) • B with hBt
    have hBtl : ∀ ν z, Bt ν z ∈ G.lie := fun ν z => G.smul_mem_lie (hB ν z) t
    have hBl := Bprime_mem_lie σ hh hm hn hG hGc hreal hLog hrM hrMG ha8 hBtl ht1
    have hbe : ∀ μ x, ‖Bprime σ Bt μ x‖ ≤ b₀ := fun μ x =>
      ((norm_le_pi_norm (Bprime σ Bt μ) x).trans (norm_le_pi_norm (Bprime σ Bt) μ)).trans ht2
    have hVG : ∀ c, movedData S n U (Bprime σ Bt) c ∈ G.carrier :=
      oldData_mem_G S hn.le U (Bprime σ Bt) hBl hLD hAvgG
    have hB0 : ∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) →
        Bprime σ Bt μ x = 0 := by
      intro μ x hx
      apply Bprime_support σ Bt
      rw [hσb]
      exact hx
    have hAvg : ∀ (x : Site (nn (hS S) S.mT S.k (n + 1))) (μ : Fin 4),
        (levelPoint S (n + 1) x ∈ S.Ω (n + 1) ∨ levelPoint S (n + 1) (x + unit _ μ) ∈ S.Ω (n + 1)) →
        avgM (AverageHolo.moveC (averaged S U n) (Bprime σ Bt)) (up (hS S) S.mT S.k n x) μ (hS S) =
          avgM (averaged S U n) (up (hS S) S.mT S.k n x) μ (hS S) := by
      intro x μ hx
      have hc : (μ, x) ∈ σ.cset := (hσc (μ, x)).2 hx
      have h := fluct_avg σ hh hm hn hrM ha8 Bt ht1 hc
      rw [← hσV]
      exact h
    exact step_min_at hVG0 hmin hn hΩ2 hRM d hV (Bprime σ Bt) hb₀.le hbe hblog hVG hB0 hAvg hb5 hb4 hs1 hs2 hs3
      hCpf hα hB₅ hCJ hBH hreg
  have h := lift_current_zero_of_min hG d hconf hCritT hFunc hPot hCur hInv hFine hLay hFl hQc hΔ₂ hFA ha₄
    Λ' Rm hR B hmin
  rw [hΛ', ContinuousLinearMap.comp_apply, hCB] at h
  exact h

end

end RetainedUnit
end CoreLean
