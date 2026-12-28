module

public import CoreLean.ActionChartFacts
public import CoreLean.RAF27
public import CoreLean.RAF29

@[expose] public section

/-! # `prop:action-fluctuation`, RAF30: the linear part vanishes on the real coordinates

Proof of `prop:action-fluctuation`, *the last statement*, the real case: for `B̃` with values in `𝔤`, the moved fields
`B'_t = B'(tB̃) = C(tB̃) − hD̃(C(tB̃))`, `t` real and small, satisfy the hypotheses of `exists_moved_configuration` and
`action_le_of_moved` (RAF29): `B'_t` has values in `𝔤` (`Bprime_mem_lie`), vanishes off `𝖻(𝒪)` (`Bprime_support`), is small, and keeps the averages
of the bonds of `Γ_{n+1}` (`fluct_avg`). Their constraint fields are `ΛC(tB̃) − R(tB̃)`, `R = Λ∘h∘D̃∘C` of the second
order (RAF28), and `lift_current_zero_of_min` (RAF27) gives `⟨H₁ΛCB̃, J⟩ = 0`.
* `Bprime_small`, `lift_current_Cmap_zero_real`, `lift_current_Cmap_zero`. -/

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

/-- **`⟨H₁ΛCB̃, J⟩ = 0` for `B̃` with values in `𝔤`**: there are constants `c, C` with the following property. The
configuration `U` is regular with `α` and minimal on the support `W`, which contains the wide domain `Ω`, and `d` is a
chart at `U` with the constants `α₀, a₅, B₅`; if `α + B₅α₀ < c` and `L³C(α + B₅α₀) < a^v_0`, the linear part vanishes. -/
theorem lift_current_Cmap_zero_real {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (L : ℕ) (hL : 3 ≤ L) :
    ∃ cs Cs : ℝ, 0 < cs ∧ 1 ≤ Cs ∧
    ∀ (S : SeqDom) (n : ℕ), S.L = L → 4 * S.L ≤ S.R * S.L ^ S.mM → n < S.k → S.Ω (n + 2) = ∅ → 1 ≤ S.mT →
    ∀ (W : Set (Site (SequenceAverages.N0 S))) (Ω : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))), SupportCollar S W → S.IsWide Ω →
      (∀ x, ∀ y ∈ S.ef ⁻¹' Ω, dist (S.ef x) (S.ef y) ≤ 3 * sp S.L S.k 0 → x ∈ W) →
    ∀ (U : Config N (SequenceAverages.N0 S)) (α : ℝ), 0 ≤ α → LatticeKappa.IsGField G U →
      RetainedBaseFieldBounds (S := oldSeq S n) hG W U α →
    ∀ (aV0 : ℝ) (V : LBond S → GLN), SupportedMinimalField S hG W aV0 V (restrictSupport S W U) →
    ∀ {rM r : ℝ} (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n), σ.Vref = averaged S U n →
      (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) → σ.IsReal →
      (∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie) →
      0 < rM → rM ≤ r / (16 * Lr (hS S)) →
    ∀ {α₀ a₄ B_H C₆ a₅ B₅ : ℝ}, 0 ≤ α₀ → 0 ≤ B₅ → 0 < a₄ → 0 < a₅ →
    ∀ d : @RetainedCriticalSolutionData N _ G (oldSeq S n) hG U α₀ a₄ B_H C₆ Ω, ChartFacts d a₅ B₅ →
      α + B₅ * α₀ < cs → (S.L : ℝ) ^ 3 * (Cs * (α + B₅ * α₀)) < aV0 →
    ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, B ν z ∈ G.lie) →
      linPart (S := oldSeq S n) (Ω := Ω) hG U (constraintRowL S n (σ.Cmap B)) = 0 := by
  obtain ⟨cs, Cs, hcs, hCs, hMove⟩ := exists_moved_configuration hG hGc hconn L hL
  have hComplex := AverageHolo.carrier_le_complexified G hGc hconn
  refine ⟨cs, Cs, hcs, hCs, ?_⟩
  intro S n hSL hRM4 hn hΩ2 hm W Ω hW hWide hD U α hα hUG hReg aV0 V hmin rM r σ hσV hσc hσb hreal hLog hrM hrMG
    α₀ a₄ B_H C₆ a₅ B₅ hα₀ hB₅ ha₄ ha₅ d hd hx1 hx2 B hB
  have hh : 1 ≤ hS S := by have := SequenceAverages.L_eq S; omega
  have hRM : 2 * S.L ≤ S.R * S.L ^ S.mM := by omega
  have hL0 : (0 : ℝ) < S.L := by exact_mod_cast S.Lpos
  have hCs0 : 0 < Cs := zero_lt_one.trans_le hCs
  -- the size of the moved field
  obtain ⟨b₀, hb₀, hb5, hb4, hbs, hbx1, hbx2⟩ : ∃ b₀ : ℝ, 0 < b₀ ∧ b₀ ≤ a₅ ∧ B_H * b₀ ≤ a₄ ∧ b₀ ≤ cs ∧
      α + B₅ * (α₀ + b₀) ≤ cs ∧ (S.L : ℝ) ^ 3 * (Cs * (α + B₅ * (α₀ + b₀))) ≤ aV0 := by
    have c1 : Continuous fun b : ℝ => B_H * b := by fun_prop
    have c2 : Continuous fun b : ℝ => α + B₅ * (α₀ + b) := by fun_prop
    have c3 : Continuous fun b : ℝ => (S.L : ℝ) ^ 3 * (Cs * (α + B₅ * (α₀ + b))) := by fun_prop
    have e : ∀ᶠ b in 𝓝 (0 : ℝ), b ≤ a₅ ∧ B_H * b ≤ a₄ ∧ b ≤ cs ∧ α + B₅ * (α₀ + b) ≤ cs ∧
        (S.L : ℝ) ^ 3 * (Cs * (α + B₅ * (α₀ + b))) ≤ aV0 := by
      filter_upwards [eventually_le_nhds ha₅, c1.continuousAt.eventually_le_const (show B_H * 0 < a₄ by rwa [mul_zero]),
        eventually_le_nhds hcs, c2.continuousAt.eventually_le_const (show α + B₅ * (α₀ + 0) < cs by rwa [add_zero]),
        c3.continuousAt.eventually_le_const
          (show (S.L : ℝ) ^ 3 * (Cs * (α + B₅ * (α₀ + 0))) < aV0 by rwa [add_zero])] with b h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨b, hb, hb0⟩ := ((e.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
    exact ⟨b, hb0, hb⟩
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have hLr := Lr_pos (hS S)
  have ha7' := a7_pos (h := hS S) hrM
  set a8 : ℝ := a7 (hS S) rM / (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) with ha8'
  have hden : 0 < 2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM := by positivity
  have ha8p : 0 < a8 := div_pos ha7' hden
  have ha8 : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a8 ≤ a7 (hS S) rM := (mul_div_cancel₀ _ hden.ne').le
  set C' : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) :=
    LinearMap.toContinuousLinearMap (CmapL σ) with hC'
  have hCB : ∀ X, C' X = σ.Cmap X := fun X => rfl
  set Λ' := (constraintRowL (N := N) S n (ΩD := Ω)).comp C' with hΛ'
  set Rm := fun X : Form1 N (nn (hS S) S.mT S.k n) =>
    constraintRowL S n (ΩD := Ω) (σ.hmap (Dset σ (a7 (hS S) rM) (C' X))) with hRm
  have hBp : ∀ X, Λ' X - Rm X = constraintRowL S n (Bprime σ X) := by
    intro X
    rw [hΛ', hRm, ContinuousLinearMap.comp_apply, ← map_sub, hCB]
    rfl
  have ha7 := a7_pos (h := hS S) hrM
  -- the remainder is of the second order
  have hR : ∀ᶠ X in 𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n)),
      ‖Rm X‖ ≤ (‖constraintRowL (N := N) S n (ΩD := Ω)‖ * (2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖C'‖ ^ 2) * ‖X‖ ^ 2 := by
    have hc : ∀ᶠ X in 𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n)), ‖C' X‖ < a7 (hS S) rM := by
      have h0 : ‖C' 0‖ < a7 (hS S) rM := by rw [map_zero, norm_zero]; exact ha7
      exact (continuous_norm.comp C'.continuous).continuousAt.eventually (gt_mem_nhds h0)
    filter_upwards [hc] with X hX
    have h1 := rem_bound (ΩD := Ω) S σ hh hm hn hrM (C' X) hX.le
    have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
    have hLr := Lr_pos (hS S)
    have h2 : ‖C' X‖ ^ 2 ≤ (‖C'‖ * ‖X‖) ^ 2 := by
      gcongr; exact C'.le_opNorm X
    calc ‖Rm X‖ ≤ ‖constraintRowL (N := N) S n (ΩD := Ω)‖ * (2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖C' X‖ ^ 2 := h1
      _ ≤ ‖constraintRowL (N := N) S n (ΩD := Ω)‖ * (2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * (‖C'‖ * ‖X‖) ^ 2 := by gcongr
      _ = _ := by ring
  -- the minimum along `t ↦ tB`
  have hT : Tendsto (fun t : ℝ => (t : ℂ) • B) (𝓝 0) (𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n))) := by
    have hcont : Continuous (fun t : ℝ => (t : ℂ) • B) := (Complex.continuous_ofReal.smul continuous_const)
    simpa using hcont.tendsto 0
  have hsmall1 : ∀ᶠ X in 𝓝 (0 : Form1 N (nn (hS S) S.mT S.k n)), ‖X‖ ≤ a8 := by
    have h0 : ‖(0 : Form1 N (nn (hS S) S.mT S.k n))‖ < a8 := by rw [norm_zero]; exact ha8p
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h0)] with X hX
    exact hX.le
  have hsmall2 := Bprime_small σ hh hm hn hrM hb₀
  have hΩW : S.ef ⁻¹' Ω ⊆ W := fun x hx => hD x x hx (by
    rw [dist_self]; exact mul_nonneg zero_le_three (Lattices.sp_pos S.Lpos 0).le)
  have hmin' : ∀ᶠ t : ℝ in 𝓝 0,
      (∀ c, (Λ' ((t : ℂ) • B) - Rm ((t : ℂ) • B)) c ∈ G.lie) ∧
      retainedLinearisingLayerNorm (S := oldSeq S n) Ω (fun _ => 1) (Λ' ((t : ℂ) • B) - Rm ((t : ℂ) • B)) ≤ a₅ ∧
      B_H * retainedLinearisingLayerNorm (S := oldSeq S n) Ω (fun _ => 1)
        (Λ' ((t : ℂ) • B) - Rm ((t : ℂ) • B)) ≤ a₄ ∧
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
    have hrl : ∀ c : retainedLayerBonds (oldSeq S n) Ω, constraintRowL S n (Bprime σ Bt) c ∈ G.lie := fun c => by
      rw [show constraintRowL S n (Bprime σ Bt) c = _ from constraintRowL_apply S n (Bprime σ Bt) c]
      split_ifs
      · rw [← Complex.ofReal_inv]; exact G.smul_mem_lie (hBl _ _) _
      · exact G.zero_mem_lie
    have hrn := constraintRowL_norm_le S (n := n) (Ω := Ω) (Bprime σ Bt) hb₀.le hbe
    have hr4 : B_H * retainedLinearisingLayerNorm (S := oldSeq S n) Ω (fun _ => 1) (constraintRowL S n (Bprime σ Bt)) ≤ a₄ := by
      rcases le_total 0 B_H with h | h
      · exact (mul_le_mul_of_nonneg_left hrn h).trans hb4
      · exact (mul_nonpos_of_nonpos_of_nonneg h
          (retainedLinearisingLayerNorm_nonneg (S := oldSeq S n) Ω (fun _ => 1) (fun _ => zero_le_one) _)).trans ha₄.le
    obtain ⟨hAl, hFr, -, u, hu, hData, -⟩ := hMove S n hSL hRM4 hn.le W Ω hW hWide hΩW U α hα hUG hReg hα₀ hB₅ d hd.conf
      (Bprime σ Bt) b₀ hb₀.le hbe hBl hB0 hb5 hbs hbx1
    have hP := (hd.solution hrl (hrn.trans hb5)).1
    have hFG : LatticeKappa.IsGField G (AverageHolo.moveC U (aC (oldSeq S n) •
        retainedCriticalSolution d (constraintRowL S n (Bprime σ Bt)))) := fun μ x => G.carrier.mul_mem
      (RelativeAverage.exp_mem_of_lie G (G.smul_mem_lie (hAl μ x) (a0 S))) (hUG μ x)
    have hoff : ∀ μ x, x ∉ bondsOf (S.ef ⁻¹' Ω) μ → AverageHolo.moveC U (aC (oldSeq S n) •
        retainedCriticalSolution d (constraintRowL S n (Bprime σ Bt))) μ x = U μ x := fun μ x hx =>
      moveC_zero_at _ _ (by
        change aC (oldSeq S n) • retainedCriticalSolution d (constraintRowL S n (Bprime σ Bt)) μ x = 0
        exact (congrArg _ (retained_critical_projection_zero_off (oldSeq S n) hG _ _ hP μ x hx)).trans (smul_zero _))
    refine ⟨hrl, hrn.trans hb5, hr4, ?_, action_im_zero hFG, action_im_zero hUG⟩
    exact action_le_of_moved hComplex hn hΩ2 hRM hW hD hUG hFG hmin hoff
      (mul_nonneg hCs0.le (add_nonneg hα (mul_nonneg hB₅ (add_nonneg hα₀ hb₀.le)))) hbx2 hFr (Bprime σ Bt) hB0 hAvg hu hData
  have h := lift_current_zero_of_min (S := oldSeq S n) hG d hd.conf hd.crit_on hd.func hd.pot hd.cur hd.inv hd.fine hd.layer
    hd.wideDom hd.size hd.covQ hd.qlie hd.symm hd.fixedOne ha₄ Λ' Rm hR B hmin'
  rw [hΛ', ContinuousLinearMap.comp_apply, hCB] at h
  exact h

/-- **`⟨H₁ΛCB̃, J⟩ = 0` for `B̃` with values in `𝔤^c`**, by linearity: the linear part of `prop:action-fluctuation` vanishes
in the coordinates `B̃`. -/
theorem lift_current_Cmap_zero {G : GaugeGroup N} [NeZero N] {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) {Ω : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))}
    {U : Config N (SequenceAverages.N0 S)}
    (h : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, B ν z ∈ G.lie) →
      linPart (S := oldSeq S n) (Ω := Ω) hG U (constraintRowL S n (σ.Cmap B)) = 0)
    (B : Form1 N (nn (hS S) S.mT S.k n)) (hB : ∀ ν z, B ν z ∈ G.lieC) :
    linPart (S := oldSeq S n) (Ω := Ω) hG U (constraintRowL S n (σ.Cmap B)) = 0 := by
  have hC : ∀ X, σ.Cmap X = CmapL σ X := fun X => rfl
  choose B₁ hB₁ B₂ hB₂ hsplit using hB
  have e : B = (fun ν z => B₁ ν z) + Complex.I • (fun ν z => B₂ ν z) := by
    funext ν z; exact hsplit ν z
  have h1 := h _ hB₁
  have h2 := h _ hB₂
  rw [hC] at h1 h2 ⊢
  rw [e, map_add, map_smul, map_add, map_smul, map_add, map_smul, h1, h2, smul_zero, add_zero]

end

end RetainedUnit
end CoreLean
