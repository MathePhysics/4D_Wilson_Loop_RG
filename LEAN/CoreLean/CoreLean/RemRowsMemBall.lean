module

public import CoreLean.NearDerivChart
public import CoreLean.ActionChartFacts
public import CoreLean.OldTerms
public import CoreLean.RemDMap
public import CoreLean.RemRealForms
public import CoreLean.RemRows

@[expose] public section

/-! # The rows `ΛB'(B)` are `𝔤^c`-valued on a ball of the `𝔤^c`-valued forms

`lem:remainder-local`(i), proof: the potential `𝖶` is read at `ΛB'`, which has to be `𝔤^c`-valued for the
`𝔤^c`-valued `A` of the whole polydisc. For `𝔤`-valued `B` with `‖B‖ ≤ a₈`, `B'(B)` is `𝔤`-valued (`Bprime_mem_lie`,
at a real setting), hence so is `ΛB'(B)` (`constraintRow_mem_lie`). The component of `ΛB'(B)(c)` along the complement of
`𝔤^c` is holomorphic in `B` on the ball `‖B‖ < a₈`, where `‖CB‖ < a₇`, and vanishes at its `𝔤`-valued points; so it
vanishes at its `𝔤^c`-valued points (`eq_of_real_forms`, applied to its pairings with the continuous functionals).
* `rows_mem_lieC_ball`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal BlockFormDirichlet PairConcrete RemainderLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **`ΛB'(B)` is `𝔤^c`-valued** for `𝔤^c`-valued `B` with `‖B‖ < a₈`, at a real setting. -/
theorem rows_mem_lieC_ball (hG : G.LieInput) (hGc : IsClosed G.mats) (S : SeqDom) (n : ℕ)
    {Ω : Set (Tor (ellT S.L S.mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k)
    (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrM : 0 < rM) (hrMG : rM ≤ r / (16 * Lr (hS S))) {a8 : ℝ}
    (ha8 : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a8 ≤ a7 (hS S) rM)
    {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ∀ ν z, B ν z ∈ G.lieC) (hBr : ‖B‖ < a8)
    (c : retainedLayerBonds (oldSeq S n) Ω) :
    constraintRowL S n (Bprime σ B) c ∈ G.lieC := by
  set ι := (G.lieCSubmodule hG).subtypeL
  set P := RetainedSmallField.lieCProj hG
  set Q : Mat →L[ℂ] Mat := ContinuousLinearMap.id ℂ Mat - ι.comp P
  have hL0 : 0 ≤ Lr (hS S) := (Lr_pos (hS S)).le
  have hCul : 0 ≤ Cul (hS S) rM := by unfold Cul; positivity
  have ha7 := a7_pos (h := hS S) hrM
  -- `B ↦ B'(B)` is holomorphic on the ball `‖B‖ < a₈`
  have hCa : ∀ B₀ ∈ ball (0 : Form1 N (nn (hS S) S.mT S.k n)) a8, ‖σ.Cmap B₀‖ < a7 (hS S) rM := by
    intro B₀ hB₀
    rw [mem_ball_zero_iff] at hB₀
    have h1 := norm_Cmap_le σ hh hmT hj hrM B₀
    have h2 : (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖B₀‖ ≤ (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a8 :=
      mul_le_mul_of_nonneg_left hB₀.le (by positivity)
    have h3 : 0 ≤ (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a8 := le_trans (by positivity) h2
    linarith only [h1, h2, h3, ha8, ha7]
  have hBa : AnalyticOnNhd ℂ (fun B₀ : Form1 N (nn (hS S) S.mT S.k n) => Bprime σ B₀) (ball 0 a8) := by
    intro B₀ hB₀
    have hDa : AnalyticAt ℂ (fun B => σ.hmap (Dset σ (a7 (hS S) rM) B)) (σ.Cmap B₀) :=
      hD_analyticOn σ hh hmT hj hrM _ (mem_ball_zero_iff.2 (hCa B₀ hB₀))
    set L : Form1 N (nn (hS S) S.mT S.k n) →L[ℂ] Form1 N (nn (hS S) S.mT S.k n) :=
      LinearMap.toContinuousLinearMap (CmapL σ)
    have e : (fun B₀ : Form1 N (nn (hS S) S.mT S.k n) => Bprime σ B₀) =
        fun B₀ => L B₀ - σ.hmap (Dset σ (a7 (hS S) rM) (L B₀)) := funext fun _ => rfl
    rw [e]
    exact (L.analyticAt B₀).sub (AnalyticAt.comp (g := fun B => σ.hmap (Dset σ (a7 (hS S) rM) B)) (f := L) hDa
      (L.analyticAt B₀))
  -- every functional of the component along the complement vanishes
  have hzero : ∀ φ : StrongDual ℂ Mat, φ (Q (constraintRowL S n (Bprime σ B) c)) = 0 := by
    intro φ
    set ψ : (retainedLayerBonds (oldSeq S n) Ω → Mat) →L[ℂ] ℂ :=
      (φ.comp Q).comp (ContinuousLinearMap.proj c)
    have hf : AnalyticOnNhd ℂ (fun B₀ : Form1 N (nn (hS S) S.mT S.k n) => ψ (constraintRowL S n (Bprime σ B₀)))
        (ball 0 a8) := fun B₀ hB₀ => (ψ.comp (constraintRowL S n)).analyticAt _ |>.comp (hBa B₀ hB₀)
    have h := eq_of_real_forms hG (r := a8) hf (fun _ _ => analyticAt_const (v := (0 : ℂ)))
      (fun B₀ hB₀r hB₀b => by
        have hm : constraintRowL S n (Bprime σ B₀) c ∈ G.lie :=
          constraintRow_mem_lie S n (Bprime_mem_lie σ hh hmT hj hG hGc hreal hLog hrM hrMG ha8 hB₀r
            (mem_ball_zero_iff.1 hB₀b).le) c
        have hq : Q (constraintRowL S n (Bprime σ B₀) c) = 0 := by
          simp only [Q, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply]
          rw [sub_eq_zero]
          exact (RetainedSmallField.lieCProj_coe hG (G.lie_subset_lieC hm)).symm
        show φ (Q (constraintRowL S n (Bprime σ B₀) c)) = 0
        rw [hq, map_zero]) B hB (mem_ball_zero_iff.2 hBr)
    exact h
  have hQ0 : Q (constraintRowL S n (Bprime σ B) c) = 0 := SeparatingDual.eq_zero_of_forall_dual_eq_zero hzero
  have e : constraintRowL S n (Bprime σ B) c = ι (P (constraintRowL S n (Bprime σ B) c)) := by
    simp only [Q, sub_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      sub_eq_zero] at hQ0
    exact hQ0
  rw [e]
  exact (P (constraintRowL S n (Bprime σ B) c)).2

end RetainedUnit
end CoreLean
