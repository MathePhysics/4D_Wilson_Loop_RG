import CoreLean.RemUnitBack
import CoreLean.RemActionReal
import CoreLean.RemLinCurrent

/-! # `E_f = Ẽ` at the `𝔤`-valued `A`

The input `hreal` of `EfF_eq_Et`: at a `𝔤`-valued `A` with `g‖A‖` small, `B' = B'(gA)` is `𝔤`-valued
(`Bprime_mem_lie`), so are the rows `ΛB'` (`constraintRow_mem_lie`), hence `E_f = E_g` (`EfF_eq_EgF`); and
`E_g = −½g⁻²uQuad + g⁻²gBracket` (`EgF_eq`) with the action expansion at the critical solution (`action_gfun_at`, the
layer norm of `ΛB'` at most `‖B'‖`), the unit form at the background (`unitForm_eq_uQuad`, `CB` supported on `𝖻'` and
`𝔤`-valued), `⟨H₁ΛCgA, 𝐉⟩ = 0` (`lin_current_zero`) and the symmetry of `Δ₁` on the lifts (`gammaOp_symm`,
`lift_lieC`).
* `Cmap_mem_lie`, `EfF_real`. -/

open scoped Matrix.Norms.L2Operator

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

/-- **`E_f = Ẽ` at a `𝔤`-valued `A`** with `g‖A‖ ≤ a₈`, `‖B'‖ ≤ a₅` and `B_H‖B'‖ ≤ a₄`. -/
theorem EfF_real (hG : G.LieInput) (hGc : IsClosed G.mats) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM) {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ a₅ B₅ B₁ δ₁ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆)
    (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k) (hrM : 0 < rM)
    -- the chart of `prop:action-fluctuation` at the old sequence with the block size `M₁`
    (hConf : RetainedCriticalConfigurationsConclusion d a₅ B₅)
    (hCrit : CriticalField (oldSeq (reblockOf S m₁ hm) n) hG U)
    (hFunc : RetainedFunctionalAtBackground (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U
      (current (aC (oldSeq (reblockOf S m₁ hm) n)) hG U) (retainedLinearisingRadius S.L d.c₄ d.κ d.κ' d.B) d.D)
    (hCurrentR : RetainedLandauCurrentClauses (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U
      (current (aC (oldSeq (reblockOf S m₁ hm) n)) hG U))
    (hUnits : RetainedPropagatorInvertible (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U)
    (hFine : IsUnit (ckern (piF1 hG ((oldSeq (reblockOf S m₁ hm) n).ef ⁻¹'
      Set.univ)) (dirichletG1Operator (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U
        (current (aC (oldSeq (reblockOf S m₁ hm) n)) hG U))))
    (hLayerR : IsUnit (kerLin (ι := retainedLayerBonds (oldSeq (reblockOf S m₁ hm) n) Set.univ) (V := lieCE hG)
      (retainedLayerGreenKernel (S := oldSeq (reblockOf S m₁ hm) n) hG U
        (dirichletG1 (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U
          (current (aC (oldSeq (reblockOf S m₁ hm) n)) hG U)) (ΩD := Set.univ))))
    (hFl : RetainedFluctuationClaims (S := oldSeq (reblockOf S m₁ hm) n) hG Set.univ U 0
      (current (aC (oldSeq (reblockOf S m₁ hm) n)) hG U) B₁ δ₁)
    (hQcR : ∀ A : Form1 N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)),
      piF1 hG ((oldSeq (reblockOf S m₁ hm) n).ef ⁻¹' Set.univ) A = A →
      ∀ c : retainedLayerBonds (oldSeq (reblockOf S m₁ hm) n) Set.univ,
        Qseq (oldSeq (reblockOf S m₁ hm) n) (fun _ => True) logM U A c.val ∈ G.lieC)
    (hΔ₂ : ∀ A C : Form1 N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)),
      pairForm1 (aC (oldSeq (reblockOf S m₁ hm) n)) (dirichletDelta2 (S := oldSeq (reblockOf S m₁ hm) n) hG
        Set.univ U (current (aC (oldSeq (reblockOf S m₁ hm) n)) hG U) A) C =
      pairForm1 (aC (oldSeq (reblockOf S m₁ hm) n)) A (dirichletDelta2 (S := oldSeq (reblockOf S m₁ hm) n) hG
        Set.univ U (current (aC (oldSeq (reblockOf S m₁ hm) n)) hG U) C))
    -- the real setting
    (hreal : σ.IsReal) {r : ℝ}
    (hLog : ∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie)
    (hrMG : rM ≤ r / (16 * Lr (hS S))) {a8 : ℝ} (ha8 : (2 + 4 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a8 ≤ a7 (hS S) rM)
    -- the background on the torus
    (hbO : ∀ b ∈ σ.bset, b ∈ bO S n)
    (hK : IsUnit (CompressedInverse.ckern (SequenceOperators.piF1 hG ((oldSeq S n).ef ⁻¹' Set.univ))
      (WalkLocal.dirichletG1Operator hG Set.univ U (current (PairConcrete.aC (oldSeq S n)) hG U))))
    (hL : IsUnit (kerLin (ι := retainedLayerBonds (oldSeq S n) Set.univ) (V := lieCE hG)
      (WalkLocal.retainedLayerGreenKernel hG U
        (WalkLocal.dirichletG1 hG Set.univ U (current (PairConcrete.aC (oldSeq S n)) hG U)) (ΩD := Set.univ))))
    (hCurrent : WalkLocal.RetainedLandauCurrentClauses hG Set.univ U (current (PairConcrete.aC (oldSeq S n)) hG U))
    (hQc : ∀ A : Form1 N (SequenceAverages.N0 (oldSeq S n)),
      SequenceOperators.piF1 hG ((oldSeq S n).ef ⁻¹' (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT))))
        A = A →
      ∀ c : retainedLayerBonds (oldSeq S n) Set.univ, Qseq (oldSeq S n) (fun _ => True) logM U A c.val ∈ G.lieC)
    -- `⟨H₁ΛB', 𝐉⟩ = O(‖B̃‖²)` (`prop:action-fluctuation`, the last statement)
    {C a₈' : ℝ} (ha₈' : 0 < a₈') (ha₈7 : (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * a₈' ≤ a7 (hS S) rM)
    (hRAF : ∀ B : Form1 N (nn (hS S) S.mT S.k n), (∀ ν z, B ν z ∈ G.lieC) → ‖B‖ ≤ a₈' →
      ‖pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq S n) hG U (constraintRowL S n (Bprime σ B)))
        (current (aC (oldSeq S n)) hG U)‖ ≤ C * ‖B‖ ^ 2)
    -- the symmetry of `Δ₁`
    (hK0 : SequenceSymmetry.UnitG' (oldSeq S n) hG (⟨fun _ => True, logM, U, current (aC (oldSeq S n)) hG U, 1,
      (oldSeq S n).ef ⁻¹' (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))⟩ : Data (oldSeq S n) N))
    (hKD : SFBounds.UnitMD (oldSeq S n) hG (⟨fun _ => True, logM, U, current (aC (oldSeq S n)) hG U, 1,
      (oldSeq S n).ef ⁻¹' (Set.univ : Set (Tor (ellT (oldSeq S n).L (oldSeq S n).mT)))⟩ : Data (oldSeq S n) N))
    (h2 : ∀ c, ContDiffAt ℂ 2 (PairConcrete.remMap (oldSeq S n) (fun _ => True) logM U c) 0)
    (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) (hA : ∀ μ x, A μ x ∈ G.lie) (hAn : ‖(g : ℂ) • A‖ ≤ a8)
    (hBH : 0 ≤ B_H) (hb5 : ‖Bprime σ ((g : ℂ) • A)‖ ≤ a₅) (hb4 : B_H * ‖Bprime σ ((g : ℂ) • A)‖ ≤ a₄) :
    EfF hG S n m₁ hm σ U d g A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n σ U (σ.Cmap ((g : ℂ) • A)) +
      ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A)) := by
  have hgA : ∀ ν z, ((g : ℂ) • A) ν z ∈ G.lie := fun ν z => by
    simpa only [Pi.smul_apply] using G.smul_mem_lie (hA ν z) g
  have hB'g : ∀ ν z, Bprime σ ((g : ℂ) • A) ν z ∈ G.lie :=
    Bprime_mem_lie σ hh hmT hj hG hGc hreal hLog hrM hrMG ha8 hgA hAn
  have hrow : ∀ c, constraintRowL S n (Bprime σ ((g : ℂ) • A)) c ∈ G.lie :=
    constraintRow_mem_lie S n hB'g
  have hEf := EfF_eq_EgF hG S n m₁ hm σ U d g A (fun c => G.lie_subset_lieC (hrow c))
  rw [hEf]
  have hlay := layerNorm_constraintRow_le S n (Bprime σ ((g : ℂ) • A))
  have hAF := action_gfun_at (S := oldSeq (reblockOf S m₁ hm) n) hG d hConf hCrit hFunc hCurrentR hUnits hFine
    hLayerR hFl hQcR hΔ₂ (constraintRowL S n (Bprime σ ((g : ℂ) • A))) hrow (hlay.trans hb5)
    ((mul_le_mul_of_nonneg_left hlay hBH).trans hb4)
  have hCg : ∀ ν z, σ.Cmap ((g : ℂ) • A) ν z ∈ G.lie := Cmap_mem_lie σ hh hmT hj hG hGc hreal hLog hrM hrMG hgA
  have hunit := unitForm_eq_uQuad hG S hj.le σ U hbO (σ.Cmap ((g : ℂ) • A))
    (fun ν z hb => Cmap_support σ _ hb) (fun ν z => G.lie_subset_lieC (hCg ν z)) hK hL hCurrent hQc
  have hzero := lin_current_zero hG S σ hh hmT hj hrM U ha₈' ha₈7 hRAF ((g : ℂ) • A)
    (fun ν z => G.lie_subset_lieC (hgA ν z))
  exact EgF_eq hG S n m₁ hm σ U d g A hAF hunit hzero
    (fun x y => gammaOp_symm hG (oldSeq S n) U hK0 hKD h2 (lift_lieC hG U x) (lift_lieC hG U y))

end RetainedUnit
end CoreLean
