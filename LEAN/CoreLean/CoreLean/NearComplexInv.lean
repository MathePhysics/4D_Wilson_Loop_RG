module

public import CoreLean.NearDerivIIIComplex
public import CoreLean.RetainedWard

@[expose] public section

/-! # The complex invariance from the real one

BALABAN_CORE.tex (`4ce7812bd99d`), proof of `lem:near-function`(a): "In the variables `(λ, B'')` with
`‖λ‖_∞, ‖B''‖_∞ ⩽ r/32` both sides of `Φ_□(T_vB'') = Φ_□(B'')`, `v = e^{iλ}`, are holomorphic on a convex set, and they
agree at its real points; so they agree on the set, by Lemma `lem:real-points`(i)."

The argument of `prop:near-derivatives`(iii) for a function `Et` of the data which is holomorphic on `‖B‖ < ρ` and
invariant under the real gauge transformations there: for real `λ`, `B` the data `T_λB` are real and their exponentials are
the transforms of `e^{iB}` by `e^{iλ}` (`TvB_mem`, `TvB_real`), so `Et(T_λB) = Et(B)`, and `complex_inv_core` extends the
identity to the complex `λ`, `B` of norms at most `s/2`.
* `complex_inv_of_real`. -/

open Set Filter Metric
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The complex invariance from the real one** (see the module documentation). -/
theorem complex_inv_of_real (hGc : IsClosed G.mats) (hG : G.LieInput) (T : SeqDom)
    (Et : (LBond T → G.lieCSubmodule hG) → ℂ) {ρ s sG : ℝ} (hs0 : 0 < s) (hs1536 : 1536 * s ≤ 1) (hsρ : 6 * s < ρ)
    (hsG : s ≤ sG)
    (hTR : ∀ (lam : Site (SequenceAverages.N0 T) → Mat) (B : LBond T → Mat), (∀ x, lam x ∈ G.lie) →
      (∀ c, B c ∈ G.lie) → ∀ s, 0 ≤ s → s ≤ sG → ‖lam‖ ≤ s → ‖B‖ ≤ s → ∀ c, TvB T lam B c ∈ G.lie)
    (hAn : ∀ B, ‖B‖ < ρ → AnalyticAt ℂ Et B)
    (hReal : ∀ B₁ B₂ : LBond T → G.lieCSubmodule hG, (∀ cb, (B₁ cb : Mat) ∈ G.lie) → (∀ cb, (B₂ cb : Mat) ∈ G.lie) →
      ‖B₁‖ < ρ → ‖B₂‖ < ρ → ∀ g : Site (SequenceAverages.N0 T) → Matˣ, (∀ x, g x ∈ G.carrier) →
        (∀ cb, g (bondMinus _ cb) * expU (Complex.I • (B₁ cb : Mat)) * (g (bondPlus _ cb))⁻¹ =
          expU (Complex.I • (B₂ cb : Mat))) → Et B₂ = Et B₁) :
    ∀ (lam : Site (SequenceAverages.N0 T) → G.lieCSubmodule hG) (B : LBond T → G.lieCSubmodule hG),
      ‖lam‖ ≤ s / 2 → ‖B‖ ≤ s / 2 → ∀ W : LBond T → G.lieCSubmodule hG,
        (∀ cb, (W cb : Mat) = TvB _ (liftL hG lam) (dataL hG _ B) cb) → Et W = Et B := by
  intro lam B hl hB W hW
  have hRs : ∀ lam' : Site (SequenceAverages.N0 T) → Mat, (∀ x, lam' x ∈ G.lie) → ‖lam'‖ < s →
      ∀ B' : LBond T → G.lieCSubmodule hG, (∀ cb, (B' cb : Mat) ∈ G.lie) → ‖B'‖ < s →
        Et (projL hG (TvB _ lam' (dataL hG _ B'))) = Et B' := by
    intro lam' hl' hls' B' hB' hBs'
    have hl'C : ∀ x, lam' x ∈ G.lieC := fun x => G.lie_subset_lieC (hl' x)
    have hB'C : ∀ cb, dataL hG _ B' cb ∈ G.lieC := fun cb => G.lie_subset_lieC (hB' cb)
    have hB's : ‖dataL hG _ B'‖ ≤ s := (norm_dataL hG _ B').le.trans hBs'.le
    have hTm := TvB_mem hG _ hl'C hB'C hs0.le hls'.le hB's hs1536
    have hTv : liftL hG (projL hG (TvB _ lam' (dataL hG _ B'))) = TvB _ lam' (dataL hG _ B') :=
      liftL_projL hG fun cb => (hTm cb).1
    have hTnorm := norm_projL_TvB hG _ hl'C hB'C hs0.le hls'.le hB's hs1536
    refine hReal B' _ hB' (fun cb => ?_) (by linarith only [hBs', hsρ, hs0])
      (by linarith only [hTnorm, hsρ]) (fun x => expU (Complex.I • lam' x)) (fun x => by
        have := (hl' x).2 1
        simpa using this) (fun cb => ?_)
    · show (lieCProj hG (TvB _ lam' (dataL hG _ B') cb) : Mat) ∈ G.lie
      rw [lieCProj_coe hG (hTm cb).1]
      exact hTR lam' (dataL hG _ B') hl' hB' s hs0.le hsG hls'.le hB's cb
    · refine Units.ext ?_
      have h1 : ((projL hG (TvB _ lam' (dataL hG _ B')) cb : G.lieCSubmodule hG) : Mat) =
          TvB _ lam' (dataL hG _ B') cb := congrFun hTv cb
      rw [h1]
      simp only [Units.val_mul, expU_val, RetainedWard.expU_inv_val]
      rw [(hTm cb).2.2]
      rfl
  have hinv := complex_inv_core hG _ hGc Et hs0 hs1536 hsρ hAn hRs lam (by linarith only [hl, hs0]) B
    (by linarith only [hB, hs0])
  have hWp : projL hG (TvB _ (liftL hG lam) (dataL hG _ B)) = W := by
    rw [show TvB _ (liftL hG lam) (dataL hG _ B) = liftL hG W from funext fun cb => (hW cb).symm, projL_liftL]
  rw [hWp] at hinv
  exact hinv

end RetainedSmallField
end CoreLean

end
