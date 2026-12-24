module

public import CoreLean.CubeInv5

@[expose] public section

/-! # `lem:cube-terms`(v): the invariance of the numbers on the set with two radii

`boxInt_conj_two`: as `boxInt_conj`, for a function `𝖥` analytic on the set with two radii
`{‖B‖_{N} < r₁, ‖B‖ < r₂}` and invariant under the constants of `G` at the real data of a ball `‖B‖ < r₀`, and
`c = e^{iμ}`, `μ ∈ 𝔤^c`, `‖μ‖ ⩽ 1/8`: `boxInt` at `(Ad_c𝔥, Ad_c𝐀', Ad_cδ𝐀)` equals `boxInt` at `(𝔥, 𝐀', δ𝐀)` where
along `t𝐀'` the data lie in the set with the radii `r_i/(4(P + 1))` (`boxB_Ad`, `boxB_Ad_deriv`, `inv_conj_two_deriv`).
This is the second case of the proof of `lem:cube-terms`(v) (BALABAN_CORE.tex `959793639893`), for `𝖥̃^{□₀}`.
* `boxInt_conj_two`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`boxInt` is invariant under `Ad_{e^{iμ}}`, on the set with two radii** (see the module documentation). -/
theorem boxInt_conj_two (hGc : IsClosed G.mats) (hG : G.LieInput) {S : SeqDom} (Q : PairSetting hG S)
    (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ} (hj : j ≤ S.k)
    (hcol : SupportCollar (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z))
    (hRM : 2 * (zoneT S Q Z j hj).L ≤ (zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM)
    (Nb : Set (LBond (zoneT S Q Z j hj))) (F : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ)
    {r₁ r₂ r₀ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hAn : ∀ B, ‖restrictBonds Nb B‖ < r₁ → ‖B‖ < r₂ → AnalyticAt ℂ F B)
    (hr₀ : 0 < r₀) (hr₀₁ : r₀ ≤ r₁) (hr₀₂ : r₀ ≤ r₂)
    (hreal : ∀ B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG, (∀ i, (B i : Mat) ∈ G.lie) → ‖B‖ < r₀ →
      ∀ g ∈ G.carrier, F (projL hG (fun i => Ad g (B i : Mat))) = F B)
    (μ : Mat) (hμ : μ ∈ G.lieC) (hμn : ‖μ‖ ≤ 1 / 8) (h Ap δA : Form1 N (SequenceAverages.N0 S))
    (hpt : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) ∧
      (∀ cb, boxB Q Z j hj h ((t : ℂ) • Ap) cb ∈ G.lieC) ∧
      (∀ cb, fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA cb ∈ G.lieC) ∧
      ‖restrictBonds Nb (boxB Q Z j hj h ((t : ℂ) • Ap))‖ < r₁ / (‖lieCProj hG‖ + 1) / 4 ∧
      ‖boxB Q Z j hj h ((t : ℂ) • Ap)‖ < r₂ / (‖lieCProj hG‖ + 1) / 4) :
    boxInt Q Z hj F (AdF1 (fun _ => expU (Complex.I • μ)) h) (AdF1 (fun _ => expU (Complex.I • μ)) Ap)
        (AdF1 (fun _ => expU (Complex.I • μ)) δA) =
      boxInt Q Z hj F h Ap δA := by
  unfold boxInt
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨hd, hl1, hl2, hn1, hn2⟩ := hpt t ht
  have hsm : (t : ℂ) • AdF1 (fun _ => expU (Complex.I • μ)) Ap = AdF1 (fun _ => expU (Complex.I • μ)) ((t : ℂ) • Ap) := by
    funext μ' x
    show (t : ℂ) • Ad (expU (Complex.I • μ)) (Ap μ' x) = Ad (expU (Complex.I • μ)) ((t : ℂ) • Ap μ' x)
    rw [Ad_smul]
  show fderiv ℂ F (projL hG (boxB Q Z j hj (AdF1 (fun _ => expU (Complex.I • μ)) h)
      ((t : ℂ) • AdF1 (fun _ => expU (Complex.I • μ)) Ap)))
      (projL hG (fderiv ℂ (boxB Q Z j hj (AdF1 (fun _ => expU (Complex.I • μ)) h))
        ((t : ℂ) • AdF1 (fun _ => expU (Complex.I • μ)) Ap) (AdF1 (fun _ => expU (Complex.I • μ)) δA))) =
    fderiv ℂ F (projL hG (boxB Q Z j hj h ((t : ℂ) • Ap))) (projL hG (fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA))
  rw [hsm, boxB_Ad Q Z hj hcol hRM _ h, boxB_Ad_deriv Q Z hj hcol hRM _ h _ δA hd, AdRowsCL_apply, AdRowsCL_apply]
  exact inv_conj_two_deriv hGc hG Nb F hr₁ hr₂ hAn hr₀ hr₀₁ hr₀₂ hreal μ hμ hμn _ _ hl1 hl2 hn1 hn2

end RetainedSmallField
end CoreLean

end
