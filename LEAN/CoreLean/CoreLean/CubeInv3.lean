module

public import CoreLean.CubeTerms2
public import CoreLean.CubeInv1
public import CoreLean.CubeInv2

@[expose] public section

/-! # `lem:cube-terms`(v): the invariance of the numbers

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-terms`(v): "Hence `Θ' = cΘu^{−1}` and `𝔥' = Ad_c𝔥`, and the
three fields of the second representative, formed with `Ad_u𝓗`, are `Ad_c𝐀_t`, `Ad_c𝐀'_t`, and `Ad_cδ𝐀`, with the
constant `c`. … It remains to show that `D𝖥̃(Ad_cB'')[Ad_cδB] = D𝖥̃(B'')[δB]`."

* `cubeAp_conj`, `cubeFieldA_conj`: with `Θ' = cΘu^{−1}` at the sites of `□₀`, the fields formed with `Θ'` and `Ad_u𝓗`
  are `Ad_c` of those formed with `Θ` and `𝓗` (for `ζ` supported in `□₀`).
* `boxInt_conj`: `boxInt` at `(Ad_c𝔥, Ad_c𝐀', Ad_cδ𝐀)` equals `boxInt` at `(𝔥, 𝐀', δ𝐀)` for `c ∈ G^c`, where along
  `t𝐀'` the data and `Ad_c` of the data have norms `< r/(P + 1)` (`boxB_Ad`, `boxB_Ad_deriv`, `inv_conj_deriv`).
* `cubeAp_conj`, `cubeFieldA_conj`, `boxInt_conj`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator Interval

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`𝐀'` of the second representative is `Ad_c𝐀'`.** -/
theorem cubeAp_conj (S : SeqDom) {n : ℕ} (hn : n ≤ S.k) (k : Fin 4 → Fin (stepQ S n))
    (Θ Θ' u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (c : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hlaw : ∀ x ∈ fineSet S (cube0 S n k), Θ' x = c * Θ x * (u x)⁻¹) (H : Form1 N (SequenceAverages.N0 S)) :
    cubeAp S n k Θ' (AdF1 u H) = AdF1 (fun _ => c) (cubeAp S n k Θ H) := by
  classical
  funext μ x
  have hsub := cube4_sub_cube0 S hn k
  show (if x ∈ bondsOf (fineSet S (cube4 S n k)) μ then Ad (Θ' x) (Ad (u x) (H μ x)) else 0) =
    Ad c (if x ∈ bondsOf (fineSet S (cube4 S n k)) μ then Ad (Θ x) (H μ x) else 0)
  split_ifs with hx
  · rw [hlaw x (hsub hx.1), ← Ad_mul, ← Ad_mul]
    congr 1
    group
  · simp [Ad]

/-- **`Ad_Θ(ζ𝓗)` of the second representative is `Ad_c` of it**, for `ζ` supported in `□₀`. -/
theorem cubeFieldA_conj (S : SeqDom) {n : ℕ} (k : Fin 4 → Fin (stepQ S n))
    (Θ Θ' u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (c : (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (hlaw : ∀ x ∈ fineSet S (cube0 S n k), Θ' x = c * Θ x * (u x)⁻¹) (ζ : Site (SequenceAverages.N0 S) → ℝ)
    (hζ : ∀ x, ζ x ≠ 0 → S.ef x ∈ cube0 S n k) (H : Form1 N (SequenceAverages.N0 S)) :
    cubeFieldA S Θ' ζ (AdF1 u H) = AdF1 (fun _ => c) (cubeFieldA S Θ ζ H) := by
  funext μ x
  show Ad (Θ' x) (((ζ x : ℝ) : ℂ) • Ad (u x) (H μ x)) = Ad c (Ad (Θ x) (((ζ x : ℝ) : ℂ) • H μ x))
  by_cases hz : ζ x = 0
  · simp [hz, Ad]
  · rw [hlaw x (hζ x hz), Ad_smul, Ad_smul, Ad_smul, ← Ad_mul, ← Ad_mul]
    congr 2
    group

/-- **`boxInt` is invariant under `Ad_c`, `c ∈ G^c`** (see the module documentation). -/
theorem boxInt_conj (hGc : IsClosed G.mats) (hG : G.LieInput) {S : SeqDom} (Q : PairSetting hG S)
    (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ} (hj : j ≤ S.k)
    (hcol : SupportCollar (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z))
    (hRM : 2 * (zoneT S Q Z j hj).L ≤ (zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM)
    (F : (LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG) → ℂ) {r : ℝ} (hr : 0 < r)
    (hAn : ∀ B, ‖B‖ < r → AnalyticAt ℂ F B)
    (hreal : ∀ B : LBond (zoneT S Q Z j hj) → G.lieCSubmodule hG, (∀ i, (B i : Mat) ∈ G.lie) → ‖B‖ < r →
      ∀ g ∈ G.carrier, F (projL hG (fun i => Ad g (B i : Mat))) = F B)
    (c : (Matrix (Fin N) (Fin N) ℂ)ˣ) (hc : c ∈ G.complexified) (h Ap δA : Form1 N (SequenceAverages.N0 S))
    (hpt : ∀ t ∈ Icc (0 : ℝ) 1, DifferentiableAt ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) ∧
      (∀ cb, boxB Q Z j hj h ((t : ℂ) • Ap) cb ∈ G.lieC) ∧
      (∀ cb, fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA cb ∈ G.lieC) ∧
      ‖boxB Q Z j hj h ((t : ℂ) • Ap)‖ < r / (‖lieCProj hG‖ + 1) ∧
      ‖AdRowsCL c (boxB Q Z j hj h ((t : ℂ) • Ap))‖ < r / (‖lieCProj hG‖ + 1)) :
    boxInt Q Z hj F (AdF1 (fun _ => c) h) (AdF1 (fun _ => c) Ap) (AdF1 (fun _ => c) δA) =
      boxInt Q Z hj F h Ap δA := by
  unfold boxInt
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le zero_le_one] at ht
  obtain ⟨hd, hl1, hl2, hn1, hn2⟩ := hpt t ht
  have hsm : (t : ℂ) • AdF1 (fun _ => c) Ap = AdF1 (fun _ => c) ((t : ℂ) • Ap) := by
    funext μ x
    show (t : ℂ) • Ad c (Ap μ x) = Ad c ((t : ℂ) • Ap μ x)
    rw [Ad_smul]
  show fderiv ℂ F (projL hG (boxB Q Z j hj (AdF1 (fun _ => c) h) ((t : ℂ) • AdF1 (fun _ => c) Ap)))
      (projL hG (fderiv ℂ (boxB Q Z j hj (AdF1 (fun _ => c) h)) ((t : ℂ) • AdF1 (fun _ => c) Ap)
        (AdF1 (fun _ => c) δA))) =
    fderiv ℂ F (projL hG (boxB Q Z j hj h ((t : ℂ) • Ap))) (projL hG (fderiv ℂ (boxB Q Z j hj h) ((t : ℂ) • Ap) δA))
  rw [hsm, boxB_Ad Q Z hj hcol hRM c h, boxB_Ad_deriv Q Z hj hcol hRM c h _ δA hd, AdRowsCL_apply, AdRowsCL_apply]
  rw [AdRowsCL_apply] at hn2
  exact inv_conj_deriv hGc hG F hr hAn hreal c hc _ _ hl1 hl2 hn1 hn2

end RetainedSmallField
end CoreLean

end
