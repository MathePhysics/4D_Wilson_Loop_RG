module

public import CoreLean.CubeCovData
public import CoreLean.CubeCovW
public import CoreLean.BoxData1
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

@[expose] public section

/-! # `lem:cube-terms`(v): the data of a box under constant conjugations

BALABAN_CORE.tex (`959793639893`), proof of `lem:cube-terms`(v): "For a `1`-form `𝐀`,
`e^{ia₀Ad_c𝐀}e^{ia₀Ad_c𝔥} = c e^{ia₀𝐀}e^{ia₀𝔥}c^{−1}`, the logarithm commutes with this conjugation (Lemma
`lem:logarithm`(i)), and the averages of the conjugate of a configuration by a constant are the conjugates of its
averages; so the data of the second representative are `Ad_cB^Z(𝐀)` and `Ad_cB(𝐀)`, and their derivatives the
conjugates of the derivatives."

`boxB_Ad`: `B^Z(Ad_c𝔥, Ad_c𝐀) = Ad_cB^Z(𝔥, 𝐀)` for every constant `c ∈ GL(N, ℂ)`: `A(Ad_c𝐀) = Ad_cA(𝐀)` (`Ad_psi`), the
moved configuration of `Ad_cX` is the transform of that of `X` by the constant `c` (`expU_conj`), the trivial
configuration is invariant (`supportGauge_one`), and the deviation of a transformed pair is `devGauge` of the deviation
(`supportDeviation_gauge`), `Ad_c` for a constant. `boxB_Ad_deriv`: the derivatives, by the chain rule through
`B^Z(Ad_c𝔥, ·) = Ad_c ∘ B^Z(𝔥, ·) ∘ Ad_{c^{−1}}`.
* `nearA_Ad`, `boxB_Ad`, `AdF1_const_inv`, `boxB_Ad_deriv`. -/

open Set Filter Topology Metric
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceOperators LatticePaths PairConcrete RetainedVariational StepCubes
  WalkLocal SequenceIndex RetainedGauge BlockFormDirichlet

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`A(Ad_c𝔥, Ad_c𝐀) = Ad_cA(𝔥, 𝐀)`.** -/
theorem nearA_Ad (S : SeqDom) (c : (Matrix (Fin N) (Fin N) ℂ)ˣ) (h A : Form1 N (SequenceAverages.N0 S)) :
    nearA (AdF1 (fun _ => c) h) (AdF1 (fun _ => c) A) = AdF1 (fun _ => c) (nearA h A) := by
  funext μ x
  rw [nearA_eq_psi]
  show (aC S)⁻¹ • psi (aC S • Ad c (A μ x)) (aC S • Ad c (h μ x)) = Ad c (nearA h A μ x)
  rw [nearA_eq_psi, ← Ad_smul, ← Ad_smul, ← Ad_psi, Ad_smul]

/-- **`B^Z(Ad_c𝔥, Ad_c𝐀) = Ad_cB^Z(𝔥, 𝐀)`** (see the module documentation). -/
theorem boxB_Ad {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT))) {j : ℕ}
    (hj : j ≤ S.k) (hcol : SupportCollar (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z))
    (hRM : 2 * (zoneT S Q Z j hj).L ≤ (zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM)
    (c : (Matrix (Fin N) (Fin N) ℂ)ˣ) (h A : Form1 N (SequenceAverages.N0 S)) :
    boxB Q Z j hj (AdF1 (fun _ => c) h) (AdF1 (fun _ => c) A) = AdRowsCL c (boxB Q Z j hj h A) := by
  have hmove : AverageHolo.moveC (fun _ _ => 1) (aC S • nearA (AdF1 (fun _ => c) h) (AdF1 (fun _ => c) A)) =
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A)).gauge (fun _ => c) := by
    rw [nearA_Ad]
    funext μ x
    show expU (Complex.I • (aC S • Ad c (nearA h A μ x))) * 1 =
      c * (expU (Complex.I • (aC S • nearA h A μ x)) * 1) * c⁻¹
    rw [mul_one, mul_one, expU_conj, ← Ad_smul, ← Ad_smul]
  have h1 : restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA (AdF1 (fun _ => c) h) (AdF1 (fun _ => c) A))) =
      supportGauge (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
        (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A))) (fun _ => c) :=
    (congrArg (fun C => restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z) C) hmove).trans
      (supportGauge_restrict _ _ _ _).symm
  have h0 : zoneOne S Q Z j hj = supportGauge (zoneOne S Q Z j hj) (fun _ => c) :=
    (supportGauge_one (zoneT S Q Z j hj) _ c).symm
  have hdev := supportDeviation_gauge (hG := hG) (Q := derivedSeq S hG Q.P Q.mc j hj Q.mc_le Z) (P := Q.P)
    (hm := Q.m₁_le) (Y := Z) hcol hRM (zoneOne S Q Z j hj)
    (restrictSupport (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z)
      (AverageHolo.moveC (fun _ _ => 1) (aC S • nearA h A))) (fun _ => c)
  unfold boxB
  rw [h1, AdRowsCL_apply]
  rw [← h0] at hdev
  exact hdev

omit [NeZero N] in
/-- `Ad_c ∘ Ad_{c^{−1}} = id` on forms. -/
theorem AdF1_const_inv {n : ℕ} (c : (Matrix (Fin N) (Fin N) ℂ)ˣ) (A : Form1 N n) :
    AdF1 (fun _ => c) (AdF1 (fun _ => c⁻¹) A) = A := by
  funext μ x
  show Ad c (Ad c⁻¹ (A μ x)) = A μ x
  rw [← Ad_mul, mul_inv_cancel, Ad_one]

/-- **`DB^Z(Ad_c𝔥, Ad_c𝐀)[Ad_cδ𝐀] = Ad_cDB^Z(𝔥, 𝐀)[δ𝐀]`** where `B^Z(𝔥, ·)` is differentiable at `𝐀`. -/
theorem boxB_Ad_deriv {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (Z : Set (Tor (ellT S.L S.mT)))
    {j : ℕ} (hj : j ≤ S.k) (hcol : SupportCollar (zoneT S Q Z j hj) (SeqDom.ef (zoneT S Q Z j hj) ⁻¹' Z))
    (hRM : 2 * (zoneT S Q Z j hj).L ≤ (zoneT S Q Z j hj).R * (zoneT S Q Z j hj).L ^ (zoneT S Q Z j hj).mM)
    (c : (Matrix (Fin N) (Fin N) ℂ)ˣ) (h A δA : Form1 N (SequenceAverages.N0 S))
    (hd : DifferentiableAt ℂ (boxB Q Z j hj h) A) :
    fderiv ℂ (boxB Q Z j hj (AdF1 (fun _ => c) h)) (AdF1 (fun _ => c) A) (AdF1 (fun _ => c) δA) =
      AdRowsCL c (fderiv ℂ (boxB Q Z j hj h) A δA) := by
  have hfun : boxB Q Z j hj (AdF1 (fun _ => c) h) =
      fun A' => AdRowsCL c (boxB Q Z j hj h (AdFormsCL c⁻¹ A')) := by
    funext A'
    have e := boxB_Ad Q Z hj hcol hRM c h (AdFormsCL c⁻¹ A')
    rwa [AdFormsCL_apply, AdF1_const_inv] at e
  have hpt : AdFormsCL c⁻¹ (AdF1 (fun _ => c) A) = A := by
    rw [AdFormsCL_apply]
    have := AdF1_const_inv c⁻¹ A
    rwa [inv_inv] at this
  have hB : HasFDerivAt (boxB Q Z j hj h) (fderiv ℂ (boxB Q Z j hj h) A) (AdFormsCL c⁻¹ (AdF1 (fun _ => c) A)) := by
    rw [hpt]; exact hd.hasFDerivAt
  have hcomp : HasFDerivAt (fun A' => AdRowsCL c (boxB Q Z j hj h (AdFormsCL c⁻¹ A')))
      ((AdRowsCL c).comp ((fderiv ℂ (boxB Q Z j hj h) A).comp (AdFormsCL c⁻¹))) (AdF1 (fun _ => c) A) :=
    (AdRowsCL c).hasFDerivAt.comp (AdF1 (fun _ => c) A)
      (hB.comp (AdF1 (fun _ => c) A) (AdFormsCL c⁻¹).hasFDerivAt)
  rw [hfun, hcomp.fderiv]
  show AdRowsCL c (fderiv ℂ (boxB Q Z j hj h) A (AdFormsCL c⁻¹ (AdF1 (fun _ => c) δA))) = _
  rw [AdFormsCL_apply]
  have := AdF1_const_inv c⁻¹ δA
  rw [inv_inv] at this
  rw [this]

end RetainedSmallField
end CoreLean

end
