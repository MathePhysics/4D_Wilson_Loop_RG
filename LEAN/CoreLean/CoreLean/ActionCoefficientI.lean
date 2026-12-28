module

public import CoreLean.ActionUpperBound
public import CoreLean.ActionLowerBound

@[expose] public section

/-! # `lem:action-coefficient`(i)

BALABAN_CORE.tex (`4ce7812bd99d`), `lem:action-coefficient`(i): "For unit fields `B` with values in `𝔤`,
`Π^a(B, B)` is the minimum of `⟨∂X, ∂X⟩` over the `1`-forms `X` on `T^{(0)}` with values in `𝔤` and `a_jQ_jX = B`,
where `Q_j ≔ Q_j(id)`."

For `X` with values in `𝔤` the energy `⟨∂X, ∂X⟩ = Σ_{x, μ<ν}a₀⁴|(∂X)_{μν}(x)|²` is real (`curvEnergy_real`);
the minimum is attained at `w = Y'(0)B` (`action_lower_attained`) and is a lower bound by `action_upper_bound`
(`action_coefficient_i`). Here `Π^a = D²Φ(0)` (`actForm`), and the constraint `a_jQ_jX = B` is
`RemainderLink.Lseq`, `a_c` times the linear average at `id` at the bond `c` of the layer.
* `ntr_sq_hermitian`, `curvEnergy_real`, `action_coefficient_i`. -/

open Set Filter Topology Metric Asymptotics
open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages RelativeAverage RetainedGauge PairConcrete
  SequenceOperators LatticePaths RetainedVariational WalkLocal ActionAxial

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
/-- `tr H² = |H|²` for a Hermitian matrix `H`. -/
lemma ntr_sq_hermitian {H : Mat} (hH : Hᴴ = H) : ntr (H ^ 2) = ((hs2 H : ℝ) : ℂ) := by
  have e : ntr (Hᴴ * H) = (((N : ℝ)⁻¹ * ∑ i, ∑ j, Complex.normSq (H j i) : ℝ) : ℂ) := by
    unfold ntr
    rw [trace_conjTranspose_mul_self]
    push_cast
    rfl
  rw [sq, ← congrArg (· * H) hH, e, ← hs2_eq_sum]

omit [NeZero N] in
/-- **`⟨∂X, ∂X⟩` is real for `X` with Hermitian values.** -/
lemma curvEnergy_real {n : ℕ} [NeZero n] (a : ℝ) (X : Form1 N n) (hX : ∀ μ x, (X μ x)ᴴ = X μ x) :
    curvEnergy (a : ℂ) X = ((∑ x : Site n, ∑ μ : Fin 4, ∑ ν : Fin 4,
      if μ < ν then a ^ 4 * hs2 (D1 (a : ℂ) oneC X μ ν x) else 0 : ℝ) : ℂ) := by
  unfold curvEnergy
  push_cast
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
  split_ifs
  · have hD : (D1 (a : ℂ) oneC X μ ν x)ᴴ = D1 (a : ℂ) oneC X μ ν x := by
      rw [D1_oneC]
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hX, star_inv₀, Complex.star_def,
        Complex.conj_ofReal]
    rw [ntr_sq_hermitian hD]
    push_cast
    ring
  · rfl

variable (S : SeqDom) {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k)

/-- **`lem:action-coefficient`(i)** (see the module documentation). -/
theorem action_coefficient_i (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (haV : 0 < Q.P.aV0) (hr : 0 < Q.P.C_d * cubeEps S Q) (hj1 : 1 ≤ j) (c : ZoneChart S Q univ j hj)
    (B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG) (hB : ∀ cb, (B cb : Mat) ∈ G.lie) :
    IsLeast {q : ℝ | ∃ X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)), (∀ μ x, X μ x ∈ G.lie) ∧
        (∀ cb, RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ => True) (fun W => LogM (W : Mat)) oneC cb X =
          (B cb : Mat)) ∧ curvEnergy (aC (zoneT S Q univ j hj)) X = q}
      (actForm S Q hj c B B).re ∧ (actForm S Q hj c B B).im = 0 := by
  obtain ⟨X₀, hX₀, hL₀, hE₀⟩ := action_lower_attained S Q hj hGc c hr hj1 B hB
  have hre : ∀ X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)), (∀ μ x, X μ x ∈ G.lie) →
      curvEnergy (aC (zoneT S Q univ j hj)) X = ((curvEnergy (aC (zoneT S Q univ j hj)) X).re : ℂ) := fun X hX => by
    rw [curvEnergy_real _ X fun μ x => (hX μ x).1, Complex.ofReal_re]
  refine ⟨⟨⟨X₀, hX₀, hL₀, ?_⟩, fun q ⟨X, hX, hL, hq⟩ => ?_⟩, ?_⟩
  · rw [hE₀, hre X₀ hX₀, Complex.ofReal_re]
  · have h := action_upper_bound S Q hj hGc hconn haV hr c B X hX hL
    rwa [hq, Complex.ofReal_re] at h
  · rw [hE₀, hre X₀ hX₀, Complex.ofReal_im]

end RetainedSmallField
end CoreLean

end
