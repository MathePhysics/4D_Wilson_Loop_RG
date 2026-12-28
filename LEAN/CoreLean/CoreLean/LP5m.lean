module

public import CoreLean.LayerPairMainStatement
public import CoreLean.LP5a
public import CoreLean.RetainedBondProjection
public import CoreLean.P3B8

@[expose] public section

/-! # `lem:layer-pair`(v), LP5m: the reality of `A'` and of the deviation

* `lie_of_exp_mem`: `X ∈ 𝔤` if `e^{iX} ∈ G` with `‖X‖ ≤ r` (`lem:logarithm`(i), (ii)).
* `move_lie_of_real`: if `𝐔 = e^{ia₀A'}U` and `U` are gauge fields and `a₀‖A'‖_∞` is small, `A'` has its values in `𝔤`.
* `deviation_lie_of_real`: in the setting, if `𝐔` is a gauge field the deviation `B` of its data has its values in
  `𝔤` (`supported_data_real`, `supportDeviation_mem_lie`). -/

open Set
open NormedSpace
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MultiscaleAverages Logarithm BlockFormDirichlet BlockPaths WalkLocal

variable {N : ℕ} [NeZero N]
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ

/-- **`X ∈ 𝔤` if `e^{iX} ∈ G`** for small `X`. -/
theorem lie_of_exp_mem (G : GaugeGroup N) (hGc : IsClosed G.mats) :
    ∃ r : ℝ, 0 < r ∧ ∀ X : Mat, ‖X‖ ≤ r → expU (Complex.I • X) ∈ G.carrier → X ∈ G.lie := by
  obtain ⟨-, ⟨rG, hrG0, -, hlog⟩, -, -⟩ := Logarithm.logarithm G hGc
  refine ⟨min (1 / 16) (rG / 2), by positivity, fun X hX hmem => ?_⟩
  have h16 : ‖X‖ ≤ 1 / 16 := hX.trans (min_le_left _ _)
  have hr : ‖X‖ ≤ rG / 2 := hX.trans (min_le_right _ _)
  have hl2 := log_two_gt_eighth
  have hx : ‖Complex.I • X‖ ≤ 1 := by rw [CoreLean.norm_I_smul]; linarith
  have hnear : ‖((expU (Complex.I • X) : GLN) : Mat) - 1‖ ≤ rG := by
    rw [expU_val]
    have := norm_exp_sub_one_le_two hx
    rw [CoreLean.norm_I_smul] at this
    linarith
  obtain ⟨A, hA, -, -, hLA⟩ := hlog _ hmem hnear
  have h1 : LogM (exp (Complex.I • X)) = Complex.I • X := LogM_exp (by rw [CoreLean.norm_I_smul]; linarith)
  rw [expU_val] at hLA
  rw [hLA] at h1
  have : X = A := smul_right_injective Mat Complex.I_ne_zero h1.symm
  rw [this]
  exact hA

/-- **`A' ∈ 𝔤` for a gauge field `𝐔`.** -/
theorem move_lie_of_real (G : GaugeGroup N) (hG : G.LieInput) {r : ℝ}
    (hr : ∀ X : Mat, ‖X‖ ≤ r → expU (Complex.I • X) ∈ G.carrier → X ∈ G.lie)
    {T : SeqDom} {W : Set (Site (SequenceAverages.N0 T))} (U : SupportedConfig T W N)
    (A' : supportBondSet T W → Mat) (hU : ∀ b, U b ∈ G.carrier) (hV : ∀ b, supportMove U A' b ∈ G.carrier)
    (hA : ∀ b, a0 T * ‖A' b‖ ≤ r) : ∀ b, A' b ∈ G.lie := by
  intro b
  have ha0 := a0_pos T
  have hmem : expU (Complex.I • ((a0 T : ℂ) • A' b)) ∈ G.carrier := by
    have h := G.carrier.mul_mem (hV b) (G.carrier.inv_mem (hU b))
    simp only [supportMove, mul_inv_cancel_right] at h
    have e : expU (Complex.I • ((a0 T : ℂ) • A' b)) = expU ((Complex.I * aC T) • A' b) := by rw [smul_smul]
    rw [e]
    exact h
  have hn : ‖(a0 T : ℂ) • A' b‖ ≤ r := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    exact hA b
  have hl := hr _ hn hmem
  have e : A' b = (a0 T)⁻¹ • ((a0 T : ℝ) • A' b) := by
    rw [smul_smul, inv_mul_cancel₀ ha0.ne', one_smul]
  rw [e]
  have : ((a0 T : ℝ) • A' b) = (a0 T : ℂ) • A' b := (Complex.coe_smul _ _).symm
  rw [this]
  exact (G.lieSubmodule hG).smul_mem _ hl

end RetainedSmallField
end CoreLean

end
