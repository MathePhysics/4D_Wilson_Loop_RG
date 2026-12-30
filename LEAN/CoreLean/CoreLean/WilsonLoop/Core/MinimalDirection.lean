module

public import CoreLean.WilsonLoop.Core.LandauResponse
public import CoreLean.WilsonLoop.Core.ZoneChartMinimiser
public import CoreLean.ActionLowerBound
public import CoreLean.ActionUpperBound

/-!
# The direction of the minimiser of the torus for the averages of a given field

Core (`BALABAN_CORE.tex`), the proof of `lem:cell-energy`, "The fine field": the derivative of the minimiser in the data `B = a_jQ_jX` at the trivial configuration is `X` up to a gradient and the response with zero averages of the source `∂^*∂X`. The minimiser is taken in the axial gauge, where its field `Y(B)` has the averages of the data to the first order (`zoneY_constraint`) and least energy to the second (`zoneY_energy`, `action_upper_bound`).

* `exists_sub_fderiv_zoneY_eq`: `X - Y'(0)B = ∂λ + G(1)f - H(1)Q(1)G(1)f`, `f = ∂^*∂X`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Set Lattices SequenceAverages SequenceIndex WalkLocal GaugeGroup PairConcrete SequenceOperators RetainedSmallField RetainedVariational RetainedGauge

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "logM" => fun W : Matˣ ↦ LogM (W : Mat)

/-- **The direction of the minimiser for the averages of a field** (Core, the proof of `lem:cell-energy`, "The fine field"): for a field `X` with values in `𝔤` and `B = a_jQ_j(1)X`, `X - Y'(0)B = ∂λ + G(1)f - H(1)Q(1)G(1)f` with `f = ∂^*∂X`. -/
theorem exists_sub_fderiv_zoneY_eq {S : SeqDom} {hG : G.LieInput} (Q : PairSetting hG S) {j : ℕ} (hj : j ≤ S.k) (hj1 : 1 ≤ j) (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set Matˣ))
    (haV : 0 < Q.P.aV0) (c : ZoneChart S Q univ j hj) {K : LandauOperatorsConstants} {γ : ℝ} (hK : K.HoldsAt hG (zoneT S Q univ j hj) RelativeAverage.oneC γ)
    {X : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj))} (hX : ∀ μ x, X μ x ∈ G.lie) {B : LBond (zoneT S Q univ j hj) → G.lieCSubmodule hG}
    (hB : ∀ cb, RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ ↦ True) logM RelativeAverage.oneC cb X = (B cb : Mat)) :
    ∃ l : Form0 N (SequenceAverages.N0 (zoneT S Q univ j hj)), (∀ x, l x ∈ G.lieC) ∧
      X - fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B) = D0L (aC (zoneT S Q univ j hj)) RelativeAverage.oneC l +
          (dirichletGpi (zoneT S Q univ j hj) hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, (zoneT S Q univ j hj).ef ⁻¹' Set.univ⟩ (hessLin (aC (zoneT S Q univ j hj)) hG (aC_ne (zoneT S Q univ j hj)) RelativeAverage.oneC X) -
            dirichletHpi hG Set.univ RelativeAverage.oneC 0 (Qseq (zoneT S Q univ j hj) (fun _ ↦ True) logM RelativeAverage.oneC (dirichletGpi (zoneT S Q univ j hj) hG ⟨fun _ ↦ True, logM, RelativeAverage.oneC, 0, 1, (zoneT S Q univ j hj).ef ⁻¹' Set.univ⟩ (hessLin (aC (zoneT S Q univ j hj)) hG (aC_ne (zoneT S Q univ j hj)) RelativeAverage.oneC X)))) := by
  have hr := C_d_mul_cubeEps_pos Q
  have hac : ∀ cb : LBond (zoneT S Q univ j hj), ((cb.ac : ℝ) : ℂ) ≠ 0 := fun cb ↦ Complex.ofReal_ne_zero.2 cb.ac_pos.ne'
  -- fields with the averages of `X`
  have hiff : ∀ A : Form1 N (SequenceAverages.N0 (zoneT S Q univ j hj)), Qseq (zoneT S Q univ j hj) (fun _ ↦ True) logM RelativeAverage.oneC A = Qseq (zoneT S Q univ j hj) (fun _ ↦ True) logM RelativeAverage.oneC X → ∀ cb, RemainderLink.Lseq (zoneT S Q univ j hj) (fun _ ↦ True) logM RelativeAverage.oneC cb A = (B cb : Mat) := fun A hA cb ↦
    (congrArg (fun ν : LBond (zoneT S Q univ j hj) → Mat ↦ ((cb.ac : ℝ) : ℂ) • ν cb) hA).trans (hB cb)
  have hBl : ∀ cb, (B cb : Mat) ∈ G.lie := fun cb ↦ by
    rw [← hB cb]
    exact G.smul_mem_lie (RetainedUnit.Qseq_oneC_mem_lie hG _ hX cb) _
  have hw := zoneY_constraint S Q hj c hr hj1 B
  have hXw : Qseq (zoneT S Q univ j hj) (fun _ ↦ True) logM RelativeAverage.oneC X = Qseq (zoneT S Q univ j hj) (fun _ ↦ True) logM RelativeAverage.oneC (fderiv ℂ (zoneY S Q hj c) 0 (dataL hG _ B)) :=
    funext fun cb ↦ smul_right_injective _ (hac cb) ((hB cb).trans (hw cb).symm)
  refine hK.exists_sub_eq_of_isMinimal hX (zoneY_real S Q hj hGc c hr B hBl) hXw fun A hA hAw ↦ ?_
  rw [← zoneY_energy S Q hj c hr B]
  exact action_upper_bound S Q hj hGc hconn haV hr c B A hA (hiff A (hAw.trans hXw.symm))

end CoreLean.WilsonLoop

end
