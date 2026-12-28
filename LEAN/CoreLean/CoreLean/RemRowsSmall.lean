module

public import CoreLean.RemLocalFamilies
public import CoreLean.RemRowsAll
public import CoreLean.RemRows

@[expose] public section

/-! # The data of the step are small and holomorphic near `A = 0`

The proof of `lem:remainder-local`: "`‖𝔟‖_{∞,(-1)} = ‖B'‖_∞ ≤ Cr_*`" and "`B'` … holomorphic in `A`". The rows
`PΛB'(gA)` (`P` the projection onto the `𝔤^c`-valued rows) have the layer norm at most `‖P‖‖B'(gA)‖`
(`layerNorm_rowsProj_le`, `layerNorm_constraintRow_le`), and `‖B'(gA)‖ ≤ (1 + K)g‖A‖ + K((1 + K)g‖A‖)²`
(`norm_Bprime_quad`); and `A ↦ B'(gA)` is holomorphic where `‖CgA‖ < a₇` (`hD_analyticOn`).
* `Bprime_analyticAt_of`, `rows_layerNorm_le`. -/

open scoped Matrix.Norms.L2Operator
open Filter Topology Metric

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths WalkLocal BlockFormDirichlet PairConcrete RemainderLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **`A ↦ B'(gA)` is holomorphic at `A` with `‖C(gA)‖ < a₇`.** -/
theorem Bprime_analyticAt_of {h m k j : ℕ} {rM : ℝ} (σ : CoordSetting G (r0 h rM) h m k j) (hh : 1 ≤ h)
    (hm : 1 ≤ m) (hj : j < k) (hrM : 0 < rM) (g : ℝ) (A : Form1 N (nn h m k j))
    (hA : ‖σ.Cmap ((g : ℂ) • A)‖ < a7 h rM) :
    AnalyticAt ℂ (fun A : Form1 N (nn h m k j) => Bprime σ ((g : ℂ) • A)) A := by
  set L : Form1 N (nn h m k j) →L[ℂ] Form1 N (nn h m k j) :=
    (LinearMap.toContinuousLinearMap (CmapL σ)).comp ((g : ℂ) • ContinuousLinearMap.id ℂ _)
  have hL : ∀ A, L A = σ.Cmap ((g : ℂ) • A) := fun A => rfl
  have hDa : AnalyticAt ℂ (fun B => σ.hmap (Dset σ (a7 h rM) B)) (L A) :=
    hD_analyticOn σ hh hm hj hrM (L A) (by rw [mem_ball_zero_iff, hL]; exact hA)
  have e : (fun A : Form1 N (nn h m k j) => Bprime σ ((g : ℂ) • A)) =
      fun A => L A - σ.hmap (Dset σ (a7 h rM) (L A)) := funext fun A => rfl
  rw [e]
  exact (L.analyticAt A).sub (AnalyticAt.comp (g := fun B => σ.hmap (Dset σ (a7 h rM) B)) (f := L) hDa
    (L.analyticAt A))

/-- **The layer norm of the rows `PΛB'(gA)` is at most `‖P‖((1 + K)‖gA‖ + K((1 + K)‖gA‖)²)`.** -/
theorem rows_layerNorm_le (hG : G.LieInput) (S : SeqDom) (n : ℕ) {Ω : Set (Tor (ellT S.L S.mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n) (hh : 1 ≤ hS S) (hmT : 1 ≤ S.mT) (hj : n < S.k)
    (hrM : 0 < rM) (B : Form1 N (nn (hS S) S.mT S.k n))
    (hB : (1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖B‖ ≤ a7 (hS S) rM) :
    retainedLinearisingLayerNorm (S := oldSeq S n) Ω (fun _ => 1)
        (rowsProj (ι := retainedLayerBonds (oldSeq S n) Ω) hG (constraintRowL S n (Bprime σ B))) ≤
      ‖(G.lieCSubmodule hG).subtypeL.comp (RetainedSmallField.lieCProj hG)‖ *
        ((1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖B‖ +
          2 * Lr (hS S) ^ 3 * Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cul (hS S) rM) * ‖B‖) ^ 2) := by
  have h1 := WalkFamilies.layerNorm_rowsProj_le (S := oldSeq S n) hG (constraintRowL S n (ΩD := Ω) (Bprime σ B))
  have h2 := layerNorm_constraintRow_le S n (Ω := Ω) (Bprime σ B)
  have h3 := norm_Bprime_quad σ hh hmT hj hrM B hB
  refine h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (norm_nonneg _))

end RetainedUnit
end CoreLean
