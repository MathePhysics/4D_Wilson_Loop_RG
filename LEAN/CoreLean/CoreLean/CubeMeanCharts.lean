module

public import CoreLean.RetainedAdmissibleTransformation
public import CoreLean.RetainedInteriorAveragesStep
public import CoreLean.WalkAverageCharts
public import Mathlib.Tactic.Monotonicity.Lemmas
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Analysis.Normed.Module.ContinuousInverse
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `prop:cube-gauge`, CG9b-1: the chart of the mean under a transformation close to `id`

The step (1) of the re-derivation in `FINDINGS.md` ("prop:cube-gauge(iii) — two unverified steps"): conjugations by
transformations within a bounded distance of `id` keep a chart of radius `1/1024` within the chart `1/512` of the mean.
At a configuration whose transports from `z` lie in the domain of `Log` with exponents of norm less than `1/1024`
(`GoodAt`), the quotients of the transports are `e^{iY}` with `‖Y‖ ≤ 1/1024` (`meanTransportChartAt_iff`); the quotients of
the transform by `g` are `g(z)e^{iY}g(z)^{−1} = e^{iAd_{g(z)}Y}`, and `‖Ad_{g(z)}Y‖ ≤ 2‖Y‖ ≤ 1/512` when `Ad_{g(z)}` at
most doubles norms.
The chart reads only the bonds of the block of the mean (`holG_local`, `expsG_local`), and the averages at the points of
a determining block only the bonds of the block (`averaged_congr_on_determining_block`, `bm_mem_determining_block`).
* `chart_of_goodAt`, `meanChart_gauge_of_goodAt`, `meanChart_congr`, `meanChart_block_congr`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages
  LatticePaths LatticeKappa RelativeAverage RegularAverages BlockPaths AxialReference RetainedGauge

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => Matˣ
local notation "Level[" S "," j "]" => Site (nn (hS S) (SeqDom.mT S) (SeqDom.k S) j)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "embedSite[" S "]" => up (hS S) (SeqDom.mT S) (SeqDom.k S)

/-- **The chart of the mean of a transform by a transformation which at most doubles norms at `z`.** -/
theorem meanChart_gauge_of_goodAt {n : ℕ} [NeZero n] {V : Config N n} (g : Site n → GLN) {z : Site n} {h : ℕ}
    (hV : GoodAt V z h) (hg : ∀ X : Mat, ‖Ad (g z) X‖ ≤ 2 * ‖X‖) :
    MeanTransportChartAt (V.gauge g) z h := by
  rw [meanTransportChartAt_iff]
  intro x i
  obtain ⟨Y, hY, hY512⟩ := (meanTransportChartAt_iff V z h).1 (CoreLean.SFCov.chart_of_goodAt hV) x i
  have hYs : ‖Y‖ ≤ 1 / 1024 := by
    have e : expsG V z h x i = Y := by
      rw [show expsG V z h x i = (1 / Complex.I : ℂ) • LogM (quotG V z h x i : Mat) from rfl, hY, expU_val,
        LogM_exp (by rw [CoreLean.norm_I_smul]; linarith [log_two_gt_eighth]),
        smul_smul, one_div, inv_mul_cancel₀ Complex.I_ne_zero, one_smul]
    rw [← e]
    exact hV.expsG_le x i
  refine ⟨Ad (g z) Y, ?_, ?_⟩
  · have hq : quotG (V.gauge g) z h x i = g z * quotG V z h x i * (g z)⁻¹ := by
      unfold quotG
      rw [holG_gauge, holG_gauge]
      group
    rw [hq, hY, expU_conj, Ad_smul]
  · calc ‖Ad (g z) Y‖ ≤ 2 * ‖Y‖ := hg Y
      _ ≤ 2 * (1 / 1024) := by gcongr
      _ = 1 / 512 := by norm_num

/-- **The chart of the mean reads only the bonds of the block.** -/
theorem meanChart_congr {n : ℕ} [NeZero n] {h : ℕ} (hn : 4 * h + 2 ≤ n) {y : Site n} {V V' : Config N n}
    (hVV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → V μ z = V' μ z) (hV : MeanTransportChartAt V y h) :
    MeanTransportChartAt V' y h := by
  intro x i
  have hq : quotG V' y h x i = quotG V y h x i := by
    unfold quotG
    rw [holG_local hn hVV, holG_local hn hVV]
  have he : expsG V' y h x = expsG V y h x := (expsG_local hn hVV x).symm
  rw [hq, he]
  exact hV x i

/-- **The chart of the mean of the averages at a point of a determining block depends only on the configuration on the
block.** -/
theorem meanChart_block_congr [NeZero N] (S : SeqDom) (p : BPt S) {W W' : Cfg[S]}
    (hWW : AgreesOnDeterminingBlock S p 0 W W') {j : ℕ} (hj : j < p.val.1) (y : Level[S,j + 1])
    (hy : levelPoint S (j + 1) y ∈ S.Δy p.val)
    (hW : MeanTransportChartAt (averaged S W j) (embedSite[S] j y) (hS S)) :
    MeanTransportChartAt (averaged S W' j) (embedSite[S] j y) (hS S) := by
  have hSize : ∀ i < p.val.1, 4 * hS S + 2 ≤ nn (hS S) S.mT S.k i := fun i hi =>
    (by omega : 4 * hS S + 2 ≤ 4 * hS S + 4).trans
      (RetainedInteriorAveragesStep.level_size S (hi.trans_le p.property.1))
  have hA := averaged_congr_on_determining_block S p hSize hWW j hj.le
  exact meanChart_congr (hSize j hj) (fun μ z hz hz' =>
    hA μ z (bm_mem_determining_block S p hj y hy z hz) (bm_mem_determining_block S p hj y hy _ hz')) hW

end RetainedSmallField
end CoreLean

end
