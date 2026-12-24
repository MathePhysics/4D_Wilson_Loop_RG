module

public import CoreLean.CubeObjects

@[expose] public section

/-! # The objects of a cube chart read the configuration of the pair only

Proof of `prop:cube-gauge`: the gauge of a cube is formed from the configuration on `□₀` (the core's proof of
`prop:localised-action`, "(ii): holomorphy, invariance, and the background": "the gauges of the cubes are formed from the
configuration on `□₀ ⊂ Y₀`"). The objects `X(q)`, `B''(q)`, `𝔥(q)`, `Z(q)`, `w''(q)`, `W(q)`, `ĝ`, and `w` of a
`CubeChart` depend on the pair `q` through its configuration `pairConfig S q` only (through `X(q)` and the gauge of
contours `cubeU`): at two pairs with the same configuration they agree. So the holomorphy of the gauge of a cube in the
form `A'` at a fixed second entry (`CubeGauge.holo`) gives the holomorphy along families in which the second entry varies
as well.
* `cubeU_congr`, `CubeChart.X_congr`, `CubeChart.B_congr`, `CubeChart.h_congr`, `CubeChart.Z_congr`,
  `CubeChart.w''_congr`, `CubeChart.ghat_congr`, `CubeChart.w_congr`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

variable {S : SeqDom} {hG : G.LieInput}

omit [NeZero N] in
/-- **The gauge of contours reads the configuration only.** -/
theorem cubeU_congr {n : ℕ} {k : Fin 4 → Fin (stepQ S n)} {q q' : PairOn (N := N) S (cube0 S n k)}
    (hq : pairConfig S q = pairConfig S q') : cubeU S n k q = cubeU S n k q' := by
  unfold cubeU
  rw [hq]

namespace CubeChart

variable {Q : PairSetting hG S} {n : ℕ} {hn : n + 1 ≤ S.k} {k : Fin 4 → Fin (stepQ S n)}
  (c : CubeChart Q n hn k)

theorem X_congr {q q' : PairOn (N := N) S (cube0 S n k)} (hq : pairConfig S q = pairConfig S q') :
    X Q n hn k q = X Q n hn k q' := by
  funext b
  unfold X
  rw [hq, cubeU_congr hq]

theorem B_congr {q q' : PairOn (N := N) S (cube0 S n k)} (hq : pairConfig S q = pairConfig S q') :
    B Q n hn k q = B Q n hn k q' := by
  unfold B
  rw [X_congr hq]

theorem h_congr {q q' : PairOn (N := N) S (cube0 S n k)} (hq : pairConfig S q = pairConfig S q') :
    c.h q = c.h q' := by
  unfold CubeChart.h
  rw [B_congr hq]

theorem Z_congr {q q' : PairOn (N := N) S (cube0 S n k)} (hq : pairConfig S q = pairConfig S q') :
    c.Z q = c.Z q' := by
  unfold CubeChart.Z
  rw [c.h_congr hq]

theorem w''_congr {q q' : PairOn (N := N) S (cube0 S n k)} (hq : pairConfig S q = pairConfig S q') :
    c.w'' q = c.w'' q' := by
  unfold CubeChart.w''
  rw [c.Z_congr hq]

theorem ghat_congr {q q' : PairOn (N := N) S (cube0 S n k)} (hq : pairConfig S q = pairConfig S q')
    (U U' : SupportedConfig S (fineSet S (cube0 S n k)) N) : ghat Q n hn k q U = ghat Q n hn k q' U' := by
  unfold ghat
  rw [cubeU_congr hq]

theorem w_congr {q q' : PairOn (N := N) S (cube0 S n k)} (hq : pairConfig S q = pairConfig S q')
    (U U' : SupportedConfig S (fineSet S (cube0 S n k)) N) : c.w q U = c.w q' U' := by
  unfold CubeChart.w
  rw [c.w''_congr hq, ghat_congr hq U U', cubeU_congr hq]

end CubeChart

end RetainedSmallField
end CoreLean
