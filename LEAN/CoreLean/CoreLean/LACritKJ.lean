module

public import CoreLean.LACubeChartConfig
public import CoreLean.LACritK

@[expose] public section

/-! # The constituent of the third kind at a critical pair does not read the current

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy, invariance, and the background": "the gauges of the
cubes are formed from the configuration on `□₀`". At the critical pair `(𝐔^Y, J(𝐔^Y))`, `𝐔^Y = e^{ia₀F}U₀`, the restriction
to `□₀` is `cubeMkPair (F|□₀) (U₀|□₀) (J|□₀)` (`critPair_eq_cubeMkPair`); for a gauge whose `w` and `𝔥` are those of a cube
chart (`cube_data_rep`), the gauge reads the configuration of the pair only (`CubeChart.h_congr`, `CubeChart.w_congr`), so
`critK` is `𝖪_□` at the gauge of `cubeMkPair (F|□₀) (U₀|□₀) J₀` for any fixed `J₀` (`critK_eq_J0`). This makes the
holomorphy of `𝖪_□` in the form `A' = F|□₀` at a fixed second entry (`KCube_pair_differentiable`) apply along the
critical pairs, whose currents vary.
* `critK_eq_J0`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **`critK` at `𝐔^Y = e^{ia₀F}U₀` is `𝖪_□` at the gauge of `cubeMkPair (F|□₀) (U₀|□₀) J₀`** (see the module
documentation). -/
theorem critK_eq_J0 {hG : G.LieInput} {S : SeqDom} {n : ℕ} (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj) {hm : (m : ℕ) + 1 ≤ S.k}
    {α₀ α₁ : ℝ} (g : CubeGauge Q m hm k.1 α₀ α₁ (baseSite S m k.1)) (c : CubeChart Q m hm k.1)
    (hgw : ∀ q U A', g.w q U A' = c.w q U) (hgh : ∀ q U A', g.h q U A' = c.h q)
    (U₀ : Config N (SequenceAverages.N0 S)) (F' : Form1 N (SequenceAverages.N0 S)) (J₀ : RetainedSmallField.XBonds S (cube0 S m k.1) → Matrix (Fin N) (Fin N) ℂ)
    (H : Form1 N (SequenceAverages.N0 S)) :
    critK Q OD E β m k cZ g (AverageHolo.moveC U₀ (aC S • F')) U₀ F' H =
      KCube Q OD E β m k cZ
        (g.h (cubeMkPair m k.1 (restrictForm S (cube0 S m k.1) F') (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) J₀)
          (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F'))
        (cubeTheta g (cubeMkPair m k.1 (restrictForm S (cube0 S m k.1) F')
            (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) J₀)
          (restrictSupport S (fineSet S (cube0 S m k.1)) U₀) (restrictForm S (cube0 S m k.1) F'))
        (formProj hG H) := by
  unfold critK
  rw [critPair_eq_cubeMkPair]
  set A' := restrictForm S (cube0 S m k.1) F' with hA'
  set U := restrictSupport S (fineSet S (cube0 S m k.1)) U₀ with hU
  set J := restrictForm S (cube0 S m k.1) (current (aC S) hG (AverageHolo.moveC U₀ (aC S • F'))) with hJ
  have hP : pairConfig S (cubeMkPair m k.1 A' U J) = pairConfig S (cubeMkPair m k.1 A' U J₀) := rfl
  have e1 : g.h (cubeMkPair m k.1 A' U J) U A' = g.h (cubeMkPair m k.1 A' U J₀) U A' := by
    rw [hgh, hgh]; exact c.h_congr hP
  have e2 : cubeTheta g (cubeMkPair m k.1 A' U J) U A' = cubeTheta g (cubeMkPair m k.1 A' U J₀) U A' := by
    funext x
    unfold cubeTheta
    rw [hgw, hgw, c.w_congr hP U U, hP]
  rw [e1, e2]

end RetainedSmallField
end CoreLean
