module

public import CoreLean.LACritK

@[expose] public section

/-! # The function of a cube at a critical configuration which agrees with the background on the cube

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the background: "the gauges of the cubes are formed from the
configuration on `□₀ ⊂ Y₀`, and the fourth terms agree as well". The function `critK` of a good cube at the critical pair
`(𝐔^Y, J(𝐔^Y))` of a chart, with its real part `U₀` and its form `𝓗`, reads these on the bonds of `□₀` only: when
`𝐔^Y = U` and `J(𝐔^Y) = J(U)` there, and `U₀ = U`, `𝓗 = 0` there, it is the function of the cube at the background `U`
with the form `0` (`critK_bg`): the pair restricted to `□₀` is the pair `cubeMkPair` of the background with `A' = 0`
(`e^{0} = id`).
* `critK_bg`, `critK_bg2` (for a gauge which reads a pair through its configuration). -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The function of a cube at a critical configuration which agrees with the background on the cube** (see the module
documentation). -/
theorem critK_bg {hG : G.LieInput} {S : SeqDom} {n : ℕ} (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj) {hm : (m : ℕ) + 1 ≤ S.k}
    {α₀ α₁ : ℝ} (g : CubeGauge Q m hm k.1 α₀ α₁ (baseSite S m k.1)) (UY U₀ U : Config N (SequenceAverages.N0 S))
    (F H : Form1 N (SequenceAverages.N0 S))
    (hUY : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ → UY μ x = U μ x)
    (hJ : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ → current (aC S) hG UY μ x = current (aC S) hG U μ x)
    (hU₀ : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ → U₀ μ x = U μ x)
    (hF : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ → F μ x = 0) :
    critK Q OD E β m k cZ g UY U₀ F H =
      KCube Q OD E β m k cZ
        (g.h (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U)
            (restrictForm S (cube0 S m k.1) (current (aC S) hG U)))
          (restrictSupport S (fineSet S (cube0 S m k.1)) U) 0)
        (cubeTheta g (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U)
            (restrictForm S (cube0 S m k.1) (current (aC S) hG U)))
          (restrictSupport S (fineSet S (cube0 S m k.1)) U) 0)
        (formProj hG H) := by
  have e1 : restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY) =
      cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U)
        (restrictForm S (cube0 S m k.1) (current (aC S) hG U)) := by
    refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
    · show UY b.val.1 b.val.2 = expU ((Complex.I * aC S) • (0 : Matrix (Fin N) (Fin N) ℂ)) * U b.val.1 b.val.2
      rw [smul_zero, expU_zero, one_mul]
      exact hUY b.val.1 b.val.2 b.property
    · exact hJ b.val.1 b.val.2 b.property
  have e2 : restrictSupport S (fineSet S (cube0 S m k.1)) U₀ = restrictSupport S (fineSet S (cube0 S m k.1)) U :=
    funext fun b => hU₀ b.val.1 b.val.2 b.property
  have e3 : restrictForm S (cube0 S m k.1) F = 0 := funext fun b => hF b.val.1 b.val.2 b.property
  unfold critK
  rw [e1, e2, e3]

/-- **The function of a cube at a critical configuration which agrees with the background on the cube, for a gauge
which reads a pair through its configuration**: as `critK_bg`, the currents not being compared, the gauge of the cube
depending on the pair only through its configuration (`hgJ`; so does `cubeTheta`, which reads the pair through `w` and
its configuration). -/
theorem critK_bg2 {hG : G.LieInput} {S : SeqDom} {n : ℕ} (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ) (m : Fin (n + 1)) (k : {k : Fin 4 → Fin (stepQ S m) // IsGood S m k})
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj) {hm : (m : ℕ) + 1 ≤ S.k}
    {α₀ α₁ : ℝ} (g : CubeGauge Q m hm k.1 α₀ α₁ (baseSite S m k.1))
    (hgJ : ∀ (q q' : PairOn (N := N) S (cube0 S m k.1)) U A', q.1 = q'.1 → g.h q U A' = g.h q' U A' ∧ g.w q U A' = g.w q' U A')
    (UY U₀ U : Config N (SequenceAverages.N0 S)) (F H : Form1 N (SequenceAverages.N0 S))
    (hUY : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ → UY μ x = U μ x)
    (hU₀ : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ → U₀ μ x = U μ x)
    (hF : ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k.1)) μ → F μ x = 0) :
    critK Q OD E β m k cZ g UY U₀ F H =
      KCube Q OD E β m k cZ
        (g.h (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U)
            (restrictForm S (cube0 S m k.1) (current (aC S) hG U)))
          (restrictSupport S (fineSet S (cube0 S m k.1)) U) 0)
        (cubeTheta g (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U)
            (restrictForm S (cube0 S m k.1) (current (aC S) hG U)))
          (restrictSupport S (fineSet S (cube0 S m k.1)) U) 0)
        (formProj hG H) := by
  have e1 : (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)).1 =
      (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U)
        (restrictForm S (cube0 S m k.1) (current (aC S) hG U))).1 := by
    funext b
    show UY b.val.1 b.val.2 = expU ((Complex.I * aC S) • (0 : Matrix (Fin N) (Fin N) ℂ)) * U b.val.1 b.val.2
    rw [smul_zero, expU_zero, one_mul]
    exact hUY b.val.1 b.val.2 b.property
  have e2 : restrictSupport S (fineSet S (cube0 S m k.1)) U₀ = restrictSupport S (fineSet S (cube0 S m k.1)) U :=
    funext fun b => hU₀ b.val.1 b.val.2 b.property
  have e3 : restrictForm S (cube0 S m k.1) F = 0 := funext fun b => hF b.val.1 b.val.2 b.property
  obtain ⟨eh, ew⟩ := hgJ _ _ (restrictSupport S (fineSet S (cube0 S m k.1)) U) 0 e1
  have eθ : cubeTheta g (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY))
      (restrictSupport S (fineSet S (cube0 S m k.1)) U) 0 =
      cubeTheta g (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U)
        (restrictForm S (cube0 S m k.1) (current (aC S) hG U))) (restrictSupport S (fineSet S (cube0 S m k.1)) U) 0 := by
    funext x
    unfold cubeTheta
    rw [ew]
    have hpc : pairConfig S (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)) =
        pairConfig S (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U)
          (restrictForm S (cube0 S m k.1) (current (aC S) hG U))) := by
      show supportedConfigValue S (fineSet S (cube0 S m k.1)) (restrictPair S (cube0 S m k.1) UY (current (aC S) hG UY)).1 =
        supportedConfigValue S (fineSet S (cube0 S m k.1)) (cubeMkPair m k.1 0 (restrictSupport S (fineSet S (cube0 S m k.1)) U)
          (restrictForm S (cube0 S m k.1) (current (aC S) hG U))).1
      rw [e1]
    rw [hpc]
  unfold critK
  rw [e2, e3, eh, eθ]

end RetainedSmallField
end CoreLean
