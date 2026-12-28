module

public import CoreLean.CubeGaugeDef
public import CoreLean.LP4Rep
public import CoreLean.WilsonLoop.Lattice.GaugeTransform
public import CoreLean.BGA5
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Algebra.Lie.TraceForm
public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import Mathlib.GroupTheory.GroupAction.Blocks
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.MeasureTheory.Integral.TorusIntegral
public import Mathlib.MeasureTheory.Measure.Complex
public import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

@[expose] public section

/-! # The restriction of the critical pair to a cube

BALABAN_CORE.tex, proof of `prop:localised-action`, "The constituents of the third kind", for the critical pair
`q^Y = (𝐔^Y, J(𝐔^Y))`, `𝐔^Y = e^{ia₀𝓗}U₀`, and a step cube with `□₀ ⊂ Y^{∼−2}`:
* `critPair_eq_cubeMkPair`: the restriction of `(e^{ia₀𝓗}U₀, J)` to `□₀` is the pair `cubeMkPair` of the form `𝓗|_{□₀}`,
  the real part `U₀|_{□₀}`, and `J|_{□₀}`;
* `critPair_derived`: when the derived minimiser `U_{n+1,□₀}(𝐔^Y; U₀)` is the transform of `𝐔^Y` by a transformation
  which equals `id` at the points of the determining set on the bonds of `□₀` (`lem:layer-pair`(iv)), so is the derived
  configuration `cubeDerived` of the restriction, with the configuration of the restriction (`derivedMinimiser_restrict`),
  which is the hypothesis of `cube_data_rep` for `𝐔^Θ = e^{ia₀𝔥}`.
* `critPair_eq_cubeMkPair`, `critPair_derived`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational RetainedGauge WalkLocal StepCubes BlockFormDirichlet Transports RetainedAxialRepresentative

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The restriction of `(e^{ia₀𝓗}U₀, J)` to `□₀` is `cubeMkPair` of the restrictions.** -/
theorem critPair_eq_cubeMkPair (S : SeqDom) (m : ℕ) (k : Fin 4 → Fin (stepQ S m)) (U₀ : Config N (SequenceAverages.N0 S))
    (F J : Form1 N (SequenceAverages.N0 S)) :
    restrictPair S (cube0 S m k) (AverageHolo.moveC U₀ (aC S • F)) J =
      cubeMkPair m k (restrictForm S (cube0 S m k) F) (restrictSupport S (fineSet S (cube0 S m k)) U₀)
        (restrictForm S (cube0 S m k) J) := by
  unfold restrictPair cubeMkPair
  refine Prod.ext (funext fun b => ?_) rfl
  simp only [restrictSupport, restrictForm, AverageHolo.moveC, Pi.smul_apply, smul_smul, mul_comm Complex.I]

/-- **The derived configuration of the restriction is a transform fixing the determining set** (see the module
documentation). -/
theorem critPair_derived {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} (Q : PairSetting hG S) (m : ℕ)
    (hm : m + 1 ≤ S.k) (k : Fin 4 → Fin (stepQ S m)) (U₀ UY : Config N (SequenceAverages.N0 S))
    (J : Form1 N (SequenceAverages.N0 S))
    (h : ∃ g : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ y : BPt (derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k)), g (crd S 0 y.val.2) = 1) ∧
      ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k)) μ →
        derivedMinimiser S hG Q.P Q.mc (m + 1) hm Q.mc_le Q.m₁_le (cube0 S m k) U₀ UY μ x = (UY.gauge g) μ x) :
    ∃ g : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ,
      (∀ y : BPt (derivedSeq S hG Q.P Q.mc (m + 1) hm Q.mc_le (cube0 S m k)), g (crd S 0 y.val.2) = 1) ∧
      ∀ μ x, x ∈ bondsOf (fineSet S (cube0 S m k)) μ →
        cubeDerived Q m hm k (restrictPair S (cube0 S m k) UY J) (restrictSupport S (fineSet S (cube0 S m k)) U₀) μ x =
          (pairConfig S (restrictPair S (cube0 S m k) UY J)).gauge g μ x := by
  obtain ⟨g, hg1, hg⟩ := h
  refine ⟨g, hg1, fun μ x hx => ?_⟩
  have hb : (μ, x) ∈ supportBondSet S (fineSet S (cube0 S m k)) := hx
  unfold cubeDerived
  rw [show pairConfig S (restrictPair S (cube0 S m k) UY J) =
      supportedConfigValue S (fineSet S (cube0 S m k)) (restrictSupport S (fineSet S (cube0 S m k)) UY) from rfl,
    derivedMinimiser_restrict, hg μ x hx]
  simp only [Config.gauge, supportedConfigValue, dif_pos hb, restrictSupport]

end RetainedSmallField
end CoreLean
