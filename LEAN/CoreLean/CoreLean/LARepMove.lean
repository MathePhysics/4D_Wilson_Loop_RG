module

public import CoreLean.LAPairRepInst

@[expose] public section

/-! # The quadruple of a representative is a moved quadruple

BALABAN_CORE.tex, proof of `prop:localised-action`, "(ii): holomorphy, invariance, and the background": "The quadruples
`q₁` depend holomorphically on [the parameter]". The quadruple `q₁ = (𝐔, K, ψ, p″)` of a representative `(U, A')` of a
pair on `Z` (`repQuad`) is the quadruple moved from the real part `U` by the forms `(A', K, ψ, p″)`: its configuration
`𝐔 = e^{ia₀A'}U` on the bonds of `Z` and `id = e^{ia₀·0}·id` on the other bonds (`repQuad_eq_move`). The quadruples at
which `lem:remainder-local`(ii) states the holomorphy are of this form.
* `repQuad_eq_move`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (S : SeqDom) (n mw : ℕ) (hmw' : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw)

/-- **`q₁ = (U)_{(A', K, ψ, p″)}`** (see the module documentation). -/
theorem repQuad_eq_move {Z : Set (Tor (ellT S.L S.mT))} (q : RetainedSmallField.PairOn (N := N) S Z)
    (U : SupportedConfig S (RetainedSmallField.fineSet S Z) N) (A' : RetainedSmallField.XBonds S Z → Mat)
    (hrep : ∀ b, q.1 b = expU ((Complex.I * aC S) • A' b) * U b)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S)) :
    repQuad S n mw hmw' hC q U K ψ p = Quad.move (S := WalkFamilies.walkSeq S n mw hmw' hC)
      (supportedConfigValue S (RetainedSmallField.fineSet S Z) U)
      (RetainedSmallField.formValue S Z A', K, ψ, (repQuad S n mw hmw' hC q U K ψ p).p) := by
  show Quad.mk _ _ _ _ = Quad.mk _ _ _ _
  congr 1
  funext μ x
  show supportedConfigValue S (RetainedSmallField.fineSet S Z) q.1 μ x =
    expU (Complex.I • ((((SequenceAverages.a0 S : ℝ) : ℂ)) • RetainedSmallField.formValue S Z A' μ x)) *
      supportedConfigValue S (RetainedSmallField.fineSet S Z) U μ x
  unfold supportedConfigValue RetainedSmallField.formValue
  split_ifs with h
  · rw [hrep, mul_smul]
  · rw [smul_zero, smul_zero, expU_zero, one_mul]

end RetainedUnit
end CoreLean
