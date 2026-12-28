module

public import CoreLean.RetainedPairSpace
public import Mathlib.Tactic.Monotonicity.Lemmas
public import CoreLean.RetainedBondProjection
public import CoreLean.WilsonLoop.Core.RetainedSupportUniv
public import CoreLean.RetainedPairSpaceLayers
public import HaarChartDensity
public import HaarChartDensity.ChangeOfVariables
public import Mathlib.Algebra.Order.Archimedean.Real.Hom
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # The current of the quadruple of a representative

BALABAN_CORE.tex, proof of `prop:localised-action`, "The quadruples and the field" (b): the quadruple `q₁` of
`lem:space-admissible` of a representative `𝐔 = e^{ia₀A'}U`, `𝐉 = D^*_UK + D_Uψ + p` at the interior bonds of `Z`, is
`(𝐔, K, ψ, p″)` with `p″ = p + (D^*_U − D^*_𝐔)K + (D_U − D_𝐔)ψ` at the interior bonds and `0` elsewhere. Its current
`D^*_𝐔K + D_𝐔ψ + p″` is the second entry `𝐉` of the pair at the interior bonds of `Z` (`q1_current_interior`): the
quadruples of two representatives of one pair have the same configuration and the same current there.
* `q1_current_interior_eq`, `q1_current_interior`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SFBounds BlockFormDirichlet WalkBridge PartitionUnity
  RetainedSmallField RetainedVariational PairConcrete

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
open Classical in
/-- **The current of the quadruple of a representative is the second entry of the pair at an interior bond** at which
`𝐉 = D^*_UK + D_Uψ + p` (see the module documentation). -/
theorem q1_current_interior_eq (S : SeqDom) {Z : Set (Tor (ellT S.L S.mT))}
    (q : PairOn (N := N) S Z) (U : SupportedConfig S (fineSet S Z) N)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S))
    (heq : formValue S Z q.2 μ x = Ds2 (aC S) (supportedConfigValue S (fineSet S Z) U) K μ x +
      D0 (aC S) (supportedConfigValue S (fineSet S Z) U) ψ μ x + p μ x)
    (hx : IsInteriorBond S (fineSet S Z) μ x) :
    landauDivergenceCurrent (pairConfig S q) K ψ
      (fun μ x => if IsInteriorBond S (fineSet S Z) μ x then
        p μ x + (Ds2 (aC S) (supportedConfigValue S (fineSet S Z) U) K μ x - Ds2 (aC S) (pairConfig S q) K μ x) +
          (D0 (aC S) (supportedConfigValue S (fineSet S Z) U) ψ μ x - D0 (aC S) (pairConfig S q) ψ μ x)
        else 0) μ x = formValue S Z q.2 μ x := by
  rw [heq]
  show Ds2 (aC S) (pairConfig S q) K μ x + D0 (aC S) (pairConfig S q) ψ μ x +
      (if IsInteriorBond S (fineSet S Z) μ x then
        p μ x + (Ds2 (aC S) (supportedConfigValue S (fineSet S Z) U) K μ x - Ds2 (aC S) (pairConfig S q) K μ x) +
          (D0 (aC S) (supportedConfigValue S (fineSet S Z) U) ψ μ x - D0 (aC S) (pairConfig S q) ψ μ x)
        else 0) = _
  rw [if_pos hx]
  generalize Ds2 (aC S) (pairConfig S q) K μ x = a₁
  generalize D0 (aC S) (pairConfig S q) ψ μ x = a₂
  generalize Ds2 (aC S) (supportedConfigValue S (fineSet S Z) U) K μ x = a₃
  generalize D0 (aC S) (supportedConfigValue S (fineSet S Z) U) ψ μ x = a₄
  generalize p μ x = a₅
  abel

omit [NeZero N] in
open Classical in
/-- **The current of the quadruple of a representative is the second entry of the pair at the interior bonds** (see
the module documentation). -/
theorem q1_current_interior {G : GaugeGroup N} (hG : G.LieInput) (S : SeqDom) {Z : Set (Tor (ellT S.L S.mT))}
    {βd γ₀ : ℝ} {j : ℕ} (q : PairOn (N := N) S Z) (U : SupportedConfig S (fineSet S Z) N)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    (hdiv : DivergenceFormsOn S hG βd Z (supportedConfigValue S (fineSet S Z) U) j γ₀ (formValue S Z q.2) K ψ p)
    (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) (hx : IsInteriorBond S (fineSet S Z) μ x) :
    landauDivergenceCurrent (pairConfig S q) K ψ
      (fun μ x => if IsInteriorBond S (fineSet S Z) μ x then
        p μ x + (Ds2 (aC S) (supportedConfigValue S (fineSet S Z) U) K μ x - Ds2 (aC S) (pairConfig S q) K μ x) +
          (D0 (aC S) (supportedConfigValue S (fineSet S Z) U) ψ μ x - D0 (aC S) (pairConfig S q) ψ μ x)
        else 0) μ x = formValue S Z q.2 μ x :=
  q1_current_interior_eq S q U K ψ p μ x (hdiv.eq μ x hx) hx

end WalkFamilies
end CoreLean
