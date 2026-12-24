module

public import CoreLean.RetainedUnitForm
public import CoreLean.WilsonLoop.Core.StepOperators
public import CoreLean.WilsonLoop.Lattice.TrivialGradient

@[expose] public section

/-!
# The Hessian annihilates the gradients at the trivial configuration

At the trivial configuration the covariant differences commute, so the curvature of a gradient
vanishes, `D₁ D₀ λ = 0` (Core `lem:covariance`(iii) with trivial plaquettes), and the Hessian
`𝐇(1) = D^* D` (`RetainedUnit.hessLin_oneC`) has `D^T 𝐇(1) = 0`: `⟨D λ, 𝐇(1) A⟩ = 0`.

This settles the use of the symmetric `K(U, j)` along the leg of Supplement `S-prop:current-terms`
(c): the antisymmetric part of the source's form of `S-eq:hessian-difference` is
`⟨D(i[φ_{A'}, φ_A]), j⟩` (`PairConcrete.Data.hessianDifferenceForm_apply_sub_apply_swap`), which
vanishes at `U = 1` on the currents `j = 𝐇(1) A₁` of the leg `j₁ = 𝐇(1) A₁`
(`PairConcrete.Data.hessianDifferenceForm_apply_swap_of_U_eq_one`), so that the form of the step
with an independent current is the source's along the leg.

## Main statements

* `CoreLean.pair1_D0_one_hessLin_one`: `D^T 𝐇(1) = 0`.
* `CoreLean.PairConcrete.Data.hessianDifferenceForm_apply_swap_of_U_eq_one`: at `U = 1` the form of
  `S-eq:hessian-difference` with the current `𝐇(1) A₁` is symmetric.

## References

* Supplement `S-prop:current-terms`(c) (`j₁ = 𝐇(1) A₁`), `S-eq:hessian-difference`.
* Core `lem:covariance`(i), (iii), `def:hessian`.
-/

namespace CoreLean

variable {N n : ℕ} [NeZero n] [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) {a : ℂ}

/-- **`D^T 𝐇(1) = 0`**: the Hessian at the trivial configuration, `𝐇(1) = D^* D`
(`RetainedUnit.hessLin_oneC`), annihilates the gradients, `⟨D λ, 𝐇(1) A⟩ = 0`. -/
theorem pair1_D0_one_hessLin_one (ha : a ≠ 0) (l : Form0 N n) (A : Form1 N n) :
    pair1 a (D0 a 1 l) (hessLin a hG ha 1 A) = 0 := by
  change pair1 a (D0 a 1 l) (hessLin a hG ha RelativeAverage.oneC A) = 0
  rw [RetainedUnit.hessLin_oneC hG ha A]
  exact pair1_D0_one_Ds2_D1_one a a l A

namespace PairConcrete.Data

open Lattices SequenceAverages SequenceOperators ConcretePairing

variable {S : SeqDom} (d : Data S N)

omit [NeZero n] in
/-- **The form of `S-eq:hessian-difference` is symmetric along the leg at `U = 1`** (Supplement
`S-prop:current-terms`(c): `j₁ = 𝐇(1) A₁`): at the trivial configuration, with the current
`𝐇(1) A₁`, `β(A', A) = β(A, A')`.  The antisymmetric part `⟨D(i[φ_{A'}, φ_A]), j⟩`
(`hessianDifferenceForm_apply_sub_apply_swap`) vanishes by `D^T 𝐇(1) = 0`
(`pair1_D0_one_hessLin_one`), so the symmetric `K(U, j)` of `hessianDifference` is the source's
operator along the leg. -/
theorem hessianDifferenceForm_apply_swap_of_U_eq_one (hU : d.U = 1)
    (A₁ A' A : Form1 N (SequenceAverages.N0 S)) :
    WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameter hG)
        (d.hessianDefectForm (hessLin (aC S) hG (aC_ne S) 1 A₁)) A' A =
      WilsonLoop.hessianDifferenceForm (D0L (aC S) d.U) (d.gaugeParameter hG)
        (d.hessianDefectForm (hessLin (aC S) hG (aC_ne S) 1 A₁)) A A' := by
  rw [← sub_eq_zero, hessianDifferenceForm_apply_sub_apply_swap, pairForm1_apply, hU, D0L_apply]
  exact pair1_D0_one_hessLin_one hG (aC_ne S) _ A₁

end PairConcrete.Data

end CoreLean
