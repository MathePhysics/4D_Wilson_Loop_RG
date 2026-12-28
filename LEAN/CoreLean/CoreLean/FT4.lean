module

public import CoreLean.SS5
public import Mathlib.MeasureTheory.Integral.TorusIntegral

@[expose] public section

/-! # `prop:far-terms`, FT4: the second special case

`prop:far-terms`: "for `ψ'₀ = 0`, `δψ' = 0`, and `𝐉 = J(𝐔)` it is the current of `e^{ia₀𝐀}𝐔` at the interior bonds of
`X`, by `eq:current-expansion`." For the restriction `(𝐔|_X, J(𝐔)|_X)` of a configuration of the torus and its current,
and `ψ' = 0`, the second entry of the moved pair at an interior bond `b` of `X` is
`J(𝐔)(b) + D^*D𝐀(b) + D0(b) + 𝐅(𝐔|_X, 𝐀)(b)`, with `𝐅(𝐔, 𝐀) = J(e^{ia₀𝐀}𝐔) − J(𝐔) − D^*D𝐀` (`eq:current-expansion`,
the definition `Fcur`), `D0 = 0`, and the currents of `𝐔|_X` and `e^{ia₀𝐀}𝐔|_X` at `b` equal to those of `𝐔` and
`e^{ia₀𝐀}𝐔` (the six plaquettes of `b` lie in `X`, `SupportCont.current_local`); so it is `J(e^{ia₀𝐀}𝐔)(b)`
(`moved_second_current`).
* `D0_zero`, `moved_second_current`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete
  RetainedVariational RetainedGauge MovedPlaquette

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

omit [NeZero N] in
theorem D0_zero {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) : D0 a U (0 : Form0 N n) = 0 := by
  funext μ x
  show a⁻¹ • (Ad (U μ x) 0 - 0) = 0
  simp [Ad]

variable (S : SeqDom)

/-- **The second special case of `prop:far-terms`** (see the module documentation). -/
theorem moved_second_current (hG : G.LieInput) {X : Set (Tor (ellT S.L S.mT))}
    (U : Config N (SequenceAverages.N0 S)) (A : Form1 N (SequenceAverages.N0 S)) (μ : Fin 4)
    (x : Site (SequenceAverages.N0 S)) (hint : IsInteriorBond S (fineSet S X) μ x) :
    (movedPair S hG (restrictPair S X U (current (aC S) hG U)) A 0).2 ⟨(μ, x), hint.1⟩ =
      current (aC S) hG (expMul (aC S) A U) μ x := by
  have hagree : ∀ ν y, y ∈ bondsOf (fineSet S X) ν →
      pairConfig S (restrictPair S X U (current (aC S) hG U)) ν y = U ν y := fun ν y hy =>
    configValue_on S _ hy
  have hagree' : ∀ ν y, y ∈ bondsOf (fineSet S X) ν →
      expMul (aC S) A (pairConfig S (restrictPair S X U (current (aC S) hG U))) ν y = expMul (aC S) A U ν y :=
    fun ν y hy => by
      show expU ((Complex.I * aC S) • A ν y) * _ = expU ((Complex.I * aC S) • A ν y) * U ν y
      rw [hagree ν y hy]
  have h1 := SupportCont.current_local (aC S) hG _ _ μ x (six_of_interior hagree hint)
  have h2 := SupportCont.current_local (aC S) hG _ _ μ x (six_of_interior hagree' hint)
  show movedSecond S hG (pairConfig S (restrictPair S X U (current (aC S) hG U)))
    (formValue S X (restrictPair S X U (current (aC S) hG U)).2) A 0 μ x = _
  have hJ : formValue S X (restrictPair S X U (current (aC S) hG U)).2 μ x = current (aC S) hG U μ x :=
    formValue_on S _ hint.1
  simp only [movedSecond, Fcur, D0_zero, Pi.zero_apply, add_zero, hJ, h1, h2]
  abel

end RetainedSmallField
end CoreLean

end
