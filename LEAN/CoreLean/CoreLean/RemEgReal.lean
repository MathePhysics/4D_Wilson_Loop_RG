module

public import CoreLean.RemWeight
public import CoreLean.RemT2Weight
public import CoreLean.RemT2Sub

@[expose] public section

/-! # `E_g = −½g⁻²⟨B, Δ^{(n)}B⟩ + g⁻²·gBracket(B)` at the field with parameters `1`

The proof of `lem:remainder-local`(i): "`E_g(A) ≔ −g⁻²(A(U_n) − A(U_{n+1}) + 𝐆(Γ_{n+1}, e^{iB'}V^{(n)}))` … By
`eq:fluctuation-weight`, `E_g + E_J = −½⟨A, C^*Δ^{(n)}CA⟩ + 𝐏^{(n)}(g; A)`." With `A(U_n) = A(e^{ia₀ℋ_n(𝔟)}U_{n+1})`
(`prop:action-fluctuation`(a)), `E_g` is a function of `𝔟` through the critical solution, and with
`𝐏^{(n)} = E_J + g⁻²·gBracket` (`fluctRemainder_eq_bracket`) and the unit form at the background
(`unitForm_eq_gamma`, `uQuad`), `eq:fluctuation-weight` (`fluctuation_weight_core`) becomes
`E_g = −½g⁻²uQuad(B) + g⁻²·gBracket(B)` where the action expansion `A(e^{ia₀ℋ(𝔟)}U) = A(U) + g(𝔟)` holds (at the
`𝔤`-valued `A`, `action_fluctuation_at`).
* `EgF`, `EgF_eq`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`E_g(A) = −g⁻²(A(e^{ia₀ℋ_n(𝔟)}U) − A(U) + 𝐆(B'))`** at `B = gCA`, `B' = B − hD̃(B)`, `𝔟 = ΛB'`. -/
def EgF (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n)) : ℂ :=
  let B := σ.Cmap ((g : ℂ) • A)
  let B' := B - σ.hmap (Dset σ (a7 (hS S) rM) B)
  (-((g : ℂ) ^ 2)⁻¹) * (action (AverageHolo.moveC U (aC (oldSeq S n) •
      retainedCriticalSolution d (constraintRowL S n B'))) - action U + gaugeFix S n σ.Vref B')

/-- **`E_g = −½g⁻²uQuad(B) + g⁻²·gBracket(B)`** where the action expansion holds at `𝔟 = ΛB'`, the unit form is that of
the background, `⟨H₁ΛB, 𝐉⟩ = 0`, and `Δ₁` is symmetric on the lifts. -/
theorem EgF_eq (hG : G.LieInput) (S : SeqDom) (n m₁ : ℕ) (hm : m₁ ≤ S.mM)
    {Ω : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT))} {rM : ℝ}
    (σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n)
    (U : Config N (SequenceAverages.N0 (oldSeq S n))) {α₀ a₄ B_H C₆ : ℝ}
    (d : RetainedCriticalSolutionData (S := oldSeq (reblockOf S m₁ hm) n) hG U α₀ a₄ B_H C₆ Ω)
    (g : ℝ) (A : Form1 N (nn (hS S) S.mT S.k n))
    (hAF : action (AverageHolo.moveC U (aC (oldSeq S n) • retainedCriticalSolution d
        (constraintRowL S n (σ.Cmap ((g : ℂ) • A) - σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap ((g : ℂ) • A))))))) =
      action U + (linPart (S := oldSeq (reblockOf S m₁ hm) n) (Ω := Ω) hG U
          (constraintRowL S n (σ.Cmap ((g : ℂ) • A) - σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap ((g : ℂ) • A))))) +
        quadPart (S := oldSeq (reblockOf S m₁ hm) n) (Ω := Ω) hG U
          (constraintRowL S n (σ.Cmap ((g : ℂ) • A) - σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap ((g : ℂ) • A))))) +
        Wfun hG d
          (constraintRowL S n (σ.Cmap ((g : ℂ) • A) - σ.hmap (Dset σ (a7 (hS S) rM) (σ.Cmap ((g : ℂ) • A)))))))
    (hunit : unitForm hG S n Ω U (current (aC (oldSeq S n)) hG U) σ (σ.Cmap ((g : ℂ) • A)) =
      uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • A)))
    (hzero : ConcretePairing.pairForm1 (aC (oldSeq S n))
      (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U (constraintRowL S n (σ.Cmap ((g : ℂ) • A))))
      (current (aC (oldSeq S n)) hG U) = 0)
    (hsym : ∀ x y, ConcretePairing.pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U x)
      (GammaOp (S := oldSeq S n) hG Ω U (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U y)) =
      ConcretePairing.pairForm1 (aC (oldSeq S n)) (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U y)
      (GammaOp (S := oldSeq S n) hG Ω U (retainedCriticalLiftOne (S := oldSeq S n) (ΩD := Ω) hG U x))) :
    EgF hG S n m₁ hm σ U d g A = -(1 / 2) * ((g : ℂ) ^ 2)⁻¹ * uQuad hG S n Ω σ U (σ.Cmap ((g : ℂ) • A)) +
      ((g : ℂ) ^ 2)⁻¹ * gBracket hG S n m₁ hm σ U d (σ.Cmap ((g : ℂ) • A)) := by
  have hunit' := hunit
  unfold uQuad at hunit'
  have h := fluctuation_weight_core hG S n m₁ hm σ U d g A _ _ hAF hunit' hzero hsym
  rw [fluctRemainder_eq_bracket, hunit] at h
  unfold EgF
  dsimp only
  linear_combination h

end RetainedUnit
end CoreLean
