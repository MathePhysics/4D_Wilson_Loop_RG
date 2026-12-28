module

public import CoreLean.RAF34
public import CoreLean.DD4

@[expose] public section

/-! # `lem:direct-division` at the step, with the constants

`lem:direct-division` in the setting of `def:step-cubes` on a support `W` and a wide domain `Ω`, with the constants of `prop:action-fluctuation`
(`action_fluctuation`, RAF34): for the step data `D` (`U_{n+1} = D.U`), a real field `B'` on `𝖻(𝒪)` with
`‖B'‖_∞ ≤ a₈`, the old sequence `oldSeq (reblockOf S m₁ hm) n`, a minimal configuration `U_n` for the data with the field
`e^{iB'}V^{(n)}`, `𝓗_n = 𝒜(ΛB')` (`retainedCriticalSolution d (constraintRowL _ n B')`), and every function `F` of the
pairs on a domain `X`, whose plaquettes lie in `W`, which is invariant under the `G`-valued gauge transformations and holomorphic on a set of pairs
containing `(e^{ia₀t𝓗_n}U_{n+1}|_X, J(e^{ia₀t𝓗_n}U_{n+1})|_X)`, `t ∈ [0, 1]`, and real functions `ζ_□` with
`Σ_□ζ_□ = 1`: `eq:direct-division` and the vanishing of the term of `□` (`direct_division_top`).
* `direct_division_top`. -/

namespace CoreLean
namespace RetainedUnit

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
open MultiscaleAverages LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete
open CompressedInverse SequenceOperators ConcretePairing SFBounds
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`lem:direct-division`**, at the step, with the constants. -/
theorem direct_division_top {G : GaugeGroup N} [NeZero N] (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (R₀ : SeqDom) {rM : ℝ} (hrM : 0 < rM) :
    ∃ (m₁ R₂ Nw : ℕ) (aV0 aV1 B₃ εs a₈ Cpf a₄ B_H C₆ : ℝ), 0 < aV1 ∧ 1 ≤ B₃ ∧ 0 < εs ∧ 0 < a₈ ∧
    ∀ (S : SeqDom) (n : ℕ) (hm : m₁ ≤ S.mM), S.L = R₀.L → n < S.k → R₂ ≤ (reblockOf S m₁ hm).R →
      10 * S.L ^ S.mM < S.L ^ S.mT → S.Ω (n + 2) = ∅ →
    ∀ (Ω : Set (Tor (ellT S.L S.mT))) (W : Set (Site (SequenceAverages.N0 S))), S.IsWide Ω →
      (∃ C : Set (Tor (ellT S.L S.mT)), C ⊆ Lat (ellT S.L S.mT) (((S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k 0) ∧
        Ω = ⋃ x ∈ C, cell (((S.L ^ m₁ : ℕ) : ℝ) * sp S.L S.k 0) x) →
    ∀ {mw RW : ℕ}, WalkFamilies.IsWalkSupport S n mw RW Ω W → Nw ≤ S.L ^ mw →
    ∀ D : StepData hG S aV0 aV1 B₃ εs W,
    ∀ {r : ℝ}, (∀ W : GLN, W ∈ G.carrier → ‖(W : Mat) - 1‖ ≤ r → (1 / Complex.I : ℂ) • LogM (W : Mat) ∈ G.lie) →
      rM ≤ r / (16 * Lr (hS S)) →
    ∀ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, σ.Vref = averaged S D.U n →
      (∀ c, c ∈ σ.cset ↔ c ∈ cO S n) → (∀ b, b ∈ σ.bset ↔ b ∈ bO S n) → σ.IsReal →
    ∃ d : @RetainedCriticalSolutionData N _ G (oldSeq (reblockOf S m₁ hm) n) hG D.U (Cpf * (B₃ * D.ε₁)) a₄ B_H C₆ Ω,
      ∀ B' : Form1 N (nn (hS S) S.mT S.k n), (∀ μ x, B' μ x ∈ G.lie) → (∀ μ x, ‖B' μ x‖ ≤ a₈) →
        (∀ μ x, ¬ (levelPoint S n x ∈ S.Ω (n + 1) ∨ levelPoint S n (x + unit _ μ) ∈ S.Ω (n + 1)) → B' μ x = 0) →
      ∀ Un : Config N (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)),
        SupportedMinimalField (oldSeq (reblockOf S m₁ hm) n) hG W aV0 (movedData (reblockOf S m₁ hm) n D.U B')
          (restrictSupport (oldSeq (reblockOf S m₁ hm) n) W Un) →
      ∀ (X : Set (Tor (ellT (oldSeq (reblockOf S m₁ hm) n).L (oldSeq (reblockOf S m₁ hm) n).mT)))
        (F : RetainedSmallField.PairOn (N := N) (oldSeq (reblockOf S m₁ hm) n) X → ℂ),
        RetainedSmallField.PB (oldSeq (reblockOf S m₁ hm) n) X ⊆ supportBondSet (oldSeq (reblockOf S m₁ hm) n) W →
        (∀ w : Site (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)) → GLN, (∀ x, w x ∈ G.carrier) →
          ∀ q, F (RetainedSmallField.gaugePair (oldSeq (reblockOf S m₁ hm) n) w q) = F q) →
      ∀ 𝔇 : Set (RetainedSmallField.PairOn (N := N) (oldSeq (reblockOf S m₁ hm) n) X),
        RetainedSmallField.HolomorphicOnPairs (oldSeq (reblockOf S m₁ hm) n) G F 𝔇 →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, RetainedSmallField.currentPair (oldSeq (reblockOf S m₁ hm) n) hG X
          (expMul (aC (oldSeq (reblockOf S m₁ hm) n))
            ((t : ℂ) • retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B')) D.U) ∈ 𝔇) →
      ∀ {ι : Type} [Fintype ι] (ζ : ι → Site (SequenceAverages.N0 (oldSeq (reblockOf S m₁ hm) n)) → ℝ),
        (∀ y, ∑ i, ζ i y = 1) →
        F (RetainedSmallField.currentPair (oldSeq (reblockOf S m₁ hm) n) hG X Un) -
            F (RetainedSmallField.currentPair (oldSeq (reblockOf S m₁ hm) n) hG X D.U) =
          ∑ i, ∫ t in (0 : ℝ)..1, deriv (fun r : ℝ => F (RetainedSmallField.currentPair
            (oldSeq (reblockOf S m₁ hm) n) hG X (expMul (aC (oldSeq (reblockOf S m₁ hm) n))
              (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) •
                retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B') μ y) D.U))) 0 ∧
        ∀ i, (∀ c ∈ RetainedSmallField.PB (oldSeq (reblockOf S m₁ hm) n) X,
            ((ζ i c.2 : ℝ) : ℂ) • retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B') c.1 c.2 = 0) →
          ∀ t : ℝ, deriv (fun r : ℝ => F (RetainedSmallField.currentPair (oldSeq (reblockOf S m₁ hm) n) hG X
            (expMul (aC (oldSeq (reblockOf S m₁ hm) n)) (fun μ y => ((t + r * ζ i y : ℝ) : ℂ) •
              retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B') μ y) D.U))) 0 = 0 := by
  obtain ⟨m₁, R₂, Nw, aV0, aV1, B₃, εs, a₈, Cpf, a₄, B_H, C₆, a₅, B₅, haV1, hB₃, hεs, ha₈, -, -, -, -, -, -, hAF⟩ :=
    action_fluctuation hG hGc hconn R₀ hrM one_pos 1
  refine ⟨m₁, R₂, Nw, aV0, aV1, B₃, εs, a₈, Cpf, a₄, B_H, C₆, haV1, hB₃, hεs, ha₈, ?_⟩
  intro S n hm hL hn hR hT hΩ Ω W hWide hcells mw RW hSup hNw D r hr hrr σ hσV hσc hσb hreal
  obtain ⟨d, -, hg, -, -⟩ := hAF S n hm hL hn hR hT hΩ Ω W hWide hcells hSup hNw D hr hrr σ hσV hσc hσb hreal
  refine ⟨d, fun B' hBl hb hsupp Un hUn X F hXW hinv 𝔇 hF hpath ι _ ζ hζ => ?_⟩
  obtain ⟨hlie, hgauge⟩ := hg B' hBl hb hsupp
  obtain ⟨-, w, hw, -, hUw⟩ := hgauge Un hUn
  -- on the plaquettes of `X` the configuration `U_n` is the gauge transform of the moved background
  have hEq : ∀ c ∈ RetainedSmallField.PB (oldSeq (reblockOf S m₁ hm) n) X, Un c.1 c.2 =
      ((expMul (aC (oldSeq (reblockOf S m₁ hm) n))
        (retainedCriticalSolution d (constraintRowL (reblockOf S m₁ hm) n B')) D.U).gauge w) c.1 c.2 :=
    fun c hc => congrFun hUw ⟨c, hXW hc⟩
  rw [RetainedSmallField.currentPair_local (oldSeq (reblockOf S m₁ hm) n) hG X hEq]
  exact RetainedSmallField.direct_division (oldSeq (reblockOf S m₁ hm) n) hG hGc hconn X hinv hF
    D.U_G hlie hpath ⟨w, hw, rfl⟩ ζ hζ

end

end RetainedUnit
end CoreLean
